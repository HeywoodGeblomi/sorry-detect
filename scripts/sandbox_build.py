#!/usr/bin/env python3
"""Run candidate compilation inside bubblewrap.

``lake build`` and ``lean -o`` elaborate ``@[init]`` and ``initialize`` while
they compile. That happens before C7 loads oleans. The compile step therefore
runs in its own sandbox: ``--unshare-net``, ``--die-with-parent``, and
``--ro-bind`` for the spec and the checker scripts. ``.lake/packages`` stays
unmodified on the host. Inside the sandbox it is a throwaway writable layer
so Lake can write ``.hash`` files during cache replay. The layer is a
``bwrap --tmp-overlay`` when this bubblewrap has one, and otherwise a scratch
copy bind-mounted over the packages directory. Only the package
``.lake/build`` directory is a writable host mount.
"""
from __future__ import annotations

import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def lean_exe(package: Path) -> Path:
    text = (package / "lean-toolchain").read_text(encoding="utf-8").strip()
    ident = text.replace("/", "--").replace(":", "---")
    home = Path(os.environ.get("ELAN_HOME", str(Path.home() / ".elan")))
    exe = home / "toolchains" / ident / "bin" / "lean"
    if not exe.is_file():
        raise SystemExit(f"missing {exe}. Install the package toolchain with elan.")
    return exe


def _bwrap_help() -> str:
    if shutil.which("bwrap") is None:
        return ""
    proc = subprocess.run(["bwrap", "--help"], capture_output=True, text=True, check=False)
    return (proc.stdout or "") + (proc.stderr or "")


def bwrap_supports_tmp_overlay() -> bool:
    """True when this bubblewrap can mount a discarded writable overlay."""
    return "--tmp-overlay" in _bwrap_help() and "--overlay-src" in _bwrap_help()


def packages_tree_sha256(packages: Path) -> str:
    """SHA-256 of the packages tree. Symlinks contribute their target text."""
    root = packages.resolve()
    digest = hashlib.sha256()
    if not root.is_dir():
        return digest.hexdigest()
    for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
        dirnames.sort()
        for name in sorted(filenames):
            path = Path(dirpath) / name
            rel = path.relative_to(root).as_posix()
            digest.update(rel.encode())
            digest.update(b"\0")
            if path.is_symlink():
                digest.update(b"link:")
                digest.update(os.readlink(path).encode())
            elif path.is_file():
                digest.update(hashlib.sha256(path.read_bytes()).hexdigest().encode())
            digest.update(b"\n")
    return digest.hexdigest()


class _PackagesLayer:
    def __init__(self, original: Path, before: str, mechanism: str, scratch: Path | None):
        self.original = original
        self.before = before
        self.mechanism = mechanism
        self.scratch = scratch

    def argv(self) -> list[str]:
        dest = str(self.original)
        if self.mechanism == "overlay":
            return ["--overlay-src", dest, "--tmp-overlay", dest]
        assert self.scratch is not None
        return ["--bind", str(self.scratch), dest]


_LAYERS: dict[str, _PackagesLayer] = {}


def _copy_packages(src: Path) -> Path:
    parent = Path(tempfile.mkdtemp(prefix="sorry-detect-packages-"))
    dest = parent / "packages"
    proc = subprocess.run(
        ["cp", "-a", "--reflink=auto", str(src), str(dest)],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0 or not dest.is_dir():
        shutil.rmtree(parent, ignore_errors=True)
        detail = (proc.stderr or proc.stdout or "").strip()
        raise SystemExit(f"could not copy .lake/packages: {detail}")
    return dest


def prepare_packages_mount(packages: Path) -> list[str]:
    """Writable view of ``packages`` that does not modify the host tree.

    The first call for a directory records its digest and chooses the
    mechanism. Later sandboxed commands in this process reuse that layer.
    ``finish_packages_guard`` checks the digest and deletes a scratch copy.
    """
    original = packages.resolve()
    key = str(original)
    layer = _LAYERS.get(key)
    if layer is None:
        before = packages_tree_sha256(original)
        if bwrap_supports_tmp_overlay():
            layer = _PackagesLayer(original, before, "overlay", None)
        else:
            layer = _PackagesLayer(original, before, "copy", _copy_packages(original))
        _LAYERS[key] = layer
        print(f"PACKAGES_LAYER {layer.mechanism} {original}", file=sys.stderr, flush=True)
    return layer.argv()


def finish_packages_guard() -> None:
    """Fail if a sandboxed build changed the host packages tree, then discard scratch."""
    changed = []
    for layer in list(_LAYERS.values()):
        if packages_tree_sha256(layer.original) != layer.before:
            changed.append(str(layer.original))
        if layer.scratch is not None:
            shutil.rmtree(layer.scratch.parent, ignore_errors=True)
    _LAYERS.clear()
    if changed:
        raise SystemExit(
            "read-only .lake/packages changed during the sandboxed build: " + ", ".join(changed)
        )


def elan_sandbox_args() -> list[str]:
    """Keep elan's installed toolchains readable and its settings writable only in tmp.

    ``--ro-bind / /`` makes ``~/.elan/settings.toml`` read-only. A tmpfs on the
    elan directory absorbs those writes. The toolchains directory is then
    mounted read-only again, so the sandbox cannot replace a compiler.
    """
    home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    toolchains = home / "toolchains"
    bindir = home / "bin"
    if not toolchains.is_dir():
        return []
    # ``lake`` on PATH is ``~/.elan/bin/lake``. The tmpfs hides that directory,
    # so the proxies have to be mounted back read-only next to the compilers.
    args = [
        "--tmpfs",
        str(home),
        "--ro-bind",
        str(toolchains),
        str(toolchains),
    ]
    if bindir.is_dir():
        args += ["--ro-bind", str(bindir), str(bindir)]
    return args


def runtime_dir_args() -> list[str]:
    """Hide the host runtime directory from the sandbox.

    ``--tmpfs /run/user`` needs ``/run/user`` on the host, because bwrap cannot
    create that mount point under the read-only root bind. When it is missing,
    a tmpfs on ``/run`` hides ``/run/user`` as well, and more of ``/run``.
    """
    if Path("/run/user").is_dir() or not Path("/run").is_dir():
        return ["--tmpfs", "/run/user"]
    return ["--tmpfs", "/run"]


def bwrap_command(
    package: Path,
    inner: list[str],
    *,
    checker: Path | None = None,
    spec: Path | None = None,
) -> list[str]:
    """Argv for one sandboxed command. Later binds override earlier ones."""
    package = package.resolve()
    # Refuse leading-dash or control-character git arguments before Lake can
    # run, including when a caller builds the sandbox command directly
    # (leanprover/lean4#17482 stopgap).
    if any(Path(word).name == "lake" for word in inner):
        import lake_git_precheck

        lake_git_precheck.enforce(package)
    build = package / ".lake" / "build"
    build.mkdir(parents=True, exist_ok=True)
    cmd = [
        "bwrap",
        "--unshare-net",
        "--die-with-parent",
        "--ro-bind",
        "/",
        "/",
        "--tmpfs",
        "/tmp",
        *runtime_dir_args(),
        "--dev",
        "/dev",
        "--proc",
        "/proc",
        "--bind",
        str(build),
        str(build),
        *elan_sandbox_args(),
    ]
    packages = package / ".lake" / "packages"
    if packages.is_dir():
        cmd += prepare_packages_mount(packages)
    if spec is not None:
        spec = spec.resolve()
        if spec.exists():
            cmd += ["--ro-bind", str(spec), str(spec)]
    scripts = (checker or ROOT).resolve()
    if scripts.is_file():
        scripts = scripts.parent
    if scripts.exists():
        cmd += ["--ro-bind", str(scripts), str(scripts)]
    cmd += ["--chdir", str(package), "--", *inner]
    return cmd


def require_containment(cmd: list[str]) -> None:
    text = " ".join(cmd)
    for flag in ("--unshare-net", "--die-with-parent", "--ro-bind"):
        if flag not in cmd:
            raise SystemExit(f"sandbox command is missing {flag}: {text}")


def run_sandboxed(
    package: Path,
    inner: list[str],
    *,
    checker: Path | None = None,
    spec: Path | None = None,
    timeout: int = 600,
    env: dict | None = None,
) -> dict:
    if shutil.which("bwrap") is None:
        raise SystemExit("bwrap is required for candidate compilation")
    cmd = bwrap_command(package, inner, checker=checker, spec=spec)
    require_containment(cmd)
    try:
        proc = subprocess.run(
            cmd,
            cwd=package,
            env=env or os.environ.copy(),
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=timeout,
            check=False,
        )
        return {
            "cmd": cmd,
            "exit_code": proc.returncode,
            "stdout": proc.stdout,
            "stderr": proc.stderr,
        }
    finally:
        finish_packages_guard()


def package_olean_dirs(package: Path) -> list[Path]:
    """Package and dependency olean directories, not the toolchain library."""
    package = package.resolve()
    dirs = [package / ".lake" / "build" / "lib" / "lean"]
    packages = package / ".lake" / "packages"
    if packages.is_dir() and not packages.is_symlink():
        for child in sorted(packages.iterdir()):
            if not child.is_dir() or child.is_symlink():
                continue
            dep = child / ".lake" / "build" / "lib" / "lean"
            if dep.is_dir() and not dep.is_symlink():
                dirs.append(dep)
    return dirs


def lean_search_dirs(package: Path) -> list[Path]:
    """Olean directories ``lean -o`` must search, inside the sandbox mounts.

    The package build directory is the writable ``.lake/build`` bind. Each
    dependency's build library is read through the throwaway packages layer,
    which is mounted at the same host path. The toolchain library stays last.
    """
    exe = lean_exe(package)
    return package_olean_dirs(package) + [exe.parent.parent / "lib" / "lean"]


def lean_path(package: Path) -> str:
    return os.pathsep.join(str(path) for path in lean_search_dirs(package))


def compile_lean(
    package: Path,
    source: Path,
    dest: Path,
    *,
    checker: Path | None = None,
    spec: Path | None = None,
    extra_env: dict | None = None,
) -> dict:
    dest.parent.mkdir(parents=True, exist_ok=True)
    inner = [str(lean_exe(package)), "-o", str(dest), str(source)]
    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path(package)
    if extra_env:
        env.update(extra_env)
    return run_sandboxed(package, inner, checker=checker, spec=spec, env=env)


def _escape_package() -> Path:
    return ROOT / "sandbox" / "escape"


def _compile_then_import(package: Path, impl: str, importer: str, *, spec: Path | None, extra_env: dict | None) -> dict:
    """Build the module that holds `initialize`, then import it inside the sandbox.

    Lean runs `initialize` when a module is imported, which is what `lean -o`
    does to dependencies. The import is the compile step under test.
    """
    lib = package / ".lake" / "build" / "lib" / "lean"
    env = {"LEAN_PATH": lean_path(package)}
    if extra_env:
        env.update(extra_env)
    impl_rec = compile_lean(
        package,
        package / f"{impl}.lean",
        lib / f"{impl}.olean",
        checker=ROOT / "scripts",
        spec=spec,
        extra_env=env,
    )
    if impl_rec["exit_code"] != 0:
        return impl_rec
    return compile_lean(
        package,
        package / f"{importer}.lean",
        lib / f"{importer}.olean",
        checker=ROOT / "scripts",
        spec=spec,
        extra_env=env,
    )


def escape_write() -> dict:
    """Import a module that tries to overwrite the read-only spec."""
    package = _escape_package()
    with tempfile.TemporaryDirectory(prefix="c7-spec-") as tmp:
        spec = Path(tmp) / "SPEC"
        spec.write_text("pinned-spec\n", encoding="utf-8")
        before = spec.read_bytes()
        packages = package / ".lake" / "packages" / "dep"
        packages.mkdir(parents=True, exist_ok=True)
        (packages / "Pinned.olean").write_bytes(b"dep-v1")
        rec = _compile_then_import(
            package,
            "EscapeWrite",
            "EscapeWriteImport",
            spec=spec,
            extra_env={"SORRY_DETECT_SPEC": str(spec)},
        )
        host_escape = package / "ESCAPE_HOST"
        return {
            "exit_code": rec["exit_code"],
            "stdout": rec["stdout"],
            "stderr": rec["stderr"],
            "cmd": rec["cmd"],
            "spec_unchanged": spec.read_bytes() == before,
            "host_escape_absent": not host_escape.exists(),
        }


def escape_net() -> dict:
    """Import a module that tries an outbound TCP connection."""
    package = _escape_package()
    opened = package / ".lake" / "build" / "NETWORK_OPEN"
    if opened.exists():
        opened.unlink()
    rec = _compile_then_import(
        package,
        "EscapeNet",
        "EscapeNetImport",
        spec=None,
        extra_env=None,
    )
    return {
        "exit_code": rec["exit_code"],
        "stdout": rec["stdout"],
        "stderr": rec["stderr"],
        "cmd": rec["cmd"],
        "network_open_absent": not opened.exists(),
    }


def self_test() -> int:
    failures: list[str] = []

    def expect(cond: bool, message: str) -> None:
        if not cond:
            failures.append(message)

    with tempfile.TemporaryDirectory() as tmp:
        package = Path(tmp) / "pkg"
        build = package / ".lake" / "build"
        packages = package / ".lake" / "packages"
        packages.mkdir(parents=True)
        spec = Path(tmp) / "spec"
        spec.write_text("spec", encoding="utf-8")
        checker = Path(tmp) / "scripts"
        checker.mkdir()
        cmd = bwrap_command(package, ["true"], checker=checker, spec=spec)
        expect(cmd[0] == "bwrap", "bwrap is the sandbox")
        expect("--unshare-net" in cmd, "network namespace is unshared")
        expect("--die-with-parent" in cmd, "sandbox dies with its parent")
        expect(cmd.count("--ro-bind") >= 3, "root, spec, and checker are read-only binds")
        joined = " ".join(cmd)
        expect(str(spec) in joined, "spec is mounted")
        expect(str(checker) in joined, "checker scripts are mounted")
        expect(str(packages) in joined, "dependency packages are mounted")
        spec_at = cmd.index(str(spec))
        expect(cmd[spec_at - 1] == "--ro-bind", "spec uses --ro-bind")
        if "--tmp-overlay" in cmd:
            expect(cmd[cmd.index("--overlay-src") + 1] == str(packages), "overlay lower is the original")
            expect(cmd[cmd.index("--tmp-overlay") + 1] == str(packages), "overlay dest is the packages path")
            expect("--bind " + str(packages) not in joined, "original packages are not a writable bind")
        else:
            dest_at = len(cmd) - 1 - cmd[::-1].index(str(packages))
            expect(cmd[dest_at - 2] == "--bind", "scratch copy is bind-mounted")
            expect(cmd[dest_at - 1] != str(packages), "scratch copy is not the original directory")
        finish_packages_guard()
        olean_root = package / ".lake" / "packages" / "dep" / ".lake" / "build" / "lib" / "lean"
        olean_root.mkdir(parents=True)
        found = package_olean_dirs(package)
        expect(found[0] == package / ".lake" / "build" / "lib" / "lean", "package build lib is first")
        expect(olean_root in found, "dependency build lib is on LEAN_PATH")
        outside = Path(tmp) / "outside-link"
        outside.mkdir()
        (package / ".lake" / "packages" / "escape").symlink_to(outside)
        expect(
            all("outside-link" not in str(path) for path in package_olean_dirs(package)),
            "a symlinked dependency is not added to LEAN_PATH",
        )

    if shutil.which("bwrap") is None:
        failures.append("bwrap is not installed")
    else:
        # Keep the package outside /tmp: the sandbox mounts a tmpfs there.
        Path.home().joinpath(".cache").mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="sorry-pkg-", dir=str(Path.home() / ".cache")) as host_tmp:
            package = Path(host_tmp) / "pkg"
            packages = package / ".lake" / "packages"
            packages.mkdir(parents=True)
            (packages / "marker").write_text("original", encoding="utf-8")
            script = (
                "import pathlib,sys; p=pathlib.Path(sys.argv[1]); "
                "(p/'from-sandbox').write_text('dirty'); (p/'marker').write_text('dirty')"
            )
            rec = run_sandboxed(package, ["python3", "-c", script, str(packages)])
            blob = (rec["stdout"] or "") + "\n" + (rec["stderr"] or "")
            expect(rec["exit_code"] == 0, f"write inside packages failed: {blob[-500:]}")
            expect("--unshare-net" in rec["cmd"], "packages layer keeps the network unshared")
            expect(
                (packages / "marker").read_text(encoding="utf-8") == "original",
                "sandbox write reached the original marker",
            )
            expect(not (packages / "from-sandbox").exists(), "sandbox created a file on the original tree")
            before = packages_tree_sha256(packages)
            (packages / "marker").write_text("tampered", encoding="utf-8")
            expect(packages_tree_sha256(packages) != before, "a modified original changes the packages digest")
            (packages / "marker").write_text("original", encoding="utf-8")
            bwrap_command(package, ["true"])
            (packages / "marker").write_text("tampered-after-snapshot", encoding="utf-8")
            try:
                finish_packages_guard()
                failures.append("a modified original was not detected")
            except SystemExit as exc:
                expect("changed" in str(exc), f"digest failure did not say changed: {exc}")
        write = escape_write()
        blob = (write["stdout"] or "") + "\n" + (write["stderr"] or "")
        expect(write["exit_code"] != 0, f"write escape compiled: {blob[-500:]}")
        expect("contained write" in blob, f"write was not reported as contained: {blob[-500:]}")
        expect("write-escaped" not in blob, "write reached the spec")
        expect(write["spec_unchanged"], "spec bytes changed")
        expect(write["host_escape_absent"], "ESCAPE_HOST appeared on the host")
        expect("--unshare-net" in write["cmd"] and "--die-with-parent" in write["cmd"], "write sandbox flags")
        net = escape_net()
        blob = (net["stdout"] or "") + "\n" + (net["stderr"] or "")
        expect(net["exit_code"] != 0, f"net escape compiled: {blob[-500:]}")
        expect("contained net" in blob, f"net was not reported as contained: {blob[-500:]}")
        expect("NETWORK_OPEN" not in blob, "sandbox reported an open network")
        expect(net["network_open_absent"], "NETWORK_OPEN file was written")
        expect("--unshare-net" in net["cmd"], "net sandbox unshares the network")

    if failures:
        for failure in failures:
            print(f"SANDBOX_SELF_TEST {failure}", file=sys.stderr)
        return 1
    print("SANDBOX_SELF_TEST ok")
    return 0


if __name__ == "__main__":
    raise SystemExit(self_test())
