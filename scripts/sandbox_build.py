#!/usr/bin/env python3
"""Run candidate compilation inside bubblewrap.

``lake build`` and ``lean -o`` elaborate ``@[init]`` and ``initialize`` while
they compile. That happens before C7 loads oleans. The compile step therefore
runs in its own sandbox: ``--unshare-net``, ``--die-with-parent``, and
``--ro-bind`` for the spec, the checker scripts, and ``.lake/packages``.
Only the package ``.lake/build`` directory is writable.
"""
from __future__ import annotations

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


def bwrap_command(
    package: Path,
    inner: list[str],
    *,
    checker: Path | None = None,
    spec: Path | None = None,
) -> list[str]:
    """Argv for one sandboxed command. Later binds override earlier ones."""
    package = package.resolve()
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
        "--tmpfs",
        "/run/user",
        "--dev",
        "/dev",
        "--proc",
        "/proc",
        "--bind",
        str(build),
        str(build),
    ]
    packages = package / ".lake" / "packages"
    if packages.is_dir():
        cmd += ["--ro-bind", str(packages), str(packages)]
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


def lean_path(package: Path) -> str:
    exe = lean_exe(package)
    stdlib = exe.parent.parent / "lib" / "lean"
    build = package / ".lake" / "build" / "lib" / "lean"
    return f"{build}{os.pathsep}{stdlib}"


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
        # The packages mount is read-only and comes after the writable build bind.
        pkg_at = cmd.index(str(packages))
        expect(cmd[pkg_at - 1] == "--ro-bind", "packages use --ro-bind")
        spec_at = cmd.index(str(spec))
        expect(cmd[spec_at - 1] == "--ro-bind", "spec uses --ro-bind")

    if shutil.which("bwrap") is None:
        failures.append("bwrap is not installed")
    else:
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
