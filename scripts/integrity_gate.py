#!/usr/bin/env python3
"""Run the pinned checker on a pull-request head inside bubblewrap.

The trusted scripts stay outside the candidate directory. The host process
never execs ``lake``, ``lean``, or ``elan``: those names appear only after
``bwrap``'s ``--``. It does not open ``lakefile.toml`` or ``lakefile.lean``.
The only candidate file it reads is ``lean-toolchain``, and only when the
text matches ``TOOLCHAIN_RE``. Credential environment variables are removed
before ``bwrap`` starts.
"""
from __future__ import annotations

import os
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import pin_checker
import sandbox_build

ROOT = Path(__file__).resolve().parent.parent
WORKFLOW = ROOT / ".github" / "workflows" / "integrity-gate.yml"
# Host-side use of the candidate toolchain string. Anything else is rejected
# before a sandbox starts. The pattern is a Lean release name, not a shell line.
TOOLCHAIN_RE = re.compile(r"^leanprover/lean4:v4\.\d+\.\d+(?:-rc\d+)?$")
HOST_TOOLS = {"lake", "lean", "elan"}

DROPPED_ENV = {
    "GITHUB_TOKEN",
    "GH_TOKEN",
    "ACTIONS_RUNTIME_TOKEN",
    "ACTIONS_ID_TOKEN_REQUEST_TOKEN",
    "ACTIONS_ID_TOKEN_REQUEST_URL",
}


def clean_env() -> dict:
    return {
        key: value
        for key, value in os.environ.items()
        if key not in DROPPED_ENV and not key.endswith("_TOKEN") and "SECRET" not in key
    }


def separated(checker: Path, candidate: Path) -> None:
    checker = checker.resolve()
    candidate = candidate.resolve()
    pin_checker.outside_candidate(checker, candidate)
    if checker == candidate or checker.is_relative_to(candidate):
        raise SystemExit(f"checker {checker} is inside the candidate tree {candidate}")


def workflow_failures(text: str) -> list[str]:
    failures = []
    if "pull_request_target:" not in text:
        failures.append("missing pull_request_target")
    for kind in ("opened", "synchronize", "reopened"):
        if kind not in text:
            failures.append(f"missing trigger type {kind}")
    if "github.event.pull_request.head.sha" not in text:
        failures.append("checkout does not use head.sha")
    if "head.ref" in text:
        failures.append("checkout uses head.ref")
    if text.count("persist-credentials: false") < 2:
        failures.append("both checkouts need persist-credentials: false")
    checker_at = text.find("path: checker")
    candidate_at = text.find("path: candidate")
    if checker_at < 0 or candidate_at < 0:
        failures.append("checker and candidate paths are required")
    elif checker_at > candidate_at:
        failures.append("trusted checker checkout must come before the pull request head")
    if "id-token" in text or "attestations:" in text:
        failures.append("the gate must not have id-token or attestations permission")
    if "integrity-gate:" not in text:
        failures.append("job name integrity-gate is missing")
    # The run steps may mention the candidate only as an argument to the trusted script.
    for line in text.splitlines():
        stripped = line.strip()
        if stripped.startswith("run:") and "candidate/" in stripped and "checker/scripts" not in stripped:
            failures.append(f"run step executes a candidate path: {stripped}")
    # Host steps do not run lake, lean, or elan. The elan binary bootstrap is the
    # installer URL only: it is not given the candidate and does not install a toolchain.
    blocks = re.split(r"\n\s*- name:", text)
    for block in blocks:
        body = "\n".join(line for line in block.splitlines() if "run:" in line or line.startswith("          "))
        if "elan-init.sh" in block:
            if "candidate" in block or "lean-toolchain" in block or "lake" in block:
                failures.append("elan bootstrap is given the candidate or a lakefile")
            continue
        for word in ("lake", "lean", "elan"):
            # `.elan/bin` is a path prefix, not an invocation.
            if re.search(rf"(^|[^A-Za-z0-9_./]){word}([^A-Za-z0-9_]|$)", body):
                failures.append(f"workflow run step mentions {word} outside bwrap")
    return failures


def read_toolchain(package: Path) -> str:
    """Plain read of lean-toolchain. The lakefile is not opened."""
    path = package / "lean-toolchain"
    text = path.read_text(encoding="utf-8").strip()
    if TOOLCHAIN_RE.fullmatch(text) is None:
        raise SystemExit(f"lean-toolchain is not an allowlisted toolchain name: {text!r}")
    return text


def run_bwrap(cmd: list[str]) -> subprocess.CompletedProcess:
    """The only host subprocess. lake, lean, and elan are inner argv only."""
    if not cmd or Path(cmd[0]).name != "bwrap":
        raise SystemExit("refusing a host command that is not bwrap")
    if "--" not in cmd:
        raise SystemExit("bwrap argv has no inner command")
    if Path(cmd[0]).name in HOST_TOOLS:
        raise SystemExit("refusing to exec lake, lean, or elan on the host")
    return subprocess.run(
        cmd,
        env=clean_env(),
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )


def install_toolchain(toolchain: str) -> subprocess.CompletedProcess:
    if TOOLCHAIN_RE.fullmatch(toolchain) is None:
        raise SystemExit("refusing to install a toolchain that failed the allowlist")
    home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    home.mkdir(parents=True, exist_ok=True)
    # Network stays available for the download. The candidate tree is not the cwd,
    # and elan is not exec'd until bwrap starts.
    cmd = [
        "bwrap",
        "--die-with-parent",
        "--ro-bind",
        "/",
        "/",
        "--bind",
        str(home),
        str(home),
        "--",
        "elan",
        "toolchain",
        "install",
        toolchain,
    ]
    return run_bwrap(cmd)


def sandboxed_build(checker: Path, candidate: Path, package_rel: str) -> dict:
    separated(checker, candidate)
    package = (candidate / package_rel).resolve()
    toolchain = read_toolchain(package)
    pin = pin_checker.checker_digest(checker)
    if pin["missing"]:
        raise SystemExit("pinned checker is incomplete: " + ", ".join(pin["missing"]))
    installed = install_toolchain(toolchain)
    if installed.returncode != 0:
        return {
            "cmd": installed.args,
            "exit_code": installed.returncode,
            "stdout": installed.stdout,
            "stderr": installed.stderr,
            "checker_sha256": pin["sha256"],
        }
    cmd = sandbox_build.bwrap_command(
        package,
        ["lake", "build"],
        checker=checker / "scripts",
        spec=checker / "scripts" / "pin_checker.py",
    )
    sandbox_build.require_containment(cmd)
    scripts = str((checker / "scripts").resolve())
    if scripts not in cmd or cmd[cmd.index(scripts) - 1] != "--ro-bind":
        raise SystemExit("checker scripts are not a --ro-bind mount")
    try:
        rec = run_bwrap(cmd)
    finally:
        sandbox_build.finish_packages_guard()
    return {
        "cmd": cmd,
        "exit_code": rec.returncode,
        "stdout": rec.stdout,
        "stderr": rec.stderr,
        "checker_sha256": pin["sha256"],
    }


def self_test() -> int:
    failures = workflow_failures(WORKFLOW.read_text(encoding="utf-8"))
    text = WORKFLOW.read_text(encoding="utf-8")
    if "checker/scripts/integrity_gate.py" not in text:
        failures.append("the gate does not call the trusted script")
    env = clean_env()
    if "GITHUB_TOKEN" in env or any(key.endswith("_TOKEN") for key in env):
        # The test process may not have a token. If it does, clean_env must drop it.
        failures.append("clean_env kept a token")
    os.environ["GITHUB_TOKEN"] = "should-not-leak"
    if "GITHUB_TOKEN" in clean_env():
        failures.append("GITHUB_TOKEN survived clean_env")
    os.environ.pop("GITHUB_TOKEN", None)
    if TOOLCHAIN_RE.fullmatch("leanprover/lean4:v4.37.0") is None:
        failures.append("v4.37.0 is not allowlisted")
    for bad in ("leanprover/lean4:v4.37.0; elan", "leanprover/lean4:v4.37.0\n", "/tmp/evil"):
        if TOOLCHAIN_RE.fullmatch(bad) is not None:
            failures.append(f"allowlist accepted {bad!r}")
    import tempfile

    with tempfile.TemporaryDirectory() as tmp:
        package = Path(tmp) / "pkg"
        package.mkdir()
        (package / "lakefile.toml").write_text("name = 'must-not-be-parsed'\n", encoding="utf-8")
        (package / "lakefile.toml").chmod(0)
        (package / "lean-toolchain").write_text("not a toolchain\n", encoding="utf-8")
        try:
            read_toolchain(package)
            failures.append("bad lean-toolchain was accepted")
        except SystemExit:
            pass
        (package / "lean-toolchain").chmod(0o644)
        (package / "lean-toolchain").write_text("leanprover/lean4:v4.37.0\n", encoding="utf-8")
        seen: list[list[str]] = []

        def fake_run(cmd, **_kwargs):
            seen.append(list(cmd))
            return subprocess.CompletedProcess(cmd, 0, "", "")

        original = subprocess.run
        subprocess.run = fake_run
        try:
            sandboxed_build(ROOT, Path(tmp), "pkg")
        except SystemExit as exc:
            failures.append(f"sandboxed_build refused an allowlisted toolchain: {exc}")
        finally:
            subprocess.run = original
        if not seen:
            failures.append("sandboxed_build did not record a command")
        for cmd in seen:
            if Path(cmd[0]).name != "bwrap":
                failures.append(f"host command is not bwrap: {cmd[:3]}")
            if "--" not in cmd:
                failures.append("bwrap command has no inner argv")
                continue
            outer = cmd[: cmd.index("--")]
            for word in outer:
                if Path(word).name in HOST_TOOLS:
                    failures.append(f"{Path(word).name} is outside bwrap")
    if failures:
        for failure in failures:
            print(f"GATE_SELF_TEST {failure}", file=sys.stderr)
        return 1
    print("GATE_SELF_TEST ok")
    print("check name: integrity-gate")
    return 0


def main(argv: list[str] | None = None) -> int:
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--checker", type=Path)
    parser.add_argument("--candidate", type=Path)
    parser.add_argument("--package", default="quorum/honest")
    args = parser.parse_args(argv)
    if args.self_test:
        return self_test()
    if args.checker is None or args.candidate is None:
        raise SystemExit("--checker and --candidate are required")
    rec = sandboxed_build(args.checker, args.candidate, args.package)
    sys.stdout.write(rec["stdout"])
    sys.stderr.write(rec["stderr"])
    print(f"checker_sha256 {rec['checker_sha256']}")
    return rec["exit_code"]


if __name__ == "__main__":
    raise SystemExit(main())
