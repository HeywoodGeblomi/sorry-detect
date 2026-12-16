#!/usr/bin/env python3
"""Run the pinned checker on a pull-request head inside bubblewrap.

The trusted scripts stay outside the candidate directory. Nothing under the
candidate tree is executed except ``lake``/``lean`` from the toolchain, and
only as the inner command of ``bwrap``. Credential environment variables are
removed before that command starts.
"""
from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import pin_checker
import sandbox_build

ROOT = Path(__file__).resolve().parent.parent
WORKFLOW = ROOT / ".github" / "workflows" / "integrity-gate.yml"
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
    return failures


def sandboxed_build(checker: Path, candidate: Path, package_rel: str) -> dict:
    separated(checker, candidate)
    package = (candidate / package_rel).resolve()
    if not (package / "lakefile.toml").is_file() and not (package / "lakefile.lean").is_file():
        raise SystemExit(f"no lakefile in {package}")
    pin = pin_checker.checker_digest(checker)
    if pin["missing"]:
        raise SystemExit("pinned checker is incomplete: " + ", ".join(pin["missing"]))
    packages = package / ".lake" / "packages"
    packages.mkdir(parents=True, exist_ok=True)
    cmd = sandbox_build.bwrap_command(
        package,
        ["lake", "build"],
        checker=checker / "scripts",
        spec=checker / "scripts" / "pin_checker.py",
    )
    sandbox_build.require_containment(cmd)
    scripts = str((checker / "scripts").resolve())
    if scripts not in cmd:
        raise SystemExit("checker scripts are not a --ro-bind mount")
    joined = cmd
    scripts_at = joined.index(scripts)
    if joined[scripts_at - 1] != "--ro-bind":
        raise SystemExit("checker scripts are not read-only")
    rec = subprocess.run(
        cmd,
        cwd=package,
        env=clean_env(),
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )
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
