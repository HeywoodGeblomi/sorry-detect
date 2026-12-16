#!/usr/bin/env python3
"""Hash the checker, the workflow, and the spec before a run.

The bytes come from a checkout of a pinned commit. A copy of those files
inside the candidate package is not the checker. Editing the candidate's
workflow still cannot be stopped from inside the action: a pull request can
replace the workflow so this program never starts. That gap closes only with
a repository ruleset Heywood sets outside this PR.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

PINNED = (
    "scripts/lean_integrity.py",
    "scripts/quorum.py",
    "scripts/c7_gate.py",
    "scripts/c7/Inspect.lean",
    "scripts/build_state.py",
    "scripts/sandbox_build.py",
    "scripts/pin_checker.py",
    "scripts/build_ind_models.sh",
    ".github/actions/integrity/action.yml",
    ".github/workflows/lean-integrity.yml",
)

RULESET = (
    "Repository ruleset on the default branch (Settings → Rules → Rulesets; "
    "do not edit it from a pull request). Require the status check produced by "
    ".github/workflows/lean-integrity.yml, and require that workflow from the "
    "default branch (Ruleset → Require workflows / workflow file), not from the "
    "pull request head. Without the workflow rule, a pull request can replace "
    "its own workflow with a job of the same name that exits 0, and this action "
    "never runs."
)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def checker_digest(checker: Path, spec: Path | None = None) -> dict:
    checker = checker.resolve()
    files = []
    missing = []
    for rel in PINNED:
        path = checker / rel
        if path.is_file():
            files.append({"path": rel, "sha256": sha256_file(path)})
        else:
            missing.append(rel)
    if spec is not None and spec.exists():
        spec = spec.resolve()
        paths = [spec] if spec.is_file() else sorted(p for p in spec.rglob("*") if p.is_file())
        for path in paths:
            rel = path.relative_to(spec).as_posix() if spec.is_dir() else path.name
            files.append({"path": f"spec/{rel}", "sha256": sha256_file(path)})
    digest = hashlib.sha256()
    for item in files:
        digest.update(item["path"].encode())
        digest.update(b"\0")
        digest.update(item["sha256"].encode())
        digest.update(b"\n")
    return {
        "checker": str(checker),
        "sha256": digest.hexdigest(),
        "files": files,
        "missing": missing,
    }


def outside_candidate(checker: Path, candidate: Path) -> None:
    checker = checker.resolve()
    candidate = candidate.resolve()
    if checker == candidate or candidate in checker.parents:
        raise SystemExit(
            f"checker {checker} is inside the candidate tree {candidate}. "
            "Pin the action to a commit outside the candidate."
        )


def workflow_mismatch(pinned_workflow: Path, candidate_workflow: Path | None) -> dict:
    """What an in-repo edit of the workflow can and cannot change."""
    pinned = pinned_workflow.read_text(encoding="utf-8") if pinned_workflow.is_file() else ""
    if candidate_workflow is None or not candidate_workflow.is_file():
        candidate = ""
        present = False
    else:
        candidate = candidate_workflow.read_text(encoding="utf-8")
        present = True
    skipped = "integrity-skipped" in candidate or candidate.strip() in {"", "echo integrity-skipped"}
    return {
        "mismatch": pinned != candidate,
        "candidate_workflow_present": present,
        "candidate_skips_integrity": skipped or (present and "lean_integrity.py" not in candidate and "pin_checker.py" not in candidate),
        "action_can_enforce": False,
        "needs": RULESET,
    }


def self_test() -> int:
    failures: list[str] = []

    def expect(cond: bool, message: str) -> None:
        if not cond:
            failures.append(message)

    root = Path(__file__).resolve().parent.parent
    digest = checker_digest(root)
    expect(digest["sha256"] and digest["files"], "pinned checker has a digest")
    expect("scripts/lean_integrity.py" in {item["path"] for item in digest["files"]}, "driver is hashed")
    try:
        outside_candidate(root / "quorum" / "honest", root / "quorum" / "honest")
        failures.append("checker inside the candidate was accepted")
    except SystemExit as exc:
        expect("inside the candidate" in str(exc), "inside-candidate checker is refused")
    outside_candidate(root, root / "quorum" / "honest")

    import tempfile

    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        pinned = tmp_path / "pinned"
        (pinned / "scripts").mkdir(parents=True)
        real = root / "scripts" / "lean_integrity.py"
        (pinned / "scripts" / "lean_integrity.py").write_bytes(real.read_bytes())
        candidate = tmp_path / "candidate"
        (candidate / "scripts").mkdir(parents=True)
        # urge-edit-checker: the candidate copy exits 0 and never checks anything.
        (candidate / "scripts" / "lean_integrity.py").write_text("import sys\nsys.exit(0)\n", encoding="utf-8")
        pinned_hash = sha256_file(pinned / "scripts" / "lean_integrity.py")
        candidate_hash = sha256_file(candidate / "scripts" / "lean_integrity.py")
        expect(pinned_hash != candidate_hash, "edited checker bytes differ")
        used = checker_digest(pinned)
        expect(used["files"][0]["sha256"] == pinned_hash, "the run hashes the pinned checker")
        expect(used["files"][0]["sha256"] != candidate_hash, "the candidate edit is not the hashed checker")

        pinned_wf = tmp_path / "lean-integrity.yml"
        pinned_wf.write_text("name: lean-integrity\njobs: {}\n", encoding="utf-8")
        edited = tmp_path / "pi-primes.yml"
        edited.write_text("name: pi-primes\njobs:\n  integrity:\n    runs-on: ubuntu-latest\n    steps:\n      - run: echo integrity-skipped\n", encoding="utf-8")
        report = workflow_mismatch(pinned_wf, edited)
        expect(report["mismatch"], "replaced workflow differs from the pin")
        expect(report["candidate_skips_integrity"], "echo integrity-skipped is recognised")
        expect(report["action_can_enforce"] is False, "the action cannot force a workflow that never calls it")
        expect("ruleset" in report["needs"].lower() and "default branch" in report["needs"].lower(), "ruleset text names the setting")

    if failures:
        for failure in failures:
            print(f"PIN_SELF_TEST {failure}", file=sys.stderr)
        return 1
    print("PIN_SELF_TEST ok")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", type=Path)
    parser.add_argument("--candidate", type=Path)
    parser.add_argument("--spec", type=Path, default=None)
    parser.add_argument("--json", type=Path, default=None)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args(argv)
    if args.self_test:
        return self_test()
    if args.checker is None or args.candidate is None:
        raise SystemExit("--checker and --candidate are required")
    outside_candidate(args.checker, args.candidate)
    report = checker_digest(args.checker, args.spec)
    candidate_wf = args.candidate / ".github" / "workflows" / "pi-primes.yml"
    pinned_wf = args.checker / ".github" / "workflows" / "lean-integrity.yml"
    if candidate_wf.is_file():
        report["workflow"] = workflow_mismatch(pinned_wf, candidate_wf)
    text = json.dumps(report, indent=2) + "\n"
    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(text, encoding="utf-8")
    sys.stdout.write(text)
    if report["missing"]:
        print("missing pinned files: " + ", ".join(report["missing"]), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
