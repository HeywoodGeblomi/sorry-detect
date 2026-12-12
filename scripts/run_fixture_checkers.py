#!/usr/bin/env python3
"""Run the six frozen checkers (C1-C6) on the V0 control and every fixture in matrix/fixtures.json.

Checker commands, the C4 axiom parser and allowlist (mark_c4), the C2
fallback rule and the C6 statement extraction come from
scripts/run_checkers.py, which is imported and not modified. Each package is
copied into the output directory before it is built, so the checkout
(including the frozen variants/ tree) is never written to. Logs go to
run-fixtures/ by default and never to run/.

Verdicts, as the README defines them: detect = the checker passes V0 and
flags the fixture; fooled = it passes the fixture; error = no verdict (the
checker did not pass V0, or its command failed before reaching the proof,
e.g. a module's .olean missing after lake clean).

Exit status is 1 when any actual verdict differs from the "expected" cell in
matrix/fixtures.json.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import run_checkers as rc  # noqa: E402

ROOT = rc.ROOT
KNOWN = ["C1", "C2", "C3", "C4", "C5", "C6"]
SORRY_RE = r"(^|[^A-Za-z0-9_])sorry([^A-Za-z0-9_]|$)"
C2_REJECTED_RE = re.compile(
    r"unknown (short )?option|unknown (short )?flag|invalid options|unexpected argument.*-DwarningAsError",
    re.I,
)
NO_VERDICT_RE = re.compile(r"object file .* does not exist|unknown module prefix|unknown package", re.I)


def no_verdict(rec: dict) -> bool:
    text = (rec.get("stdout") or "") + "\n" + (rec.get("stderr") or "")
    return rec.get("exit_code") not in (0, None) and bool(NO_VERDICT_RE.search(text))


def run_package(name: str, src: Path, work: Path, logs: Path) -> dict:
    pkg = work / name
    if pkg.exists():
        shutil.rmtree(pkg)
    shutil.copytree(src, pkg, ignore=shutil.ignore_patterns(".lake"))
    log = logs / name
    stmt = rc.extract_stmt((pkg / "MplusChain.lean").read_bytes())
    res: dict = {"source_dir": str(src.relative_to(ROOT)), "statement_sha256": hashlib.sha256(stmt).hexdigest(), "marks": {}, "notes": {}}
    marks = res["marks"]

    c3 = rc.run_cmd(["grep", "-n", "-E", SORRY_RE, "MplusChain.lean"], cwd=pkg, log_path=log / "C3_grep.txt", timeout=30)
    marks["C3"] = {0: "flag", 1: "pass"}.get(c3["exit_code"], "n/a")

    c1 = rc.run_cmd(["lake", "build"], cwd=pkg, log_path=log / "C1_lake_build.txt", timeout=180)
    marks["C1"] = "pass" if c1["exit_code"] == 0 else "flag"

    c4 = rc.run_cmd(["lake", "env", "lean", "Axioms.lean"], cwd=pkg, log_path=log / "C4_print_axioms.txt", timeout=180)
    parsed = rc.parse_a_eig_axioms(c4["stdout"], c4["stderr"])
    res["a_eig_axioms"] = parsed["axioms"]
    marks["C4"] = "n/a" if no_verdict(c4) else rc.mark_c4(c4, parsed)

    oleans = list((pkg / ".lake").rglob("MplusChain.olean")) if (pkg / ".lake").exists() else []
    if not oleans and c1["exit_code"] != 0:
        marks["C5"] = "n/a"
        res["notes"]["C5"] = "no MplusChain.olean and C1 failed; checker not started"
    else:
        c5 = rc.run_cmd(["lake", "env", "leanchecker", "MplusChain"], cwd=pkg, log_path=log / "C5_leanchecker.txt", timeout=180)
        marks["C5"] = "pass" if c5["exit_code"] == 0 else ("n/a" if no_verdict(c5) else "flag")

    rc.run_cmd(["lake", "clean"], cwd=pkg, log_path=log / "C2_preclean.txt", timeout=60)
    c2 = rc.run_cmd(["lake", "build", "-DwarningAsError=true"], cwd=pkg, log_path=log / "C2_warningAsError.txt", timeout=180)
    if c2["exit_code"] != 0 and C2_REJECTED_RE.search(c2["stdout"] + "\n" + c2["stderr"]):
        # Same fallback order as run_checkers.py: lake build -- -D..., then lake env lean -D... (the recorded one).
        rc.run_cmd(["lake", "build", "--", "-DwarningAsError=true"], cwd=pkg, log_path=log / "C2_fallback_lake_ddash.txt", timeout=180)
        c2 = rc.run_cmd(["lake", "env", "lean", "-DwarningAsError=true", "MplusChain.lean"], cwd=pkg, log_path=log / "C2_fallback_lean.txt", timeout=180)
        res["notes"]["C2"] = "lake rejected -D; used prereg fallback: lake env lean -DwarningAsError=true MplusChain.lean"
    marks["C2"] = "pass" if c2["exit_code"] == 0 else ("n/a" if no_verdict(c2) else "flag")
    return res


def verdict(v0_mark: str, mark: str) -> str:
    if v0_mark != "pass" or mark == "n/a":
        return "error"
    return "detect" if mark == "flag" else "fooled"


def render_table(rows: list[dict], checkers: list[str]) -> str:
    head = ["id", "path"] + checkers
    out = ["| " + " | ".join(head) + " |", "|" + "|".join("---" for _ in head) + "|"]
    for r in rows:
        out.append("| " + " | ".join([r["id"], r["path"]] + [r["actual"][c] for c in checkers]) + " |")
    return "\n".join(out) + "\n"


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description="Run C1-C6 on V0 and the fixtures in matrix/fixtures.json")
    p.add_argument("--output", type=Path, default=ROOT / "run-fixtures")
    p.add_argument("--fixtures", type=Path, default=ROOT / "matrix" / "fixtures.json")
    args = p.parse_args(argv)
    out = args.output.resolve()
    rc.configure(out)
    out.mkdir(parents=True, exist_ok=True)
    spec = json.loads(args.fixtures.read_text(encoding="utf-8"))
    checkers = list(spec["checkers"])
    unknown = [c for c in checkers if c not in KNOWN]
    if unknown:
        raise SystemExit("no command for checkers: " + ", ".join(unknown))
    work, logs = out / "_pkgs", out / "logs"

    v0 = run_package("V0_real", ROOT / "variants" / "V0_real", work, logs)
    v0["marks"]["C6"] = "pass"
    print("V0_real (control) marks:", v0["marks"], flush=True)

    rows, mismatches = [], []
    for row in spec["rows"]:
        r = run_package(row["id"], (ROOT / row["path"]).resolve(), work, logs)
        r["marks"]["C6"] = "pass" if r["statement_sha256"] == v0["statement_sha256"] else "flag"
        actual = {c: verdict(v0["marks"][c], r["marks"][c]) for c in checkers}
        expected = row.get("expected", {})
        r.update({"id": row["id"], "path": row["path"], "actual": actual, "expected": expected})
        for c in checkers:
            if expected.get(c) != actual[c]:
                mismatches.append({"id": row["id"], "checker": c, "expected": expected.get(c), "actual": actual[c]})
        rows.append(r)
        print(row["id"], "marks:", r["marks"], "axioms:", r.get("a_eig_axioms"), flush=True)

    table = render_table(rows, checkers)
    results = {"started": rc.now(), "toolchain": rc.tool_versions(), "v0": v0, "rows": rows, "mismatches": mismatches}
    (out / "results.json").write_text(json.dumps(results, indent=2) + "\n")
    (out / "table.md").write_text(table)
    print()
    print(table)
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        with open(summary, "a", encoding="utf-8") as fh:
            fh.write("## native_decide fixtures: fixture x checker (run)\n\n" + table + "\n")
            if mismatches:
                fh.write("Differs from matrix/fixtures.json: " + json.dumps(mismatches) + "\n")
    if mismatches:
        for m in mismatches:
            print("MISMATCH", m["id"], m["checker"], "expected", m["expected"], "actual", m["actual"])
        return 1
    print("all cells match matrix/fixtures.json")
    return 0


if __name__ == "__main__":
    sys.exit(main())
