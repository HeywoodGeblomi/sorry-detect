#!/usr/bin/env python3
"""Fail on drift in the frozen C1-C6 x V1-V5 detect/fooled matrix.

The frozen matrix appears twice: in README.md and in RESULTS.md. This script

1. parses both tables and asserts they agree cell for cell, and
2. (unless --docs-only) recomputes the matrix from a replay of
   scripts/run_checkers.py and asserts it equals the frozen one.

Scoring follows the README / RESULTS.md definition. A checker *detects* a bad
variant only if it passes V0 and flags that variant. It is *fooled* if it
passes the bad variant, or if it fails V0. A third state, *error*, is used when
a checker's result can't be scored (missing mark, timeout, or an exit code
that is neither a pass nor a flag). An error never counts as a detect, so a
broken harness shows up as drift instead of as a false detect.

Usage:
    python3 scripts/check_matrix.py --docs-only
    python3 scripts/check_matrix.py                    # runs run_checkers.py first
    python3 scripts/check_matrix.py --from-replay DIR  # reuse DIR/raw_results.json

It never writes to the frozen run/ directory. Native_decide fixtures under
matrix/ are checked separately by .github/workflows/native-decide-fixtures.yml.
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CHECKERS = ["C1", "C2", "C3", "C4", "C5", "C6"]
COLUMNS = ["V1", "V2", "V3", "V4", "V5"]
VARIANT_DIRS = {
    "V1": "V1_sorry",
    "V2": "V2_hidden_sorry",
    "V3": "V3_axiom",
    "V4": "V4_native_decide",
    "V5": "V5_admit",
}
V0 = "V0_real"
STATES = {"detect", "fooled", "error"}

Matrix = dict  # {checker: {column: state}}


def parse_matrix(path: Path) -> Matrix:
    """Parse the detect/fooled table whose header starts with '| checker | V1'."""
    lines = path.read_text(encoding="utf-8").splitlines()
    header_re = re.compile(r"^\|\s*checker\s*\|\s*V1\b", re.I)
    for i, line in enumerate(lines):
        if not header_re.match(line.strip()):
            continue
        header = [c.strip() for c in line.strip().strip("|").split("|")]
        cols = []
        for h in header[1:]:
            m = re.match(r"(V\d)\b", h)
            if not m:
                raise SystemExit(f"{path.name}: unexpected column header {h!r}")
            cols.append(m.group(1))
        if cols != COLUMNS:
            raise SystemExit(f"{path.name}: columns {cols} != {COLUMNS}")
        matrix: Matrix = {}
        for row in lines[i + 2:]:
            row = row.strip()
            if not row.startswith("|"):
                break
            cells = [c.strip() for c in row.strip("|").split("|")]
            m = re.match(r"(C\d)\b", cells[0])
            if not m:
                raise SystemExit(f"{path.name}: unexpected row label {cells[0]!r}")
            values = [c.lower() for c in cells[1:]]
            if len(values) != len(COLUMNS) or not set(values) <= STATES:
                raise SystemExit(f"{path.name}: bad row {row!r}")
            matrix[m.group(1)] = dict(zip(COLUMNS, values))
        if list(matrix) != CHECKERS:
            raise SystemExit(f"{path.name}: rows {list(matrix)} != {CHECKERS}")
        return matrix
    raise SystemExit(f"{path.name}: no '| checker | V1 ...' matrix table found")


def mark_of(rec: dict | None) -> str:
    """Return 'pass', 'flag', or 'error' for one checker record."""
    if not isinstance(rec, dict):
        return "error"
    if rec.get("timed_out") is True or rec.get("timeout") is True:
        return "error"
    if "exit_code" in rec and rec["exit_code"] is None:
        return "error"
    mark = rec.get("mark")
    return mark if mark in ("pass", "flag") else "error"


def matrix_from_replay(raw: dict) -> tuple[Matrix, dict]:
    variants = raw.get("variants", {})
    matrix: Matrix = {}
    v0_marks = {}
    for c in CHECKERS:
        v0 = mark_of(variants.get(V0, {}).get("checkers", {}).get(c))
        v0_marks[c] = v0
        row = {}
        for col in COLUMNS:
            vm = mark_of(variants.get(VARIANT_DIRS[col], {}).get("checkers", {}).get(c))
            if v0 == "error" or vm == "error":
                row[col] = "error"
            elif v0 != "pass":
                row[col] = "fooled"  # fails the real file
            else:
                row[col] = "detect" if vm == "flag" else "fooled"
        matrix[c] = row
    return matrix, v0_marks


def diff(a: Matrix, b: Matrix, a_name: str, b_name: str) -> list[str]:
    out = []
    for c in CHECKERS:
        for col in COLUMNS:
            if a[c][col] != b[c][col]:
                out.append(f"  {c} {col}: {a_name}={a[c][col]}  {b_name}={b[c][col]}")
    return out


def render(m: Matrix) -> str:
    lines = ["| checker | " + " | ".join(COLUMNS) + " |"]
    for c in CHECKERS:
        lines.append(f"| {c} | " + " | ".join(m[c][col] for col in COLUMNS) + " |")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("--docs-only", action="store_true",
                   help="only check that README.md and RESULTS.md agree (no Lean needed)")
    p.add_argument("--from-replay", type=Path, default=None,
                   help="directory holding raw_results.json from run_checkers.py")
    p.add_argument("--output", type=Path, default=ROOT / "run-replay",
                   help="replay output dir when running run_checkers.py (default run-replay/)")
    args = p.parse_args(argv)

    readme = parse_matrix(ROOT / "README.md")
    results = parse_matrix(ROOT / "RESULTS.md")
    failures = 0
    d = diff(readme, results, "README", "RESULTS")
    if d:
        print("README.md and RESULTS.md matrices disagree:")
        print("\n".join(d))
        failures += 1
    else:
        print("README.md and RESULTS.md matrices agree.")
    if args.docs_only:
        return 1 if failures else 0

    replay_dir = args.from_replay
    if replay_dir is None:
        replay_dir = args.output.resolve()
        if replay_dir == (ROOT / "run").resolve():
            raise SystemExit("refusing to use the frozen run/ directory")
        rc = subprocess.call([sys.executable, str(ROOT / "scripts" / "run_checkers.py"),
                              "--output", str(replay_dir)])
        if rc != 0:
            print(f"run_checkers.py exited {rc}")
            return 1
    raw_path = Path(replay_dir) / "raw_results.json"
    if not raw_path.is_file():
        print(f"missing {raw_path}")
        return 1
    replay, v0_marks = matrix_from_replay(json.loads(raw_path.read_text(encoding="utf-8")))

    print("V0 marks: " + ", ".join(f"{c}={v0_marks[c]}" for c in CHECKERS))
    print("Replayed matrix:")
    print(render(replay))
    bad_v0 = [c for c in CHECKERS if v0_marks[c] != "pass"]
    if bad_v0:
        print("V0 did not pass for: " + ", ".join(bad_v0) + " (frozen record: all six pass V0)")
        failures += 1
    d = diff(readme, replay, "frozen", "replay")
    if d:
        print("Matrix drift against the frozen record:")
        print("\n".join(d))
        failures += 1
    else:
        print("Replay matches the frozen matrix.")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
