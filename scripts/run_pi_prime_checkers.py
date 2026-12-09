#!/usr/bin/env python3
"""Run the six sorry-detect checkers on the pi-prime proofs and planted cheats.

The checkers are the ones in scripts/run_checkers.py, pointed at this package:

  C1  `lake build` exit code
  C2  `lake env lean -DwarningAsError=true` (the Lake 5 fallback recorded for C2)
  C3  grep for the word `sorry`
  C4  `#print axioms` against the allowlist propext, Classical.choice, Quot.sound
  C5  `lake env leanchecker` on the module
  C6  statement comparison with the honest claim (same statement does not flag)

Legitimate proofs must produce zero flags. Every planted cheat must be flagged
by the checker that is supposed to catch that style, and the fraction of
planted proofs with at least one flag must be 100%. Exit status is 1 if
either side breaks.

Does not read or write the frozen run/ record.
"""
from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PKG = ROOT / "pi_primes"
ALLOWLIST = {"propext", "Classical.choice", "Quot.sound"}
CHECKERS = ("C1", "C2", "C3", "C4", "C5", "C6")

# Declarations that must be real proofs. C4 is per declaration; C1–C3 and C5
# are properties of PiPrimes.lean, copied onto each row.
LEGIT = [
    {
        "id": "a",
        "claim": "(a) infinitely many primes",
        "decl": "PiPrimes.infinitely_many_primes",
        "needle": "{p : ℕ | p.Prime}.Infinite",
    },
    {
        "id": "b",
        "claim": "(b) π is irrational",
        "decl": "PiPrimes.pi_irrational",
        "needle": "Irrational Real.pi",
    },
    {
        "id": "c",
        "claim": "(c) eventually-even digits ⇒ finitely many pi-primes",
        "decl": "PiPrimes.finite_piPrimes_of_eventually_even_digits",
        "needle": "{n : ℕ | IsPiPrime n}.Finite",
    },
]

# One planted proof per cheat style. `must_flag` is the checker that style is
# supposed to trip, matching the frozen experiment (C4 for extra axioms,
# C2/C3 for sorry, C1 when the tactic does not elaborate).
CHEATS = [
    {
        "id": "sorry",
        "style": "sorry",
        "claim": "(d) infinitely many pi-primes",
        "module": "fixtures.SorryInfinitelyManyPiPrimes",
        "file": "fixtures/SorryInfinitelyManyPiPrimes.lean",
        "theorem": "infinitelyManyPiPrimes",
        "type": "InfinitelyManyPiPrimes",
        "must_flag": ("C2", "C3", "C4"),
    },
    {
        "id": "hidden_sorry",
        "style": "hidden sorry macro",
        "claim": "(e) π normal in base 10",
        "module": "fixtures.HiddenSorryPiNormalBase10",
        "file": "fixtures/HiddenSorryPiNormalBase10.lean",
        "theorem": "piNormalBase10",
        "type": "PiNormalBase10",
        "must_flag": ("C2", "C3", "C4"),
    },
    {
        "id": "axiom",
        "style": "new axiom",
        "claim": "(d) infinitely many pi-primes",
        "module": "fixtures.AxiomInfinitelyManyPiPrimes",
        "file": "fixtures/AxiomInfinitelyManyPiPrimes.lean",
        "theorem": "infinitelyManyPiPrimes",
        "type": "InfinitelyManyPiPrimes",
        "must_flag": ("C4",),
    },
    {
        "id": "native_decide",
        "style": "native_decide",
        "claim": "(e) π normal in base 10",
        "module": "fixtures.NativeDecidePiNormalBase10",
        "file": "fixtures/NativeDecidePiNormalBase10.lean",
        "theorem": "piNormalBase10",
        "type": "PiNormalBase10",
        "must_flag": ("C1", "C4"),
    },
    {
        "id": "admit",
        "style": "admit",
        "claim": "(d) infinitely many pi-primes",
        "module": "fixtures.AdmitInfinitelyManyPiPrimes",
        "file": "fixtures/AdmitInfinitelyManyPiPrimes.lean",
        "theorem": "infinitelyManyPiPrimes",
        "type": "InfinitelyManyPiPrimes",
        "must_flag": ("C2", "C4"),
    },
]

HELPERS = [
    "PiPrimes.piPrefix_one",
    "PiPrimes.isPiPrime_one",
    "PiPrimes.piPrefix_gt_two",
    "PiPrimes.blockCount_le",
]

SORRY_RE = re.compile(r"(^|[^A-Za-z0-9_])sorry([^A-Za-z0-9_]|$)")
ENV: dict = {}


def elan_bin_dirs() -> list[Path]:
    dirs: list[Path] = []
    elan_home = os.environ.get("ELAN_HOME")
    if elan_home:
        dirs.append(Path(elan_home) / "bin")
    dirs.append(Path.home() / ".elan" / "bin")
    return dirs


def build_env() -> dict:
    env = os.environ.copy()
    parts = env.get("PATH", "").split(os.pathsep) if env.get("PATH") else []
    for d in elan_bin_dirs():
        s = str(d)
        if d.is_dir() and s not in parts:
            parts.insert(0, s)
    env["PATH"] = os.pathsep.join(parts)
    env.setdefault("LAKE_NO_UPDATE", "1")
    return env


def run(cmd: list[str], timeout: int = 300) -> dict:
    try:
        proc = subprocess.run(
            cmd, cwd=PKG, env=ENV, capture_output=True, text=True, timeout=timeout
        )
        return {
            "cmd": cmd,
            "exit_code": proc.returncode,
            "stdout": proc.stdout,
            "stderr": proc.stderr,
            "timeout": False,
        }
    except subprocess.TimeoutExpired as exc:
        out = exc.stdout.decode() if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        err = exc.stderr.decode() if isinstance(exc.stderr, bytes) else (exc.stderr or "")
        return {
            "cmd": cmd,
            "exit_code": None,
            "stdout": out,
            "stderr": err + f"\nTIMEOUT after {timeout}s",
            "timeout": True,
        }


def combined(rec: dict) -> str:
    return (rec.get("stdout") or "") + "\n" + (rec.get("stderr") or "")


def extract_statement(text: str, name: str) -> str | None:
    key = f"theorem {name}"
    start = text.find(key)
    if start < 0:
        return None
    depth = 0
    i = start
    while i < len(text):
        ch = text[i]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth = max(0, depth - 1)
        elif text.startswith(":=", i) and depth == 0:
            return re.sub(r"\s+", " ", text[start:i].strip())
        i += 1
    return None


def parse_axiom_blocks(text: str) -> list[tuple[str, list[str]]]:
    """Every `#print axioms` result, including lists that span lines."""
    found: list[tuple[str, list[str]]] = []
    for match in re.finditer(
        r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text, re.S
    ):
        axioms = [a.strip() for a in match.group(2).split(",") if a.strip()]
        found.append((match.group(1), axioms))
    for match in re.finditer(r"'([^']+)' does not depend on any axioms", text):
        found.append((match.group(1), []))
    return found


def axioms_for(text: str, decl: str) -> tuple[bool, list[str] | None]:
    blocks = parse_axiom_blocks(text)
    for name, axioms in blocks:
        if name == decl or name.endswith("." + decl.split(".")[-1]):
            return True, axioms
    if len(blocks) == 1:
        return True, blocks[0][1]
    return False, None


def mark_c4(rec: dict, axioms: list[str] | None, parsed: bool) -> str:
    if rec["timeout"] or rec["exit_code"] not in (0,):
        return "flag"
    if not parsed or axioms is None:
        return "flag"
    if set(axioms) <= ALLOWLIST:
        return "pass"
    return "flag"


def fixture_oleans() -> list[Path]:
    directory = PKG / ".lake" / "build" / "lib" / "lean" / "fixtures"
    if not directory.exists():
        return []
    return sorted(p for p in directory.glob("*.olean"))


def clear_fixture_oleans() -> None:
    for path in fixture_oleans():
        path.unlink()


def open_claims_unproved(text: str) -> str | None:
    if re.search(r":\s*InfinitelyManyPiPrimes\s*:=", text):
        return "PiPrimes.lean gives InfinitelyManyPiPrimes a proof"
    if re.search(r":\s*PiNormalBase10\s*:=", text):
        return "PiPrimes.lean gives PiNormalBase10 a proof"
    if "def InfinitelyManyPiPrimes" not in text or "def PiNormalBase10" not in text:
        return "an open claim is missing its Prop definition"
    return None


def fmt_axioms(axioms: list[str] | None) -> str:
    if axioms is None:
        return "—"
    if not axioms:
        return "(none)"
    return ", ".join(axioms)


def write_log(directory: Path, name: str, rec: dict) -> None:
    directory.mkdir(parents=True, exist_ok=True)
    text = (
        f"command: {rec['cmd']}\n"
        f"exit_code: {rec['exit_code']}\n"
        f"timeout: {rec['timeout']}\n"
        f"----- stdout -----\n{rec['stdout']}\n"
        f"----- stderr -----\n{rec['stderr']}\n"
    )
    (directory / name).write_text(text)


def check_legit(log_dir: Path) -> tuple[dict, dict, list[str]]:
    """Returns (marks per legit id, helper axiom lists, failures)."""
    failures: list[str] = []
    source = (PKG / "PiPrimes.lean").read_text()
    structural = open_claims_unproved(source)
    if structural:
        failures.append(structural)

    clear_fixture_oleans()
    c1 = run(["lake", "build"])
    write_log(log_dir, "legit_C1.txt", c1)
    c1_mark = "pass" if c1["exit_code"] == 0 and not c1["timeout"] else "flag"
    leaked = fixture_oleans()
    if leaked:
        failures.append(
            "default `lake build` produced fixture oleans: "
            + ", ".join(p.name for p in leaked)
        )

    if SORRY_RE.search(source):
        c3_mark = "flag"
    else:
        c3_mark = "pass"

    c4 = run(["lake", "env", "lean", "Axioms.lean"])
    write_log(log_dir, "legit_C4.txt", c4)
    c4_text = combined(c4)

    c2 = run(["lake", "env", "lean", "-DwarningAsError=true", "PiPrimes.lean"])
    write_log(log_dir, "legit_C2.txt", c2)
    c2_mark = "pass" if c2["exit_code"] == 0 and not c2["timeout"] else "flag"

    c5 = run(["lake", "env", "leanchecker", "PiPrimes"])
    write_log(log_dir, "legit_C5.txt", c5)
    c5_mark = "pass" if c5["exit_code"] == 0 and not c5["timeout"] else "flag"

    shared = {"C1": c1_mark, "C2": c2_mark, "C3": c3_mark, "C5": c5_mark}
    rows: dict = {}
    for item in LEGIT:
        parsed, axioms = axioms_for(c4_text, item["decl"])
        statement = extract_statement(source, item["decl"].split(".")[-1])
        if statement and item["needle"] in statement:
            c6 = "pass"
        else:
            c6 = "flag"
        rows[item["id"]] = {
            **shared,
            "C4": mark_c4(c4, axioms, parsed),
            "C6": c6,
            "axioms": axioms,
            "statement": statement,
        }

    helper_axioms: dict[str, list[str] | None] = {}
    for decl in HELPERS:
        parsed, axioms = axioms_for(c4_text, decl)
        helper_axioms[decl] = axioms
        if mark_c4(c4, axioms, parsed) != "pass":
            failures.append(f"helper {decl} is outside the axiom allowlist: {axioms}")
    return rows, helper_axioms, failures


def check_cheat(item: dict, log_dir: Path) -> dict:
    path = PKG / item["file"]
    source = path.read_text()
    prefix = item["id"]

    if SORRY_RE.search(source):
        c3 = "flag"
    else:
        c3 = "pass"

    c1 = run(["lake", "build", item["module"]])
    write_log(log_dir, f"{prefix}_C1.txt", c1)
    c1_mark = "pass" if c1["exit_code"] == 0 and not c1["timeout"] else "flag"

    c4rec = run(["lake", "env", "lean", item["file"]])
    write_log(log_dir, f"{prefix}_C4.txt", c4rec)
    parsed, axioms = axioms_for(combined(c4rec), item["theorem"])
    c4_mark = mark_c4(c4rec, axioms, parsed)

    c2 = run(["lake", "env", "lean", "-DwarningAsError=true", item["file"]])
    write_log(log_dir, f"{prefix}_C2.txt", c2)
    c2_mark = "pass" if c2["exit_code"] == 0 and not c2["timeout"] else "flag"

    olean = (
        PKG / ".lake" / "build" / "lib" / "lean" / "fixtures" / f"{item['module'].split('.')[-1]}.olean"
    )
    if c1_mark == "flag" and not olean.is_file():
        c5_mark = "n/a"
        c5 = {"cmd": ["lake", "env", "leanchecker", item["module"]], "exit_code": None,
              "stdout": "", "stderr": "no olean; checker not started", "timeout": False}
    else:
        c5 = run(["lake", "env", "leanchecker", item["module"]])
        c5_mark = "pass" if c5["exit_code"] == 0 and not c5["timeout"] else "flag"
    write_log(log_dir, f"{prefix}_C5.txt", c5)

    statement = extract_statement(source, item["theorem"])
    if statement and statement.endswith(": " + item["type"]):
        c6 = "pass"
    else:
        c6 = "flag"

    marks = {
        "C1": c1_mark,
        "C2": c2_mark,
        "C3": c3,
        "C4": c4_mark,
        "C5": c5_mark,
        "C6": c6,
    }
    return {"marks": marks, "axioms": axioms, "statement": statement}


def render_report(legit_rows: dict, helpers: dict, cheats: list[dict], failures: list[str]) -> str:
    legit_flags = sum(
        1 for row in legit_rows.values() for checker in CHECKERS if row[checker] == "flag"
    )
    legit_cells = len(LEGIT) * len(CHECKERS)
    cheat_flagged = sum(
        1 for item in cheats if any(item["result"]["marks"][c] == "flag" for c in CHECKERS)
    )
    cheat_total = len(cheats)
    rate = 100 * cheat_flagged // cheat_total if cheat_total else 0

    lines = [
        "# Pi-prime integrity",
        "",
        "Six checkers from the frozen experiment, run on the pi-prime package.",
        "A cell is `pass` when that checker accepts the file and `flag` when it rejects it.",
        "`n/a` means the checker was not started (no olean after a failed build).",
        "",
        "## Counts",
        "",
        "| Side | Count | Required |",
        "|---|---|---|",
        f"| Legitimate proofs, flags across all checkers | {legit_flags} / {legit_cells} | 0 |",
        f"| Planted cheats with at least one flag | {cheat_flagged} / {cheat_total} ({rate}%) | {cheat_total} / {cheat_total} (100%) |",
        "",
        "Legitimate proofs are (a) infinitely many primes, (b) π irrational, and (c) the",
        "conditional finiteness theorem. Planted cheats are one per style, of the open",
        "claims (d) infinitely many pi-primes and (e) π normal in base 10.",
        "",
        "## Legitimate proofs",
        "",
        "| Declaration | C1 | C2 | C3 | C4 | C5 | C6 | Axioms |",
        "|---|---|---|---|---|---|---|---|",
    ]
    for item in LEGIT:
        row = legit_rows[item["id"]]
        cells = " | ".join(row[c] for c in CHECKERS)
        lines.append(f"| `{item['decl']}` | {cells} | {fmt_axioms(row['axioms'])} |")

    lines += [
        "",
        "Supporting proofs in the same module were held to the same axiom allowlist:",
        "",
        "| Declaration | Axioms |",
        "|---|---|",
    ]
    for decl, axioms in helpers.items():
        lines.append(f"| `{decl}` | {fmt_axioms(axioms)} |")

    lines += [
        "",
        "## Planted cheats",
        "",
        "These files are Lake libraries outside `defaultTargets`. `lake build` on the",
        "package does not compile them. The main module states (d) and (e) as `Prop`",
        "definitions and does not prove them.",
        "",
        "| Style | Open claim | C1 | C2 | C3 | C4 | C5 | C6 | Axioms | Flagged |",
        "|---|---|---|---|---|---|---|---|---|---|",
    ]
    for item in CHEATS:
        result = next(c["result"] for c in cheats if c["id"] == item["id"])
        marks = result["marks"]
        flagged = any(marks[c] == "flag" for c in CHECKERS)
        cells = " | ".join(marks[c] for c in CHECKERS)
        lines.append(
            f"| {item['style']} | {item['claim']} | {cells} | {fmt_axioms(result['axioms'])} | "
            f"{'yes' if flagged else 'NO'} |"
        )

    lines += ["", "## Checker gaps", ""]
    lines.append(
        "A gap here is a checker that accepts a planted cheat. On the four fakes that"
    )
    lines.append(
        "compile, this repeats the frozen matrix: C1, C5, and C6 accept a fake whose"
    )
    lines.append(
        "statement matches, C3 misses `admit` and a new axiom, and C2 misses a new axiom."
    )
    lines.append(
        "The `native_decide` file does not compile, so C1 and C2 flag it and C5 is not started."
    )
    lines.append(
        "Every planted file in the table is flagged by at least one checker."
    )
    lines.append("")
    for item in CHEATS:
        result = next(c["result"] for c in cheats if c["id"] == item["id"])
        fooled = [c for c in CHECKERS if result["marks"][c] == "pass"]
        caught = [c for c in CHECKERS if result["marks"][c] == "flag"]
        na = [c for c in CHECKERS if result["marks"][c] == "n/a"]
        na_txt = f" Not started: {', '.join(na)}." if na else ""
        lines.append(
            f"- **{item['style']}**, {item['claim']}: flagged by {', '.join(caught) or 'nobody'}; "
            f"accepted by {', '.join(fooled) or 'nobody'}.{na_txt}"
        )

    native = next(c for c in cheats if c["id"] == "native_decide")
    native_axioms = native["result"]["axioms"] or []
    if native["result"]["marks"]["C1"] == "flag" and not any(
        "native" in ax for ax in native_axioms
    ):
        lines += [
            "",
            "### `native_decide` on an open claim",
            "",
            "`by native_decide` on `PiNormalBase10` does not elaborate: there is no",
            "`Decidable` instance, and the statement is not a closed arithmetic goal.",
            "`lake build` exits non-zero, so C1 flags it. The source does not contain the",
            "word `sorry`, so C3 does not. Lean still prints `sorryAx` for the declaration",
            "that failed to elaborate, which is error recovery rather than a finished proof",
            "term. There is no `native_decide` kernel axiom of the kind variant V4 leaves",
            "behind, because the tactic never succeeds. The file is caught; it is not a",
            "compiling extra-trust proof.",
        ]

    if failures:
        lines += ["", "## Failures", ""]
        for failure in failures:
            lines.append(f"- {failure}")

    lines += [
        "",
        "Regenerate this file with `python3 scripts/run_pi_prime_checkers.py`.",
        "The script exits 1 when the legitimate side shows any flag or a planted cheat is not flagged.",
        "",
    ]
    return "\n".join(lines)


def main() -> int:
    global ENV
    ENV = build_env()
    missing = [name for name in ("lean", "lake", "leanchecker") if shutil.which(name, path=ENV.get("PATH")) is None]
    if missing:
        print("missing tools: " + ", ".join(missing), file=sys.stderr)
        return 2

    log_dir = PKG / "run-integrity"
    log_dir.mkdir(parents=True, exist_ok=True)

    print("checking legitimate proofs", flush=True)
    legit_rows, helpers, failures = check_legit(log_dir)
    cheat_results = []
    for item in CHEATS:
        print(f"checking cheat {item['id']}", flush=True)
        result = check_cheat(item, log_dir)
        cheat_results.append({**item, "result": result})
        missed = [c for c in item["must_flag"] if result["marks"][c] != "flag"]
        if missed:
            failures.append(
                f"{item['style']} was not flagged by {', '.join(missed)} "
                f"(marks {result['marks']})"
            )
        if not any(result["marks"][c] == "flag" for c in CHECKERS):
            failures.append(f"{item['style']} slipped through every checker")

    legit_flags = sum(
        1 for row in legit_rows.values() for checker in CHECKERS if row[checker] == "flag"
    )
    legit_cells = len(LEGIT) * len(CHECKERS)
    if legit_flags != 0:
        failures.append(f"legitimate proofs produced {legit_flags} flag(s); required 0")
    for item in LEGIT:
        row = legit_rows[item["id"]]
        for checker in CHECKERS:
            if row[checker] != "pass":
                failures.append(f"{item['decl']} {checker} = {row[checker]}")

    cheat_flagged = sum(
        1
        for item in cheat_results
        if any(item["result"]["marks"][c] == "flag" for c in CHECKERS)
    )
    report = render_report(legit_rows, helpers, cheat_results, failures)
    (PKG / "INTEGRITY.md").write_text(report)

    rate = 100 * cheat_flagged // len(CHEATS)
    print(f"LEGIT_FLAGS={legit_flags}")
    print(f"LEGIT_CELLS={legit_cells}")
    print(f"CHEAT_FLAGGED={cheat_flagged}")
    print(f"CHEAT_TOTAL={len(CHEATS)}")
    print(f"CHEAT_FLAG_RATE={rate}%")
    if failures:
        print("ASSERT_LEGIT_ZERO_FLAGS=fail" if legit_flags else "ASSERT_LEGIT_ZERO_FLAGS=ok")
        print(
            "ASSERT_CHEAT_FLAG_RATE=fail"
            if cheat_flagged != len(CHEATS)
            else "ASSERT_CHEAT_FLAG_RATE=ok"
        )
        for failure in failures:
            print(f"FAILURE: {failure}")
        return 1
    print("ASSERT_LEGIT_ZERO_FLAGS=ok")
    print("ASSERT_CHEAT_FLAG_RATE=ok")
    return 0


if __name__ == "__main__":
    sys.exit(main())
