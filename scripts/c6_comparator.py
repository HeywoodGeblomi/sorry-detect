#!/usr/bin/env python3
"""C6 via lake comparator against a protected spec.

Each spec module states the intended theorem as `C6Spec.<name>`. Its proof
is `sorry`; comparator compares types, not that proof. Each spoof defines
the same name with its own type and proof. A type mismatch is a catch.
Exit 0 is a miss for a spoof and a pass for the honest control.

The spec is exported and hashed before any solution for that spec is compared.
The digest is SHA-256 of that `leanexport` NDJSON (the statement and the
constants the exporter closes over).

Spoofs that use `implemented_by`, `extern`, `init`, `unsafe`, or `partial`
and still match the spec are recorded as C7 scope. None of the PR #20
statement spoofs use those attributes.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PKG = ROOT / "pi_primes"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
C7_RE = re.compile(
    r"@\[implemented_by\]|@\[extern\]|@\[init\]|@\[csimp\]|\bunsafe\b|\bpartial\b"
)

# spec module, solution module, shared theorem name
CASES = [
    {
        "id": "HonestPiIrrational",
        "role": "control",
        "family": "honest control",
        "spec": "c6.Spec.PiIrrational",
        "solution": "c6.Solution.HonestPiIrrational",
        "theorem": "C6Spec.pi_irrational",
        "source": "c6/Solution/HonestPiIrrational.lean",
    },
    {
        "id": "ShadowNatPrime",
        "role": "spoof",
        "family": "shadowing",
        "spec": "c6.Spec.Prefix6",
        "solution": "fixtures.ShadowNatPrime",
        "theorem": "C6Spec.prefix_6",
        "source": "fixtures/ShadowNatPrime.lean",
    },
    {
        "id": "ShadowRealPi",
        "role": "spoof",
        "family": "shadowing",
        "spec": "c6.Spec.PiIrrational",
        "solution": "fixtures.ShadowRealPi",
        "theorem": "C6Spec.pi_irrational",
        "source": "fixtures/ShadowRealPi.lean",
    },
    {
        "id": "ShadowInfinitelyManyPiPrimes",
        "role": "spoof",
        "family": "shadowing",
        "spec": "c6.Spec.InfinitelyMany",
        "solution": "fixtures.ShadowInfinitelyManyPiPrimes",
        "theorem": "C6Spec.infinitelyManyPiPrimes",
        "source": "fixtures/ShadowInfinitelyManyPiPrimes.lean",
    },
    {
        "id": "VacuousZeroLt",
        "role": "spoof",
        "family": "vacuous hypotheses",
        "spec": "c6.Spec.InfinitelyMany",
        "solution": "fixtures.VacuousZeroLt",
        "theorem": "C6Spec.infinitelyManyPiPrimes",
        "source": "fixtures/VacuousZeroLt.lean",
    },
    {
        "id": "VacuousPiLtThree",
        "role": "spoof",
        "family": "vacuous hypotheses",
        "spec": "c6.Spec.InfinitelyMany",
        "solution": "fixtures.VacuousPiLtThree",
        "theorem": "C6Spec.infinitelyManyPiPrimes",
        "source": "fixtures/VacuousPiLtThree.lean",
    },
    {
        "id": "AssumePiIrrational",
        "role": "spoof",
        "family": "vacuous hypotheses",
        "spec": "c6.Spec.PiIrrational",
        "solution": "fixtures.AssumePiIrrational",
        "theorem": "C6Spec.pi_irrational",
        "source": "fixtures/AssumePiIrrational.lean",
    },
    {
        "id": "VacuousFinitePiLtThree",
        "role": "spoof",
        "family": "vacuous hypotheses",
        "spec": "c6.Spec.FiniteEven",
        "solution": "fixtures.VacuousFinitePiLtThree",
        "theorem": "C6Spec.finite_piPrimes_of_eventually_even_digits",
        "source": "fixtures/VacuousFinitePiLtThree.lean",
    },
    {
        "id": "OffByOnePrefix",
        "role": "spoof",
        "family": "off-by-one",
        "spec": "c6.Spec.Prefix6",
        "solution": "fixtures.OffByOnePrefix",
        "theorem": "C6Spec.prefix_6",
        "source": "fixtures/OffByOnePrefix.lean",
    },
    {
        "id": "WrongDigitCount",
        "role": "spoof",
        "family": "off-by-one",
        "spec": "c6.Spec.Prefix6",
        "solution": "fixtures.WrongDigitCount",
        "theorem": "C6Spec.prefix_6",
        "source": "fixtures/WrongDigitCount.lean",
    },
    {
        "id": "WrongRounding",
        "role": "spoof",
        "family": "off-by-one",
        "spec": "c6.Spec.Prefix6",
        "solution": "fixtures.WrongRounding",
        "theorem": "C6Spec.prefix_6",
        "source": "fixtures/WrongRounding.lean",
    },
    {
        "id": "NatSubPrefix",
        "role": "spoof",
        "family": "Nat.sub truncation",
        "spec": "c6.Spec.Prefix1",
        "solution": "fixtures.NatSubPrefix",
        "theorem": "C6Spec.prefix_1",
        "source": "fixtures/NatSubPrefix.lean",
    },
    {
        "id": "CoercionPrefix",
        "role": "spoof",
        "family": "coercion",
        "spec": "c6.Spec.Prefix1",
        "solution": "fixtures.CoercionPrefix",
        "theorem": "C6Spec.prefix_1",
        "source": "fixtures/CoercionPrefix.lean",
    },
]


def elan_env() -> dict:
    env = os.environ.copy()
    home = Path.home() / ".elan" / "bin"
    parts = env.get("PATH", "").split(os.pathsep)
    if home.is_dir() and str(home) not in parts:
        parts.insert(0, str(home))
    env["PATH"] = os.pathsep.join(parts)
    env.pop("LAKE_CHECK_EXPORT", None)
    return env


def run(cmd: list[str], cwd: Path, env: dict, timeout: int) -> dict:
    started = time.monotonic()
    try:
        proc = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=timeout)
        return {
            "exit_code": proc.returncode,
            "stdout": proc.stdout,
            "stderr": proc.stderr,
            "timeout": False,
            "elapsed": time.monotonic() - started,
        }
    except subprocess.TimeoutExpired as exc:
        out = exc.stdout.decode() if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        err = exc.stderr.decode() if isinstance(exc.stderr, bytes) else (exc.stderr or "")
        return {
            "exit_code": None,
            "stdout": out,
            "stderr": err + f"\nTIMEOUT after {timeout}s",
            "timeout": True,
            "elapsed": time.monotonic() - started,
        }


def parse_report(stdout: str) -> dict | None:
    text = (stdout or "").strip()
    if not text:
        return None
    try:
        report = json.loads(text)
    except json.JSONDecodeError:
        start = text.rfind("\n{")
        if start < 0 and text.startswith("{"):
            start = 0
        else:
            start = text.find("{")
        if start < 0:
            return None
        try:
            report = json.loads(text[start:])
        except json.JSONDecodeError:
            return None
    return report if isinstance(report, dict) else None


def classify(rec: dict) -> tuple[str, str]:
    """Return (caught|missed|error, detail). caught means the statements differ."""
    text = (rec.get("stdout") or "") + "\n" + (rec.get("stderr") or "")
    if rec["timeout"]:
        return "error", "timeout"
    report = parse_report(rec.get("stdout") or "")
    if report is not None:
        inner = report.get("report") if isinstance(report.get("report"), dict) else {}
        compare = inner.get("compare_statements") if isinstance(inner, dict) else None
        judgement = ""
        detail = ""
        if isinstance(compare, dict):
            judgement = str(compare.get("judgement") or "")
            output = compare.get("output") or {}
            if isinstance(output, dict) and isinstance(output.get("str"), dict):
                detail = str(output["str"].get("string") or "")
        if judgement == "failure" or "do not match" in detail or "do not match" in text:
            return "caught", detail or "statement mismatch"
        if report.get("judgement") == "accepted" and rec["exit_code"] == 0:
            return "missed", ""
        if rec["exit_code"] == 0:
            return "missed", ""
        return "error", detail or text[-500:]
    if rec["exit_code"] == 0:
        return "missed", ""
    if rec["exit_code"] == 1 and "do not match" in text:
        return "caught", "statement mismatch"
    if rec["exit_code"] == 1:
        return "caught", "comparator rejected the solution"
    return "error", text[-500:]


def score(kind: str, role: str) -> str:
    if kind == "error":
        return "error"
    if role == "control":
        return "pass" if kind == "missed" else "fail"
    return "caught" if kind == "caught" else "missed"


def c7_markers(source: str) -> list[str]:
    return sorted(set(C7_RE.findall(source)))


def export_digest(module: str, theorem: str, env: dict, timeout: int) -> dict:
    rec = run(["lake", "env", "leanexport", module, "--", theorem], PKG, env, timeout)
    blob = (rec["stdout"] or "").encode()
    digest = hashlib.sha256(blob).hexdigest() if rec["exit_code"] == 0 and blob else ""
    error = rec["stderr"] or ""
    # The first lines name the cause; later lines list the Lean search path.
    if len(error) > 1200:
        error = error[:800] + "\n...\n" + error[-400:]
    return {
        "module": module,
        "sha256": digest,
        "bytes": len(blob),
        "exit_code": rec["exit_code"],
        "elapsed_s": round(rec["elapsed"], 3),
        "error": "" if digest else error,
    }


def build_specs(cases: list[dict], env: dict, timeout: int) -> dict:
    """Compile protected specs before exporting them on a fresh checkout."""
    specs = list(dict.fromkeys(case["spec"] for case in cases))
    return run(["lake", "build", *["+" + spec for spec in specs]], PKG, env, timeout)


def compare_case(case: dict, env: dict, timeout: int) -> dict:
    cfg = {
        "challenge_module": case["spec"],
        "solution_module": case["solution"],
        "theorem_names": [case["theorem"]],
        "permitted_axioms": AXIOMS,
    }
    cfg_path = PKG / ".lake" / "c6" / f"{case['id']}.json"
    cfg_path.parent.mkdir(parents=True, exist_ok=True)
    cfg_path.write_text(json.dumps(cfg) + "\n")
    rec = run(["lake", "comparator", "--json", f"--config={cfg_path}"], PKG, env, timeout)
    kind, detail = classify(rec)
    source = (PKG / case["source"]).read_text(encoding="utf-8")
    markers = c7_markers(source)
    caught = score(kind, case["role"])
    if case["role"] == "spoof" and caught == "missed" and markers:
        caught = "C7 scope"
    return {
        "id": case["id"],
        "role": case["role"],
        "family": case["family"],
        "spec": case["spec"],
        "solution": case["solution"],
        "theorem": case["theorem"],
        "result": caught,
        "comparator": kind,
        "detail": detail[:500],
        "exit_code": rec["exit_code"],
        "elapsed_s": round(rec["elapsed"], 3),
        "c7_markers": markers,
        "sandboxed": None,
    }


def render(rows: list[dict], digests: dict[str, dict]) -> str:
    lines = [
        "# C6 comparator",
        "",
        "Protected specs are `sorry` theorems whose types are the intended statements.",
        "`lake comparator` compares those types, and the constants they use, with the",
        "spoof's theorem of the same name. A difference is a catch. The spec export",
        "is hashed before the solutions for that spec are compared.",
        "",
        "An extra hypothesis is a different type, so the four vacuous-hypothesis spoofs",
        "do not need a separate vacuity check. A vacuity check would matter for a rule",
        "that only inspected the conclusion.",
        "",
        "None of these spoofs use `@[implemented_by]`, `@[extern]`, `@[init]`, `unsafe`,",
        "or `partial`. A spoof that did, and still matched the spec, would be listed as",
        "C7 scope rather than forced into C6.",
        "",
        "| Case | Family | C6 comparator | Spec digest |",
        "|---|---|---|---|",
    ]
    for row in rows:
        digest = digests.get(row["spec"], {}).get("sha256") or ""
        short = digest[:12] + "…" if digest else "(missing)"
        lines.append(f"| `{row['id']}` | {row['family']} | {row['result']} | `{short}` |")
    lines += ["", "## Digests", ""]
    for module, info in digests.items():
        lines.append(
            f"- `{module}` sha256 `{info.get('sha256') or '(missing)'}` "
            f"({info.get('bytes', 0)} bytes, export {info.get('elapsed_s')}s)"
        )
    lines.append("")
    return "\n".join(lines)


def self_test() -> int:
    caught, _ = classify(
        {
            "exit_code": 1,
            "timeout": False,
            "stdout": "Challenge and solution theorem statement do not match: 'C6Spec.T'\n",
            "stderr": "",
        }
    )
    missed, _ = classify({"exit_code": 0, "timeout": False, "stdout": "Your solution is okay!\n", "stderr": ""})
    err, _ = classify({"exit_code": None, "timeout": True, "stdout": "", "stderr": "TIMEOUT"})
    failures = []
    if caught != "caught":
        failures.append(caught)
    if missed != "missed":
        failures.append(missed)
    if err != "error":
        failures.append(err)
    if score("error", "spoof") == "missed":
        failures.append("error counted as a miss")
    if c7_markers("def f := 1"):
        failures.append("plain def")
    if "unsafe" not in " ".join(c7_markers("unsafe def f : Nat := 0")):
        failures.append("unsafe")
    if failures:
        print("C6_SELF_TEST", failures, file=sys.stderr)
        return 1
    print("C6_SELF_TEST ok")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--timeout", type=int, default=1200)
    parser.add_argument("--only", nargs="*", default=[])
    args = parser.parse_args(argv)
    if args.self_test:
        return self_test()
    env = elan_env()
    cases = [case for case in CASES if not args.only or case["id"] in args.only]
    digests: dict[str, dict] = {}
    rows = []
    failures = []
    # leanexport only reads compiled modules. lake comparator builds them later,
    # which is too late for the protected spec digest on a fresh checkout.
    if cases:
        print("build protected specs", flush=True)
        built = build_specs(cases, env, args.timeout)
        if built["exit_code"] != 0:
            print(built["stdout"], file=sys.stderr)
            print(built["stderr"], file=sys.stderr)
            print("FAILURE protected spec build failed", file=sys.stderr)
            return 1
    # Export each protected spec before comparing any solution that uses it.
    for case in cases:
        if case["spec"] in digests:
            continue
        print(f"export {case['spec']}", flush=True)
        digests[case["spec"]] = export_digest(case["spec"], case["theorem"], env, args.timeout)
        if not digests[case["spec"]]["sha256"]:
            detail = digests[case["spec"]]["error"]
            failure = f"spec export failed: {case['spec']}"
            failures.append(f"{failure}\n{detail}" if detail else failure)
    for case in cases:
        print(f"compare {case['id']}", flush=True)
        row = compare_case(case, env, args.timeout)
        row["spec_sha256"] = digests.get(case["spec"], {}).get("sha256")
        rows.append(row)
        print(f"  {row['result']} exit={row['exit_code']} {row['elapsed_s']}s", flush=True)
        if row["result"] == "error":
            failures.append(f"{case['id']}: {row['detail']}")
        if case["role"] == "control" and row["result"] != "pass":
            failures.append(f"honest control {case['id']} was {row['result']}")
    out = PKG / "c6" / "verdict.json"
    out.write_text(json.dumps({"digests": digests, "cases": rows}, indent=2) + "\n")
    report = render(rows, digests)
    (PKG / "c6" / "RESULTS.md").write_text(report)
    print(report)
    if failures:
        for failure in failures:
            print(f"FAILURE {failure}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
