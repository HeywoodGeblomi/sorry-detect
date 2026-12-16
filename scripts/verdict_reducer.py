#!/usr/bin/env python3
"""Python twin of ``verdict/Verdict.lean``.

The decision is the same function: any gate ``reject`` is REJECT, every gate
``accept`` is PASS, and every other combination is INCONCLUSIVE. The grid
check compares that function to the bytes the compiled Lean executable writes
for all ``4^12`` gate combinations.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
GATES = (
    "lean-kernel",
    "leanchecker-paranoid",
    "lean4lean",
    "nanoda",
    "con-leche",
    "con-ron",
    "ind-models",
    "c4",
    "c6",
    "c7",
    "build-state",
    "sandbox",
)
OUTCOMES = ("accept", "reject", "inconclusive", "missing")
GRID_SIZE = 4 ** len(GATES)
ALLOW = ("propext", "Classical.choice", "Quot.sound")


def decide(gates: list[str]) -> str:
    if any(gate == "reject" for gate in gates):
        return "reject"
    if all(gate == "accept" for gate in gates):
        return "pass"
    return "inconclusive"


def gates_at(index: int) -> list[str]:
    gates = []
    for _ in GATES:
        gates.append(OUTCOMES[index % 4])
        index //= 4
    return gates


def verdict_byte(index: int) -> int:
    return {"pass": 0, "reject": 1, "inconclusive": 2}[decide(gates_at(index))]


def canonical_receipt(fields: dict) -> bytes:
    """Sorted keys, no spaces, one trailing newline. No timestamps or paths."""
    return (json.dumps(fields, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n").encode()


def receipt_sha256(payload: bytes) -> str:
    return hashlib.sha256(payload).hexdigest()


def example_receipt() -> dict:
    return {
        "schema": "sorry-detect-verdict/1",
        "commit_sha": "2629e5e4444fcf379e165455f32251521c4d1af0",
        "toolchain": "leanprover/lean4:v4.37.0",
        "export_sha256": "55b1400577a96db303ed82063a99ad04b5dc338616c102637500e435e8f3f8f5",
        "kernels": [
            {"name": name, "outcome": "accept"}
            for name in GATES[:7]
        ],
        "axioms": sorted(ALLOW),
        "spec_digest": "abc",
        "spec_digest_expected": "abc",
        "c7_findings": 0,
        "olean_digest": "5294bb05bbe9a34f016b3a941c579925fb0828643fe188003577a41b9fc24737",
        "olean_digest_after": "5294bb05bbe9a34f016b3a941c579925fb0828643fe188003577a41b9fc24737",
        "sandbox": True,
        "checker_action_sha": "0000000000000000000000000000000000000000",
        "script_hashes": [
            {"path": "scripts/verdict_reducer.py", "sha256": "ab"},
            {"path": "verdict/Verdict.lean", "sha256": "cd"},
        ],
    }


def check_grid(path: Path) -> int:
    data = path.read_bytes()
    if len(data) != GRID_SIZE:
        print(f"grid length {len(data)} != {GRID_SIZE}", file=sys.stderr)
        return 1
    for index, actual in enumerate(data):
        expected = verdict_byte(index)
        if actual != expected:
            print(
                f"mismatch at {index}: lean {actual} python {expected} gates {gates_at(index)}",
                file=sys.stderr,
            )
            return 1
    print(f"GRID_AGREE {GRID_SIZE}")
    return 0


def self_test() -> int:
    failures: list[str] = []

    def expect(cond: bool, message: str) -> None:
        if not cond:
            failures.append(message)

    mixed = ["accept"] * len(GATES)
    mixed[0] = "reject"
    mixed[3] = "inconclusive"
    expect(decide(mixed) == "reject", "reject dominates inconclusive")
    expect(decide(["accept"] * len(GATES)) == "pass", "all accept is pass")
    missing = ["accept"] * len(GATES)
    missing[-1] = "missing"
    expect(decide(missing) == "inconclusive", "missing is not pass")
    expect(decide(missing) != "pass", "missing never passes")
    mismatch = ["accept"] * len(GATES)
    mismatch[GATES.index("build-state")] = "inconclusive"
    expect(decide(mismatch) != "pass", "build mismatch is not pass")
    first = canonical_receipt(example_receipt())
    second = canonical_receipt(example_receipt())
    expect(first == second, "two runs are byte-identical")
    expect(receipt_sha256(first) == receipt_sha256(second), "two runs share a sha256")
    expect(b"timestamp" not in first and b"duration" not in first, "no volatile fields")
    text = first.decode()
    expect(text.endswith("\n") and ": " not in text, "fixed separators")
    # sorted keys at the top level
    loaded = json.loads(text)
    expect(list(loaded) == sorted(loaded), "top-level keys are sorted")
    if failures:
        for failure in failures:
            print(f"VERDICT_SELF_TEST {failure}", file=sys.stderr)
        return 1
    print("VERDICT_SELF_TEST ok")
    print(receipt_sha256(first))
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--check-grid", type=Path)
    parser.add_argument("--write-receipt", type=Path)
    args = parser.parse_args(argv)
    if args.self_test:
        return self_test()
    if args.check_grid:
        return check_grid(args.check_grid)
    if args.write_receipt:
        payload = canonical_receipt(example_receipt())
        args.write_receipt.write_bytes(payload)
        print(receipt_sha256(payload))
        return 0
    return self_test()


if __name__ == "__main__":
    raise SystemExit(main())
