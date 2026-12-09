#!/usr/bin/env python3
"""Time kernel reduction of the Machin splitter and of one Pocklington step.

Writes throwaway Lean files under a gitignored directory and records
`/usr/bin/time -v` wall clock and maximum resident set size.
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TIME = "/usr/bin/time"


def run_lean(path: Path, timeout: int) -> dict:
    cmd = [TIME, "-v", "lake", "env", "lean", "-DwarningAsError=true", str(path)]
    try:
        proc = subprocess.run(
            cmd,
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired as exc:
        err = exc.stderr.decode() if isinstance(exc.stderr, bytes) else (exc.stderr or "")
        return {"status": "timeout", "seconds": timeout, "rss_kb": None, "detail": err[-500:]}
    text = (proc.stderr or "") + "\n" + (proc.stdout or "")
    elapsed = re.search(r"Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): ([0-9:.]+)", text)
    rss = re.search(r"Maximum resident set size \(kbytes\): (\d+)", text)
    seconds = None
    if elapsed:
        parts = [float(x) for x in elapsed.group(1).split(":")]
        seconds = 0.0
        for part in parts:
            seconds = seconds * 60 + part
    status = "ok" if proc.returncode == 0 else "fail"
    detail = ""
    if proc.returncode != 0:
        detail = "\n".join(text.splitlines()[-8:])
    return {
        "status": status,
        "seconds": seconds,
        "rss_kb": int(rss.group(1)) if rss else None,
        "detail": detail,
    }


def machin_file(terms: int) -> str:
    odd = terms + (1 if terms % 2 == 0 else 0)
    even = terms + (0 if terms % 2 == 0 else 1)
    return f"""
module
public import PiPrimes.Witnesses.BinarySplit
set_option maxHeartbeats 0
open PiPrimes.Witnesses
def benchMachin : Bool :=
  machinCmp {even} {max(2, odd // 5)} 24 (10 ^ 20) (10 ^ 20) true
theorem bench_machin : benchMachin = true ∨ benchMachin = false := by
  decide +kernel
"""


def modexp_file(digits: int) -> str:
    sys.set_int_max_str_digits(0)
    modulus = 10**digits + 7
    exponent = modulus - 2
    return f"""
module
public import PiPrimes.Witnesses.ModExp
set_option maxHeartbeats 0
open PiPrimes.Witnesses
def M : Nat := {modulus}
def E : Nat := {exponent}
def benchMod : Nat := modexpB 2 M E modexpFuel
theorem bench_modexp : benchMod % M = benchMod := by
  decide +kernel
"""


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--kind", choices=["machin", "modexp"], required=True)
    parser.add_argument("--size", type=int, required=True)
    parser.add_argument("--timeout", type=int, default=1200)
    args = parser.parse_args()
    out_dir = ROOT / ".bench"
    out_dir.mkdir(exist_ok=True)
    if args.kind == "machin":
        path = out_dir / f"machin_{args.size}.lean"
        path.write_text(machin_file(args.size))
    else:
        path = out_dir / f"modexp_{args.size}.lean"
        path.write_text(modexp_file(args.size))
    result = run_lean(path, args.timeout)
    print(
        f"{args.kind}\t{args.size}\t{result['status']}\t{result['seconds']}\t{result['rss_kb']}"
    )
    if result["detail"]:
        print(result["detail"])


if __name__ == "__main__":
    main()
