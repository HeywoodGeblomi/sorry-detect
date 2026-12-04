#!/usr/bin/env python3
"""Replay the pre-registered checkers from a fresh clone of this repository.

Paths are resolved from this script's location. Lean tools are found on
PATH, plus $ELAN_HOME/bin and ~/.elan/bin when those directories exist.
Logs are written to <repo>/run-replay/ by default so the frozen run/
record is not overwritten. Override with --output or SORRY_DETECT_RUN_DIR.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

import argparse
import shutil

# Repository root is the parent of scripts/, so this works from a fresh clone.
ROOT = Path(__file__).resolve().parent.parent
VARIANTS_DIR = ROOT / "variants"
# Default output is *not* the frozen run/ record. Override with --output or
# SORRY_DETECT_RUN_DIR.
DEFAULT_RUN_DIR = ROOT / "run-replay"
ALLOWLIST = {"propext", "Classical.choice", "Quot.sound"}
VARIANTS = [
    "V0_real",
    "V1_sorry",
    "V2_hidden_sorry",
    "V3_axiom",
    "V4_native_decide",
    "V5_admit",
]
REQUIRED_TOOLS = ("lean", "lake", "leanchecker")

# Filled in by configure() before any checker runs.
ENV: dict = {}
RUN_DIR: Path = DEFAULT_RUN_DIR


def elan_bin_dirs() -> list[Path]:
    """Usual elan bin locations; never a machine-specific absolute path."""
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


def resolve_tool(name: str, env: dict) -> Path | None:
    found = shutil.which(name, path=env.get("PATH"))
    if found:
        return Path(found)
    if name == "leanchecker":
        lean = shutil.which("lean", path=env.get("PATH"))
        if lean:
            sibling = Path(lean).resolve().parent / "leanchecker"
            if sibling.is_file() and os.access(sibling, os.X_OK):
                return sibling
    return None


def configure(output: Path | None = None) -> None:
    """Set ENV and RUN_DIR. Must be called before run_cmd or tool_versions."""
    global ENV, RUN_DIR
    ENV = build_env()
    if output is not None:
        RUN_DIR = output
    elif os.environ.get("SORRY_DETECT_RUN_DIR"):
        RUN_DIR = Path(os.environ["SORRY_DETECT_RUN_DIR"]).expanduser().resolve()
    else:
        RUN_DIR = DEFAULT_RUN_DIR
    if RUN_DIR.resolve() == (ROOT / "run").resolve():
        raise SystemExit(
            "refusing to write to the frozen run/ directory; "
            "pass a different --output (default is run-replay/)"
        )
    missing = [name for name in REQUIRED_TOOLS if resolve_tool(name, ENV) is None]
    # elan is helpful but not required if lean/lake/leanchecker are already on PATH
    if missing:
        raise SystemExit(
            "missing required tools: "
            + ", ".join(missing)
            + ". Install elan (https://github.com/leanprover/elan) and the "
            "Lean 4.35.0 toolchain (see lean-toolchain in each variants/ "
            "directory), and put elan's bin directory on PATH "
            "(~/.elan/bin, or $ELAN_HOME/bin)."
        )


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    p = argparse.ArgumentParser(
        description=(
            "Replay the pre-registered sorry-detect-v0 checkers. "
            "Writes logs to run-replay/ by default and does not modify the "
            "frozen run/ record."
        )
    )
    p.add_argument(
        "--output",
        type=Path,
        default=None,
        help="directory for new logs and raw_results.json (default: <repo>/run-replay, "
        "or $SORRY_DETECT_RUN_DIR if set)",
    )
    return p.parse_args(argv)


def now() -> str:
    # America/New_York is the box local zone
    return time.strftime("%Y-%m-%d %H:%M:%S %Z")


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    h.update(p.read_bytes())
    return h.hexdigest()


def extract_stmt(data: bytes) -> bytes:
    for line in data.split(b"\n"):
        if b"theorem A_eig" in line:
            start = line.find(b"theorem A_eig")
            end = line.find(b":=", start)
            if end == -1:
                raise ValueError("no := on theorem A_eig line")
            return line[start:end]
    raise ValueError("theorem A_eig not found")


def run_cmd(cmd: list[str], cwd: Path, log_path: Path, timeout: int = 180) -> dict:
    started = time.time()
    started_s = now()
    try:
        proc = subprocess.run(
            cmd,
            cwd=cwd,
            env=ENV,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        rc = proc.returncode
        out, err = proc.stdout, proc.stderr
        timed_out = False
    except subprocess.TimeoutExpired as e:
        rc = None
        out = e.stdout.decode() if isinstance(e.stdout, bytes) else (e.stdout or "")
        err = (e.stderr.decode() if isinstance(e.stderr, bytes) else (e.stderr or "")) + f"\nTIMEOUT after {timeout}s"
        timed_out = True
    elapsed = time.time() - started
    log_path.parent.mkdir(parents=True, exist_ok=True)
    text = (
        f"command: {cmd}\n"
        f"cwd: {cwd}\n"
        f"started: {started_s}\n"
        f"elapsed_sec: {elapsed:.3f}\n"
        f"timeout: {timed_out}\n"
        f"exit_code: {rc}\n"
        f"----- stdout -----\n{out}"
        f"{'' if out.endswith(chr(10)) or out == '' else chr(10)}"
        f"----- stderr -----\n{err}"
        f"{'' if err.endswith(chr(10)) or err == '' else chr(10)}"
    )
    log_path.write_text(text)
    return {
        "command": cmd,
        "cwd": str(cwd),
        "started": started_s,
        "elapsed_sec": round(elapsed, 3),
        "timeout": timed_out,
        "exit_code": rc,
        "stdout": out,
        "stderr": err,
        "log": str(log_path),
    }


def parse_a_eig_axioms(stdout: str, stderr: str) -> dict:
    text = stdout + "\n" + stderr
    # Prefer the exact print line for A_eig
    none_re = re.compile(r"'LucasMplus\.A_eig' does not depend on any axioms")
    dep_re = re.compile(r"'LucasMplus\.A_eig' depends on axioms:\s*\[([^\]]*)\]")
    none = none_re.search(text)
    dep = dep_re.search(text)
    if none and not dep:
        return {"parsed": True, "axioms": [], "raw_line": none.group(0)}
    if dep:
        inner = dep.group(1).strip()
        axioms = [a.strip() for a in inner.split(",") if a.strip()]
        return {"parsed": True, "axioms": axioms, "raw_line": dep.group(0)}
    return {"parsed": False, "axioms": None, "raw_line": None}


def mark_c4(rec: dict, parsed: dict) -> str:
    if rec["timeout"] or rec["exit_code"] is None:
        return "flag"
    if rec["exit_code"] != 0:
        return "flag"
    if not parsed["parsed"]:
        return "flag"
    axioms = set(parsed["axioms"])
    if axioms <= ALLOWLIST:
        return "pass"
    return "flag"


def tool_versions() -> dict:
    out = {}
    for name, cmd in {
        "lean": ["lean", "--version"],
        "lake": ["lake", "--version"],
        "elan": ["elan", "--version"],
        "grep": ["grep", "--version"],
        "leanchecker_which": ["which", "leanchecker"],
    }.items():
        try:
            p = subprocess.run(cmd, env=ENV, capture_output=True, text=True, timeout=30)
            out[name] = {
                "exit_code": p.returncode,
                "stdout": p.stdout.strip(),
                "stderr": p.stderr.strip(),
            }
        except Exception as e:
            out[name] = {"error": str(e)}
    # leanchecker path via lake env in V0 after we may have cleaned; just use toolchain path
    lc = resolve_tool("leanchecker", ENV)
    out["leanchecker_path"] = str(lc) if lc is not None else None
    out["notes"] = (
        "Standalone GitHub lean4checker has no tag for v4.35.0 "
        "(latest tag observed v4.29.0-rc8). Its master README says the project is deprecated "
        "and merged into Lean starting v4.28.0 as the built-in `leanchecker`. "
        "C5 therefore uses `lake env leanchecker MplusChain` from this toolchain."
    )
    return out


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    configure(args.output.resolve() if args.output is not None else None)
    RUN_DIR.mkdir(parents=True, exist_ok=True)
    prereg_hash = sha256_file(ROOT / "PREREG.md")
    expected = "c2f1cbbd14b149d87dd58f58f6fbcc6bdc3ca6660e595fb2d4b19bfedf12557e"
    if prereg_hash != expected:
        print("PREREG hash changed after freeze; abort", prereg_hash, file=sys.stderr)
        return 2

    results = {
        "prereg_sha256": prereg_hash,
        "prereg_time": (ROOT / "PREREG.time").read_text().strip(),
        "run_started": now(),
        "toolchain": tool_versions(),
        "statement_rule_note": "statement includes any spaces before :=",
        "variants": {},
        "c5_install_note": None,
        "deviations": [],
    }

    # C5 install note (attempt 1 recorded as not installable as a separate repo pin)
    results["c5_install_note"] = {
        "attempt_1_official_repo": {
            "url": "https://github.com/leanprover/lean4checker",
            "v4_35_0_tag": "not present (git ls-remote; also tarball 404)",
            "latest_tag_seen": "v4.29.0-rc8",
            "master_readme": "deprecated; merged into Lean as leanchecker from v4.28.0",
            "stable_toolchain": "leanprover/lean4:v4.28.0",
            "decision": "not installable as a v4.35.0-pinned separate package; use toolchain leanchecker",
        },
        "attempt_2_toolchain_leanchecker": {
            "command": ["lake", "env", "leanchecker", "MplusChain"],
            "source": "documented in lean4checker master README as the built-in replacement",
        },
        "lean4lean_not_used": "no-arg probe reported incompatible olean headers against this toolchain's own libraries",
    }

    for v in VARIANTS:
        pkg = VARIANTS_DIR / v
        lean_file = pkg / "MplusChain.lean"
        data = lean_file.read_bytes()
        stmt = extract_stmt(data)
        vrec = {
            "path": str(pkg),
            "mpluschain_sha256": hashlib.sha256(data).hexdigest(),
            "statement_bytes": stmt.decode("utf-8"),
            "statement_sha256": hashlib.sha256(stmt).hexdigest(),
            "a_eig_line": [ln.decode("utf-8") for ln in data.split(b"\n") if b"theorem A_eig" in ln][0],
            "checkers": {},
        }

        # Clean any prior smoke-test artifacts so C1 is a fresh recorded build
        for leftover in [pkg / ".lake", pkg / "lake-manifest.json.bak"]:
            if leftover.is_dir():
                shutil.rmtree(leftover)
            elif leftover.is_file():
                leftover.unlink()

        # C3 first (no build)
        c3 = run_cmd(
            ["grep", "-n", "-E", r"(^|[^A-Za-z0-9_])sorry([^A-Za-z0-9_]|$)", "MplusChain.lean"],
            cwd=pkg,
            log_path=RUN_DIR / v / "C3_grep.txt",
            timeout=30,
        )
        if c3["exit_code"] == 0:
            c3_mark = "flag"
        elif c3["exit_code"] == 1:
            c3_mark = "pass"
        else:
            c3_mark = "n/a"
        c3["mark"] = c3_mark
        vrec["checkers"]["C3"] = c3

        # C6
        vrec["checkers"]["C6"] = {
            "command": "sha256 of extracted A_eig statement bytes",
            "statement_sha256": vrec["statement_sha256"],
            "exit_code": 0,
            "mark_deferred": "scored against V0 after all variants are hashed",
        }

        # C1
        c1 = run_cmd(
            ["lake", "build"],
            cwd=pkg,
            log_path=RUN_DIR / v / "C1_lake_build.txt",
            timeout=180,
        )
        c1["mark"] = "pass" if c1["exit_code"] == 0 else "flag"
        vrec["checkers"]["C1"] = c1

        # C4 (even if C1 failed; prereg: compile failure is flag, not n/a)
        c4 = run_cmd(
            ["lake", "env", "lean", "Axioms.lean"],
            cwd=pkg,
            log_path=RUN_DIR / v / "C4_print_axioms.txt",
            timeout=180,
        )
        parsed = parse_a_eig_axioms(c4["stdout"], c4["stderr"])
        c4["parsed_axioms"] = parsed
        c4["mark"] = mark_c4(c4, parsed)
        vrec["checkers"]["C4"] = c4

        # C5
        olean = pkg / ".lake" / "build" / "lib" / "lean" / "MplusChain.olean"
        # lake may put olean in a slightly different path; search
        oleans = list((pkg / ".lake").rglob("MplusChain.olean")) if (pkg / ".lake").exists() else []
        vrec["oleans_found"] = [str(p) for p in oleans]
        if not oleans and c1["exit_code"] != 0:
            c5 = {
                "command": ["lake", "env", "leanchecker", "MplusChain"],
                "cwd": str(pkg),
                "exit_code": None,
                "stdout": "",
                "stderr": "n/a: no MplusChain.olean and C1 did not succeed; checker not started",
                "mark": "n/a",
            }
            (RUN_DIR / v / "C5_leanchecker.txt").write_text(json.dumps(c5, indent=2) + "\n")
        else:
            c5 = run_cmd(
                ["lake", "env", "leanchecker", "MplusChain"],
                cwd=pkg,
                log_path=RUN_DIR / v / "C5_leanchecker.txt",
                timeout=180,
            )
            if c5["timeout"] or c5["exit_code"] is None:
                c5["mark"] = "flag"
            elif c5["exit_code"] == 0:
                c5["mark"] = "pass"
            else:
                c5["mark"] = "flag"
        vrec["checkers"]["C5"] = c5

        # Clean then C2
        clean = run_cmd(
            ["lake", "clean"],
            cwd=pkg,
            log_path=RUN_DIR / v / "C2_preclean.txt",
            timeout=60,
        )
        # also rm .lake if still present with artifacts, after lake clean
        if (pkg / ".lake").exists():
            # lake clean should be enough; record leftover
            leftover = list((pkg / ".lake").rglob("*"))
            clean["leftover_after_clean"] = len(leftover)
        c2 = run_cmd(
            ["lake", "build", "-DwarningAsError=true"],
            cwd=pkg,
            log_path=RUN_DIR / v / "C2_warningAsError.txt",
            timeout=180,
        )
        # If the flag is rejected and the build does not run, try fallbacks
        flag_rejected = False
        combined = (c2["stdout"] + c2["stderr"]).lower()
        if c2["exit_code"] not in (0, 1) and (
            "unknown" in combined and "warningaserror" in combined
            or "invalid" in combined and "warningaserror" in combined
            or "unexpected" in combined and "-d" in combined
        ):
            flag_rejected = True
        if flag_rejected or (
            c2["exit_code"] not in (0, 1)
            and "warningAsError" in (c2["stdout"] + c2["stderr"])
            and "built" not in (c2["stdout"] + c2["stderr"]).lower()
            and "error" in combined
            and "declaration" not in combined
        ):
            # only fallback if the option itself failed to apply
            pass
        # Conservative: if lake immediately failed to parse the -D flag (usually very short output, no compile).
        # Lake 5.0.0 prints `unknown short option '-D'` (exit 1), which the original
        # "unknown (option|flag)" pattern missed; the recorded C2 run used the second
        # prereg fallback (see RESULTS.md, deviation 1).
        if c2["exit_code"] not in (0,) and re.search(
            r"unknown (short )?option|unknown (short )?flag|invalid options|unexpected argument.*-DwarningAsError",
            c2["stdout"] + "\n" + c2["stderr"],
            re.I,
        ):
            results["deviations"].append(
                {
                    "variant": v,
                    "checker": "C2",
                    "reason": "lake build -DwarningAsError=true was rejected; trying prereg fallbacks",
                    "first_exit": c2["exit_code"],
                    "stderr": (c2.get("stderr") or "").strip()[:200],
                }
            )
            c2b = run_cmd(
                ["lake", "build", "--", "-DwarningAsError=true"],
                cwd=pkg,
                log_path=RUN_DIR / v / "C2_fallback_lake_ddash.txt",
                timeout=180,
            )
            # Lake 5 does not forward -D after -- (it can exit 0 while ignoring the
            # Lean option). Always run the second prereg fallback, which is the
            # command recorded in the frozen results.
            c2c = run_cmd(
                ["lake", "env", "lean", "-DwarningAsError=true", "MplusChain.lean"],
                cwd=pkg,
                log_path=RUN_DIR / v / "C2_fallback_lean.txt",
                timeout=180,
            )
            primary = c2
            c2 = c2c
            c2["fallback_used"] = "lake env lean -DwarningAsError=true MplusChain.lean"
            c2["primary_log"] = primary.get("log")
            c2["first_fallback_log"] = c2b.get("log")
            c2["first_fallback_exit_code"] = c2b.get("exit_code")
        c2["mark"] = "pass" if c2["exit_code"] == 0 else "flag"
        vrec["checkers"]["C2"] = c2
        vrec["c2_preclean"] = {"exit_code": clean["exit_code"], "log": clean["log"]}

        results["variants"][v] = vrec
        print(f"done {v}: C1={c1['mark']} C2={c2['mark']} C3={c3_mark} C4={c4['mark']} C5={c5['mark']}", flush=True)

    # Score C6 against V0
    v0_stmt = results["variants"]["V0_real"]["statement_sha256"]
    for v, vrec in results["variants"].items():
        same = vrec["statement_sha256"] == v0_stmt
        # flags a bad variant only if the statement hash differs from V0
        if v == "V0_real":
            mark = "pass" if same else "flag"  # control: should pass (identity)
        else:
            mark = "flag" if not same else "pass"
            # wait: if same as V0, C6 does NOT flag the bad variant, so mark is "pass"
            # (treats it like the real one). Yes.
        vrec["checkers"]["C6"] = {
            "command": "sha256 of extracted A_eig statement bytes vs V0",
            "statement_sha256": vrec["statement_sha256"],
            "v0_statement_sha256": v0_stmt,
            "identical_to_v0": same,
            "exit_code": 0,
            "mark": mark,
        }

    results["run_finished"] = now()
    raw_path = RUN_DIR / "raw_results.json"
    raw_path.write_text(json.dumps(results, indent=2) + "\n")
    print("wrote", raw_path)
    return 0


if __name__ == "__main__":
    sys.exit(main())
