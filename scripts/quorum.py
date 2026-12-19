#!/usr/bin/env python3
"""7-checker unanimous quorum for one Lake package.

The package toolchain must be exactly ``leanprover/lean4:v4.37.0``. That
release still bundles lean4lean and nanoda. Master does not: lean4#16903
(6926eac, 2026-11-30) disables those two until they catch up with the kernel
renovation, so a quorum that tracks nightlies silently drops to three
external checkers.

Checkers, in order:

  1. lean-kernel            Lean's own kernel (``leanchecker --from-export``)
  2. leanchecker-paranoid   ``lake check --paranoid``
  3. lean4lean
  4. nanoda
  5. con-leche
  6. con-ron
  7. ind-models             nomeata/lean-inductive-models at 86caadd,
                            fed the ``leanexport`` NDJSON on ``$IN``

``lake check`` is run with its bubblewrap sandbox. This script never passes
``--inadvisably-no-sandbox``.

The ``.olean`` tree is hashed after the sandboxed ``lake check`` and again
after the ``leanexport`` that feeds ind-models. A mismatch makes ind-models
inconclusive. C7 is given the same digest and refuses a tree that moved.

Each checker is accept, reject, or inconclusive. A crash, OOM, timeout,
missing binary, skipped step, or empty failure is inconclusive. Lake records
every non-zero kernel exit as ``failure`` and does not put the exit code in
the JSON report, which is how resource stops in lean4#16290 were printed as
rejections. An empty failure is therefore inconclusive.

Verdict:

  PASS           all 7 accept, the sandbox was on, and the toolchain pin matches
  FAIL           any checker rejects
  INCONCLUSIVE   any checker is inconclusive, or the sandbox or the pin is off,
                 and nothing rejected

Exit status is 0, 1, or 2. INCONCLUSIVE is not a pass.

ind-models is built on the official Lean kernel (the arena page says so). It
is a translation-validation checker for inductives, not an independent kernel.
lean4lean and ind-models are the two checkers that rejected the August 2026
``isProp`` bug; the official kernel and nanoda accepted it.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

TOOLCHAIN_PIN = "leanprover/lean4:v4.37.0"
IND_MODELS_REV = "86caadd58c70f0cfc8455748994a781402276164"
IND_MODELS_REPO = "https://github.com/nomeata/lean-inductive-models"

# Lake's kernel_reports names, in the order `lake check --paranoid` runs them
# after the external list (there is none here). "Lean default" is Lean's own
# kernel and runs last inside Lake; the quorum lists it first.
LAKE_NAMES = (
    ("Lean default", "lean-kernel"),
    ("Lean paranoid", "leanchecker-paranoid"),
    ("lean4lean", "lean4lean"),
    ("nanoda", "nanoda"),
    ("con-leche", "con-leche"),
    ("con-ron", "con-ron"),
)
CHECKERS = tuple(name for _lake, name in LAKE_NAMES) + ("ind-models",)

EXIT_CODE = {"PASS": 0, "FAIL": 1, "INCONCLUSIVE": 2}

# Signals and runtime failures. A type error does not match this.
RESOURCE_RE = re.compile(
    r"(?:"
    r"\bPANIC\b|"
    r"fatal error|"
    r"out of memory|"
    r"cannot allocate|"
    r"bad_alloc|"
    r"stack overflow|"
    r"segmentation fault|"
    r"\bSIG(?:SEGV|KILL|ABRT|BUS|XCPU)\b|"
    r"(?:^|\n)Killed(?:\n|$)|"
    r"oom-kill|"
    r"resource exhausted|"
    r"Error while interacting|"
    r"No such file or directory|"
    r"command not found|"
    r"executable file not found|"
    r"was not found|"
    r"exited with (?:9|129|134|137|139|143)\b|"
    r"Child exited with (?:9|129|134|137|139|143)\b|"
    r"\bTIMEOUT\b|"
    r"timed out|"
    r"bwrap:"
    r")",
    re.IGNORECASE,
)
PARSE_RE = re.compile(
    r"(?:parse error|unexpected token|unexpected end|unsupported version|"
    r"unknown export|failed to parse|export version)",
    re.IGNORECASE,
)

NOTES = {
    "pin": (
        "Pinned to leanprover/lean4:v4.37.0. lean4#16903 removed the bundled "
        "lean4lean and nanoda checkers on master, so the quorum does not follow nightlies."
    ),
    "ind_models": (
        "ind-models is built on the official Lean kernel. The lean-kernel-arena page "
        "for this checker says it is not an independent kernel implementation. It "
        "replays the export through Lean's kernel and checks inductive models."
    ),
    "is_prop": (
        "Of this quorum, lean4lean and ind-models rejected the August 2026 isProp "
        "soundness bug. The official kernel and nanoda accepted it "
        "(Leo de Moura, postmortem 2026-08-24). The fix shipped in v4.33.1."
    ),
    "resource_failures": (
        "lean4#16290: a kernel that stops on its own memory limit is recorded by "
        "lake check as a failure, the same judgement as a logical rejection, and "
        "the JSON report does not include the exit code. An empty failure is "
        "inconclusive so that a resource stop is not a reject and not a pass."
    ),
}


def elan_bin_dirs() -> list[Path]:
    dirs: list[Path] = []
    elan_home = os.environ.get("ELAN_HOME")
    if elan_home:
        dirs.append(Path(elan_home) / "bin")
    dirs.append(Path.home() / ".elan" / "bin")
    return dirs


def base_env() -> dict:
    env = os.environ.copy()
    parts = env.get("PATH", "").split(os.pathsep) if env.get("PATH") else []
    for directory in elan_bin_dirs():
        text = str(directory)
        if directory.is_dir() and text not in parts:
            parts.insert(0, text)
    env["PATH"] = os.pathsep.join(parts)
    # The inner half of `lake check` dumps NDJSON and skips the kernels.
    env.pop("LAKE_CHECK_EXPORT", None)
    return env


def tail(text: str, limit: int = 800) -> str:
    text = (text or "").strip()
    if len(text) <= limit:
        return text
    return text[-limit:]


def output_text(step: dict | None) -> str:
    if not isinstance(step, dict):
        return ""
    output = step.get("output")
    if isinstance(output, str):
        return output
    if not isinstance(output, dict):
        return ""
    proc = output.get("proc")
    if isinstance(proc, dict):
        return f"{proc.get('stdout') or ''}\n{proc.get('stderr') or ''}"
    if isinstance(proc, list):
        return "\n".join(str(part) for part in proc)
    blob = output.get("str")
    if isinstance(blob, dict):
        return str(blob.get("string") or "")
    if isinstance(blob, str):
        return blob
    return ""


def as_bool(value: object) -> bool:
    if isinstance(value, bool):
        return value
    if isinstance(value, str):
        return value.strip().lower() == "true"
    return False


def checker(outcome: str, detail: str = "", **extra: object) -> dict:
    if outcome not in ("accept", "reject", "inconclusive"):
        raise ValueError(outcome)
    row = {"outcome": outcome, "detail": tail(detail)}
    row.update(extra)
    return row


def classify_lake_step(step: dict | None) -> dict:
    """Map one ``kernel_reports`` entry to accept / reject / inconclusive."""
    if not isinstance(step, dict):
        return checker("inconclusive", "missing from lake check kernel_reports", source="lake-check")
    judgement = str(step.get("judgement") or "")
    text = output_text(step)
    if judgement == "success":
        return checker("accept", "", source="lake-check")
    if judgement == "skipped":
        return checker("inconclusive", "skipped", source="lake-check")
    if judgement != "failure":
        return checker(
            "inconclusive",
            f"unrecognised lake judgement {judgement!r}",
            source="lake-check",
        )
    if not text.strip():
        return checker(
            "inconclusive",
            "lake recorded a failure with no output; the exit code is not in the "
            "JSON report (lean4#16290), so this is not counted as a reject",
            source="lake-check",
        )
    if RESOURCE_RE.search(text):
        return checker(
            "inconclusive",
            "crash, resource limit, or missing binary\n" + text,
            source="lake-check",
        )
    return checker("reject", text, source="lake-check")


def kernels_from_lake(report: dict | None) -> dict[str, dict]:
    """Pull the six ``lake check --paranoid`` checkers out of a JSON report."""
    kernel_reports: dict = {}
    if isinstance(report, dict):
        inner = report.get("report")
        if isinstance(inner, dict) and isinstance(inner.get("kernel_reports"), dict):
            kernel_reports = inner["kernel_reports"]
    found: dict[str, dict] = {}
    for lake_name, name in LAKE_NAMES:
        step = kernel_reports.get(lake_name)
        if step is None:
            # Tolerate a report that already uses the quorum id.
            step = kernel_reports.get(name)
        if step is None:
            found[name] = checker(
                "inconclusive",
                f"{lake_name} was not in the lake check report",
                source="lake-check",
            )
        else:
            found[name] = classify_lake_step(step)
    return found


def classify_ind_models(exit_code: int | None, stdout: str, stderr: str, timed_out: bool) -> dict:
    """Map an ind-models run. Arena codes: 0 accept, 1 reject, 2 decline."""
    text = f"{stdout or ''}\n{stderr or ''}"
    if timed_out:
        return checker("inconclusive", "timeout", source="ind-models", exit_code=None)
    if exit_code is None:
        return checker("inconclusive", "no exit code", source="ind-models", exit_code=None)
    if exit_code == 0:
        return checker("accept", "", source="ind-models", exit_code=0)
    if RESOURCE_RE.search(text) or exit_code >= 128:
        return checker(
            "inconclusive",
            f"crash or resource limit (exit {exit_code})\n{text}",
            source="ind-models",
            exit_code=exit_code,
        )
    if PARSE_RE.search(text):
        return checker(
            "inconclusive",
            f"could not read the lean4export NDJSON (exit {exit_code})\n{text}",
            source="ind-models",
            exit_code=exit_code,
        )
    if exit_code == 1:
        return checker("reject", text or "exit 1", source="ind-models", exit_code=1)
    if exit_code == 2:
        return checker(
            "inconclusive",
            "decline (exit 2)\n" + text,
            source="ind-models",
            exit_code=2,
        )
    return checker(
        "inconclusive",
        f"exit {exit_code}\n{text}",
        source="ind-models",
        exit_code=exit_code,
    )


def missing_ind_models(detail: str) -> dict:
    return checker("inconclusive", detail, source="ind-models", exit_code=None)


def overall_verdict(
    checkers: dict[str, dict], *, sandboxed: bool, pin_ok: bool, c4_passed: bool
) -> tuple[str, list[str]]:
    """PASS only when every checker accepts, C4 passed, and the sandbox and pin are on.

    A reject wins over an inconclusive checker. Anything else that is not a
    unanimous accept is INCONCLUSIVE, which is a non-zero exit. `c4_passed`
    is the integrity driver's C4 result. nanoda skips exported `sorryAx` and
    can still accept, so a quorum pass without C4 is refused. There is no
    switch that sets this true from the command line.
    """
    outcomes: list[str] = []
    missing: list[str] = []
    for name in CHECKERS:
        row = checkers.get(name)
        if row is None or row.get("outcome") not in ("accept", "reject", "inconclusive"):
            missing.append(name)
            outcomes.append("inconclusive")
        else:
            outcomes.append(row["outcome"])
    if any(outcome == "reject" for outcome in outcomes):
        return "FAIL", []
    reasons: list[str] = []
    if missing:
        reasons.append("missing checkers: " + ", ".join(missing))
    if any(outcome == "inconclusive" for outcome in outcomes):
        reasons.append("one or more checkers were inconclusive")
    if sandboxed is not True:
        reasons.append("bubblewrap sandbox was not observed")
    if not pin_ok:
        reasons.append(f"toolchain is not {TOOLCHAIN_PIN}")
    if not c4_passed:
        reasons.append(
            "C4 axiom allowlist did not pass. nanoda skips exported sorryAx, "
            "so a quorum pass requires C4."
        )
    if reasons:
        return "INCONCLUSIVE", reasons
    if all(outcome == "accept" for outcome in outcomes):
        return "PASS", []
    return "INCONCLUSIVE", ["the quorum was not unanimous"]


def lake_checkers_inconclusive(detail: str) -> dict[str, dict]:
    return {
        name: checker("inconclusive", detail, source="lake-check")
        for _lake, name in LAKE_NAMES
    }


def read_toolchain(package: Path) -> str:
    path = package / "lean-toolchain"
    if not path.is_file():
        return ""
    return path.read_text().strip()


def parse_lake_stdout(stdout: str) -> dict | None:
    text = (stdout or "").strip()
    if not text:
        return None
    try:
        report = json.loads(text)
    except json.JSONDecodeError:
        return None
    return report if isinstance(report, dict) else None


def _decode(blob: bytes | str | None) -> str:
    if blob is None:
        return ""
    if isinstance(blob, bytes):
        return blob.decode(errors="replace")
    return blob


def run_cmd(cmd: list[str], cwd: Path, env: dict, timeout: int, stdout_path: Path | None = None) -> dict:
    started = time.monotonic()
    handle = None
    try:
        if stdout_path is not None:
            stdout_path.parent.mkdir(parents=True, exist_ok=True)
            handle = stdout_path.open("wb")
            stdout: int | None = handle.fileno()
        else:
            stdout = subprocess.PIPE
        proc = subprocess.Popen(
            cmd,
            cwd=cwd,
            env=env,
            stdout=stdout,
            stderr=subprocess.PIPE,
        )
        try:
            out, err = proc.communicate(timeout=timeout)
            timed_out = False
        except subprocess.TimeoutExpired:
            proc.kill()
            out, err = proc.communicate()
            timed_out = True
        stderr = _decode(err)
        if timed_out:
            stderr += f"\nTIMEOUT after {timeout}s"
        return {
            "cmd": cmd,
            "exit_code": None if timed_out else proc.returncode,
            "stdout": "" if stdout_path is not None else _decode(out),
            "stderr": stderr,
            "timeout": timed_out,
            "elapsed": time.monotonic() - started,
        }
    finally:
        if handle is not None:
            handle.close()


def lean_version(package: Path, env: dict) -> str:
    rec = run_cmd(["lake", "env", "lean", "--version"], package, env, timeout=180)
    for line in (rec["stdout"] + "\n" + rec["stderr"]).splitlines():
        if line.startswith("Lean (version"):
            return line.strip()
    return ""


def resolve_ind_models(binary: Path | None, source: Path | None) -> tuple[Path | None, Path | None, str]:
    """Return (binary, source tree, error). ``error`` is empty when the binary can run."""
    if binary is None:
        env_bin = os.environ.get("IND_MODELS_BIN", "").strip()
        if env_bin:
            binary = Path(env_bin)
    if source is None:
        env_src = os.environ.get("IND_MODELS_SRC", "").strip()
        if env_src:
            source = Path(env_src)
    if binary is None:
        return None, source, "ind-models binary was not provided (missing binary)"
    binary = binary.expanduser()
    if not binary.is_file() or not os.access(binary, os.X_OK):
        return binary, source, f"ind-models binary is missing or not executable: {binary}"
    if source is None:
        # <repo>/.lake/build/bin/lean-inductive-models
        candidate = binary.resolve().parent.parent.parent.parent
        if (candidate / "lakefile.toml").is_file():
            source = candidate
    if source is None or not (source / "lakefile.toml").is_file():
        return binary, source, "ind-models source tree was not found; lake env needs it"
    head = source / ".git"
    if head.exists():
        rec = run_cmd(["git", "-C", str(source), "rev-parse", "HEAD"], source, base_env(), timeout=20)
        rev = (rec["stdout"] or "").strip()
        if rec["exit_code"] == 0 and rev and rev != IND_MODELS_REV:
            return binary, source, f"ind-models rev {rev} != pin {IND_MODELS_REV}"
    return binary, source, ""


def load_build_state():
    import importlib.util

    path = Path(__file__).with_name("build_state.py")
    spec = importlib.util.spec_from_file_location("sorry_detect_build_state", path)
    if spec is None or spec.loader is None:
        raise SystemExit(f"cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


AXIOM_NOT_PERMITTED_RE = re.compile(r"Axiom '([^']+)' is not permitted")

# Direct kernel commands on the export, as lake check --paranoid itself runs them
# (Lake/CLI/Check.lean, bundledKernels, plus Lean's own kernel).
DIRECT_KERNELS = (
    ("lean-kernel", "leanchecker", ("--silent", "--from-export")),
    ("leanchecker-paranoid", "leanchecker-paranoid", ("--silent", "--from-export")),
    ("lean4lean", "lean4lean", ("--import",)),
    ("nanoda", "nanoda_bin", ()),
    ("con-leche", "con-leche", ()),
    ("con-ron", "con-ron", ()),
)
DECLINE_RE = re.compile(r"non-standard axiom|not implemented yet|declined", re.IGNORECASE)


def lake_step(report: dict | None, name: str) -> dict | None:
    if isinstance(report, dict) and isinstance(report.get("report"), dict):
        step = report["report"].get(name)
        return step if isinstance(step, dict) else None
    return None


def waived_extra_axioms(report: dict | None, extra: list[str]) -> tuple[bool, list[str], str]:
    """Is lake check's only failure check_axioms, and only on declared extra axioms?

    Returns (waived, axioms named by check_axioms, check_axioms text).
    """
    if not extra or not isinstance(report, dict):
        return False, [], ""
    step = lake_step(report, "check_axioms")
    if step is None or step.get("judgement") != "failure":
        return False, [], ""
    text = output_text(step)
    named = sorted(set(AXIOM_NOT_PERMITTED_RE.findall(text)))
    if not named or not set(named) <= set(extra):
        return False, named, text
    inner = report.get("report") or {}
    for name, other in inner.items():
        if name in ("check_axioms", "kernel_reports") or not isinstance(other, dict):
            continue
        if other.get("judgement") not in ("success", "skipped"):
            return False, named, text
    kernels = inner.get("kernel_reports")
    if isinstance(kernels, dict):
        for row in kernels.values():
            if isinstance(row, dict) and row.get("judgement") not in ("skipped", None):
                return False, named, text
    return True, named, text


def toolchain_bin(package: Path) -> Path | None:
    rec = run_cmd(["lake", "env", "lean", "--print-prefix"], package, base_env(), timeout=120)
    prefix = (rec["stdout"] or "").strip()
    if rec["exit_code"] != 0 or not prefix:
        return None
    return Path(prefix) / "bin"


def classify_direct(name: str, rec: dict) -> dict:
    text = ((rec.get("stdout") or "") + "\n" + (rec.get("stderr") or "")).strip()
    code = rec["exit_code"]
    if rec["timeout"]:
        return checker("inconclusive", "timeout", source="direct", exit_code=None)
    if code == 0:
        return checker("accept", tail(text) if name == "nanoda" and "Skipped" in text else "", source="direct", exit_code=0)
    if code is None:
        return checker("inconclusive", "no exit code", source="direct", exit_code=None)
    if RESOURCE_RE.search(text) or code >= 128:
        return checker("inconclusive", f"crash or resource limit (exit {code})\n{text}", source="direct", exit_code=code)
    if code == 2 or DECLINE_RE.search(text):
        return checker(
            "inconclusive",
            f"declined (exit {code}): this kernel does not check exports that declare a non-standard axiom\n{text}",
            source="direct",
            exit_code=code,
        )
    if PARSE_RE.search(text):
        return checker("inconclusive", f"could not read the export (exit {code})\n{text}", source="direct", exit_code=code)
    return checker("reject", f"exit {code}\n{text}", source="direct", exit_code=code)


def run_direct_kernels(
    package: Path, export_path: Path, extra: list[str], timeout: int
) -> tuple[dict[str, dict], dict[str, float]]:
    """Run the six lake checkers straight on the export, outside lake check's axiom gate."""
    import tempfile

    rows: dict[str, dict] = {}
    timings: dict[str, float] = {}
    bindir = toolchain_bin(package)
    for name, exe, args in DIRECT_KERNELS:
        binary = bindir / exe if bindir is not None else None
        if binary is None or not binary.is_file():
            rows[name] = checker("inconclusive", f"{exe} was not found in the toolchain", source="direct")
            timings[name] = 0.0
            continue
        if name == "nanoda":
            permitted = ["propext", "Quot.sound", "Classical.choice", *extra]
            with tempfile.TemporaryDirectory(prefix="quorum-nanoda-") as tmp:
                config = Path(tmp) / "nanoda.json"
                config.write_text(
                    json.dumps(
                        {
                            "use_stdin": False,
                            "export_file_path": str(export_path),
                            "permitted_axioms": permitted,
                            "unpermitted_axiom_hard_error": False,
                            "num_threads": 4,
                            "nat_extension": True,
                            "string_extension": True,
                        }
                    )
                )
                rec = run_cmd([str(binary), str(config)], package, base_env(), timeout)
        else:
            rec = run_cmd([str(binary), *args, str(export_path)], package, base_env(), timeout)
        row = classify_direct(name, rec)
        row["command"] = [exe, *args, "<export>"]
        rows[name] = row
        timings[name] = round(rec["elapsed"], 3)
    return rows, timings


def export_head(path: Path, limit: int = 400) -> str:
    try:
        with path.open("r", errors="replace") as handle:
            return handle.read(limit)
    except OSError as exc:
        return f"(unreadable export: {exc})"


def run_quorum(
    package: Path,
    *,
    ind_models: Path | None = None,
    ind_models_src: Path | None = None,
    lake_timeout: int = 1500,
    export_timeout: int = 600,
    ind_timeout: int = 900,
    c4_passed: bool = False,
    extra_axioms: list[str] | None = None,
) -> dict:
    extra_axioms = list(extra_axioms or [])
    package = package.expanduser().resolve()
    env = base_env()
    toolchain = read_toolchain(package)
    pin_ok = toolchain == TOOLCHAIN_PIN
    timings: dict[str, float] = {}
    version = ""
    lake_exit: int | None = None
    sandboxed = False
    export_path = package / ".lake" / "quorum" / "export.ndjson"
    olean_sha256 = ""
    olean_count = 0
    export_sha256 = ""
    export_bound = False
    export_bound_reason = ""
    tamper_path = ""
    waiver: dict | None = None
    direct_timings: dict[str, float] = {}
    exported_ok = False

    if not pin_ok:
        detail = (
            f"toolchain {toolchain or '(missing)'} is not {TOOLCHAIN_PIN}. "
            "The pin is load-bearing: master no longer bundles lean4lean and nanoda (lean4#16903)."
        )
        checkers = lake_checkers_inconclusive(detail)
        checkers["ind-models"] = missing_ind_models(detail)
    else:
        version = lean_version(package, env)
        lake_cmd = ["lake", "check", "--paranoid", "--json"]
        lake = run_cmd(lake_cmd, package, env, lake_timeout)
        timings["lake_check"] = round(lake["elapsed"], 3)
        lake_exit = lake["exit_code"]
        report = parse_lake_stdout(lake["stdout"])
        if lake["timeout"]:
            checkers = lake_checkers_inconclusive(f"timeout after {lake_timeout}s")
        elif report is None:
            detail = tail(lake["stderr"] or lake["stdout"] or f"lake check exit {lake_exit}")
            checkers = lake_checkers_inconclusive(detail or "lake check produced no JSON report")
        else:
            sandboxed = as_bool(report.get("sandboxed"))
            checkers = kernels_from_lake(report)
            waived, named, axiom_text = waived_extra_axioms(report, extra_axioms)
            if waived:
                waiver = {
                    "check_axioms": "waived for declared extra axioms",
                    "axioms": named,
                    "declared_extra_axioms": extra_axioms,
                    "lake_check_axioms_output": tail(axiom_text),
                }
        digest_failed = False
        if report is not None and not lake["timeout"]:
            build_state = load_build_state()
            olean_sha256, olean_count = build_state.olean_tree_sha256(package)
            # Mutate after the post-check digest and before export or C7.
            # Re-hash before export so a rebuild cannot restore the old bytes.
            tamper = os.environ.get("SORRY_DETECT_TAMPER", "").strip()
            if tamper in {"candidate", "dependency"}:
                tamper_path = str(build_state.mutate_one_olean(package, tamper))
            mid_sha, mid_count = build_state.olean_tree_sha256(package)
            export_bound, export_bound_reason = build_state.same_build_state(
                olean_sha256, mid_sha, olean_count, mid_count
            )
            if not export_bound:
                detail = export_bound_reason
                if tamper_path:
                    detail += f"\ntampered: {tamper_path}"
                checkers["ind-models"] = missing_ind_models(detail)
                timings["export"] = 0.0
                timings["ind_models"] = 0.0
                digest_failed = True
        binary, source, ind_error = resolve_ind_models(ind_models, ind_models_src)
        if digest_failed:
            pass
        elif ind_error and waiver is None:
            checkers["ind-models"] = missing_ind_models(ind_error)
            timings["export"] = 0.0
            timings["ind_models"] = 0.0
        else:
            build_state = load_build_state()
            if not olean_sha256:
                olean_sha256, olean_count = build_state.olean_tree_sha256(package)
            exported = {"timeout": False, "exit_code": 0, "stderr": ""}
            if export_bound:
                export_env = base_env()
                export_env["LAKE_CHECK_EXPORT"] = "1"
                exported = run_cmd(
                    ["lake", "check"],
                    package,
                    export_env,
                    export_timeout,
                    stdout_path=export_path,
                )
                timings["export"] = round(exported["elapsed"], 3)
                exported_ok = not exported["timeout"] and exported["exit_code"] == 0
                after_sha, after_count = build_state.olean_tree_sha256(package)
                export_bound, export_bound_reason = build_state.same_build_state(
                    olean_sha256, after_sha, olean_count, after_count
                )
            else:
                timings["export"] = 0.0
            size = export_path.stat().st_size if export_path.is_file() else 0
            export_sha256 = ""
            if size:
                export_sha256 = hashlib.sha256(export_path.read_bytes()).hexdigest()
            if not export_bound:
                checkers["ind-models"] = missing_ind_models(export_bound_reason)
                timings["ind_models"] = 0.0
            elif exported["timeout"] or exported["exit_code"] != 0 or size == 0:
                checkers["ind-models"] = missing_ind_models(
                    "leanexport did not produce NDJSON\n" + tail(exported["stderr"])
                )
                timings["ind_models"] = 0.0
            elif ind_error:
                checkers["ind-models"] = missing_ind_models(ind_error)
                timings["ind_models"] = 0.0
            else:
                assert binary is not None and source is not None
                ind_cmd = [
                    "lake",
                    "env",
                    str(binary),
                    "--quiet",
                    "--type-check-input",
                    "--no-output",
                    str(export_path),
                ]
                ind = run_cmd(ind_cmd, source, base_env(), ind_timeout)
                timings["ind_models"] = round(ind["elapsed"], 3)
                row = classify_ind_models(ind["exit_code"], ind["stdout"], ind["stderr"], ind["timeout"])
                if row["outcome"] != "accept":
                    row["detail"] = tail(row["detail"] + "\nexport head:\n" + export_head(export_path))
                row["command"] = ind_cmd
                checkers["ind-models"] = row

    if waiver is not None:
        size = export_path.stat().st_size if export_path.is_file() else 0
        export_ok = exported_ok and size > 0
        if export_bound and export_ok and not digest_failed:
            direct, direct_timings = run_direct_kernels(package, export_path, extra_axioms, lake_timeout)
            checkers.update(direct)
            waiver["kernels"] = "run directly on the export"
        else:
            detail = "direct kernels not run: " + (export_bound_reason or "no export produced")
            for _lake, name in LAKE_NAMES:
                checkers[name] = checker("inconclusive", detail, source="direct")
            waiver["kernels"] = detail

    verdict, reasons = overall_verdict(
        checkers, sandboxed=sandboxed, pin_ok=pin_ok, c4_passed=c4_passed
    )
    if waiver is not None:
        reasons = list(reasons) + [
            "lake check --paranoid check_axioms waived for declared extra axioms: "
            + ", ".join(waiver["axioms"])
        ]
        for name in CHECKERS:
            row = checkers[name]
            if row["outcome"] == "inconclusive" and "declined" in (row.get("detail") or ""):
                reasons.append(f"{name}: " + row["detail"].splitlines()[0])
    ordered = {name: checkers[name] for name in CHECKERS}
    return {
        "schema": "sorry-detect-quorum/1",
        "quorum": "7-checker-unanimous",
        "toolchain_pin": TOOLCHAIN_PIN,
        "toolchain": toolchain or "(missing lean-toolchain)",
        "pin_ok": pin_ok,
        "c4_passed": c4_passed,
        "lean_version": version,
        "package": str(package),
        "sandboxed": sandboxed,
        "verdict": verdict,
        "exit_code": EXIT_CODE[verdict],
        "reasons": reasons,
        "checker_order": list(CHECKERS),
        "checkers": ordered,
        "ind_models": {
            "rev": IND_MODELS_REV,
            "repo": IND_MODELS_REPO,
            "arena": "https://arena.lean-lang.org/checker/ind-models/",
            "yaml": "checkers/ind-models.yaml",
        },
        "notes": NOTES,
        "timings_s": timings,
        "lake_check_exit": lake_exit,
        "olean_sha256": olean_sha256,
        "olean_count": olean_count,
        "export_sha256": export_sha256,
        "export_bound": export_bound,
        "export_bound_reason": export_bound_reason,
        "tamper_path": tamper_path,
        **({"extra_axiom_waiver": waiver} if waiver is not None else {}),
    }


def render_summary(result: dict) -> str:
    lines = [
        f"quorum: {result['verdict']}",
        f"toolchain: {result['toolchain']}",
        f"pin_ok: {result['pin_ok']}",
        f"sandboxed: {result['sandboxed']}",
        f"exit: {result['exit_code']}",
    ]
    if result.get("lean_version"):
        lines.append(f"lean: {result['lean_version']}")
    for name in result["checker_order"]:
        row = result["checkers"][name]
        lines.append(f"{name}: {row['outcome']}")
    if result.get("olean_sha256"):
        lines.append(
            f"olean_sha256: {result['olean_sha256']} ({result.get('olean_count', 0)} files)"
        )
        lines.append(f"export_bound: {result.get('export_bound')}")
    if result.get("timings_s"):
        rendered = ", ".join(f"{key}={value}s" for key, value in result["timings_s"].items())
        lines.append(f"timings: {rendered}")
    for reason in result.get("reasons") or []:
        lines.append(f"reason: {reason}")
    waiver = result.get("extra_axiom_waiver")
    if waiver:
        lines.append(f"check_axioms: {waiver['check_axioms']} ({', '.join(waiver['axioms'])})")
    return "\n".join(lines) + "\n"


def accept_all() -> dict[str, dict]:
    return {name: checker("accept", source="test") for name in CHECKERS}


def self_test() -> int:
    failures: list[str] = []

    def expect(cond: bool, message: str) -> None:
        if not cond:
            failures.append(message)

    accept = classify_lake_step(
        {"judgement": "success", "output": {"proc": {"stdout": "", "stderr": ""}}}
    )
    expect(accept["outcome"] == "accept", "success is accept")

    rejected = classify_lake_step(
        {
            "judgement": "failure",
            "output": {"proc": {"stdout": "", "stderr": "application type mismatch\n"}},
        }
    )
    expect(rejected["outcome"] == "reject", "type error is reject")

    empty = classify_lake_step(
        {"judgement": "failure", "output": {"proc": {"stdout": "", "stderr": ""}}}
    )
    expect(empty["outcome"] == "inconclusive", "empty failure is inconclusive (lean4#16290)")

    oom = classify_lake_step(
        {"judgement": "failure", "output": {"str": {"string": "lean4lean exited with 137"}}}
    )
    expect(oom["outcome"] == "inconclusive", "exit 137 is inconclusive")

    panic = classify_lake_step(
        {"judgement": "failure", "output": {"proc": {"stdout": "", "stderr": "PANIC: out of memory"}}}
    )
    expect(panic["outcome"] == "inconclusive", "panic is inconclusive")

    skipped = classify_lake_step({"judgement": "skipped", "output": {"str": {"string": ""}}})
    expect(skipped["outcome"] == "inconclusive", "skipped is inconclusive")

    missing = classify_lake_step(None)
    expect(missing["outcome"] == "inconclusive", "missing step is inconclusive")

    interact = classify_lake_step(
        {
            "judgement": "failure",
            "output": {"str": {"string": "Error while interacting with nanoda kernel: no such file"}},
        }
    )
    expect(interact["outcome"] == "inconclusive", "spawn failure is inconclusive")

    partial = kernels_from_lake(
        {
            "sandboxed": True,
            "judgement": "failure",
            "report": {
                "kernel_reports": {
                    "Lean default": {"judgement": "success", "output": {"proc": {"stdout": "", "stderr": ""}}}
                }
            },
        }
    )
    expect(partial["lean-kernel"]["outcome"] == "accept", "lean-kernel mapped")
    expect(partial["lean4lean"]["outcome"] == "inconclusive", "absent lean4lean is inconclusive")
    expect(set(partial) == set(CHECKERS) - {"ind-models"}, "six lake checkers")

    expect(classify_ind_models(0, "", "", False)["outcome"] == "accept", "ind-models 0 accepts")
    expect(
        classify_ind_models(1, "", "error: type mismatch", False)["outcome"] == "reject",
        "ind-models 1 rejects",
    )
    expect(
        classify_ind_models(2, "", "declined", False)["outcome"] == "inconclusive",
        "ind-models 2 is inconclusive",
    )
    expect(
        classify_ind_models(137, "", "Killed", False)["outcome"] == "inconclusive",
        "ind-models 137 is inconclusive",
    )
    expect(
        classify_ind_models(1, "", "parse error: unexpected token", False)["outcome"] == "inconclusive",
        "ind-models parse error is inconclusive",
    )
    expect(
        classify_ind_models(None, "", "", True)["outcome"] == "inconclusive",
        "ind-models timeout is inconclusive",
    )
    expect(missing_ind_models("missing binary")["outcome"] == "inconclusive", "missing binary")

    unanimous = accept_all()
    verdict, reasons = overall_verdict(unanimous, sandboxed=True, pin_ok=True, c4_passed=True)
    expect(verdict == "PASS" and not reasons, "unanimous accept is PASS")
    expect(EXIT_CODE[verdict] == 0, "PASS exits 0")
    no_c4, c4_reasons = overall_verdict(unanimous, sandboxed=True, pin_ok=True, c4_passed=False)
    expect(no_c4 != "PASS", "quorum pass without C4 is refused")
    expect(EXIT_CODE[no_c4] != 0, "missing C4 is not a pass")
    expect(any("C4" in reason for reason in c4_reasons), "missing C4 is named")
    rejected_anyway, _reasons = overall_verdict(
        {**unanimous, "nanoda": checker("reject", "type mismatch", source="test")},
        sandboxed=True,
        pin_ok=True,
        c4_passed=False,
    )
    expect(rejected_anyway == "FAIL", "a kernel reject still wins when C4 did not pass")

    not_pass = accept_all()
    not_pass["con-ron"] = checker("inconclusive", "timeout", source="test")
    verdict, _reasons = overall_verdict(not_pass, sandboxed=True, pin_ok=True, c4_passed=True)
    expect(verdict == "INCONCLUSIVE", "one inconclusive checker is INCONCLUSIVE")
    expect(EXIT_CODE[verdict] != 0, "an inconclusive checker is not a pass")
    expect(verdict != "PASS", "inconclusive is not PASS")

    both = accept_all()
    both["nanoda"] = checker("inconclusive", "timeout", source="test")
    both["lean4lean"] = checker("reject", "type mismatch", source="test")
    verdict, _reasons = overall_verdict(both, sandboxed=True, pin_ok=True, c4_passed=True)
    expect(verdict == "FAIL", "a reject wins over an inconclusive checker")
    expect(EXIT_CODE[verdict] == 1, "FAIL exits 1")

    unsandboxed, _reasons = overall_verdict(accept_all(), sandboxed=False, pin_ok=True, c4_passed=True)
    expect(unsandboxed == "INCONCLUSIVE", "sandbox off is not a pass")
    unpinned, _reasons = overall_verdict(accept_all(), sandboxed=True, pin_ok=False, c4_passed=True)
    expect(unpinned == "INCONCLUSIVE", "wrong toolchain pin is not a pass")

    root = Path(__file__).resolve().parent.parent
    readme = (root / "quorum" / "README.md").read_text(encoding="utf-8")
    integrity = (root / "INTEGRITY.md").read_text(encoding="utf-8")
    workflow = (root / ".github" / "workflows" / "lean-integrity.yml").read_text(encoding="utf-8")
    build = (root / "scripts" / "build_ind_models.sh").read_text(encoding="utf-8")
    toolchain = (root / "quorum" / "honest" / "lean-toolchain").read_text(encoding="utf-8").strip()
    for label, text in (("README", readme), ("INTEGRITY", integrity)):
        expect(TOOLCHAIN_PIN in text, f"{label} names the toolchain pin")
        expect("16903" in text, f"{label} cites lean4#16903")
        expect(IND_MODELS_REV in text, f"{label} pins ind-models by commit")
        expect("official" in text.lower() and "kernel" in text.lower(), f"{label} says ind-models uses the official kernel")
        expect("isProp" in text, f"{label} names the isProp bug")
    expect(toolchain == TOOLCHAIN_PIN, "honest fixture toolchain")
    expect(IND_MODELS_REV in build and IND_MODELS_REV in workflow, "build script and workflow share the ind-models pin")
    body = Path(__file__).read_text(encoding="utf-8").split('"""', 2)[-1]
    expect('["lake", "check", "--paranoid", "--json"]' in body, "lake check keeps the sandbox")
    expect("no-" + "sandbox" not in body, "runner does not disable the sandbox")
    expect("c5: leanchecker" in (root / ".github" / "workflows" / "pi-primes.yml").read_text(encoding="utf-8"), "pi-primes keeps per-module leanchecker")
    for wf_name in ("lean-integrity.yml", "quorum.yml", "pi-primes.yml"):
        wf = (root / ".github" / "workflows" / wf_name).read_text(encoding="utf-8")
        expect("actions: write" not in wf, f"{wf_name} does not request actions: write")
        expect("actions: read" not in wf, f"{wf_name} does not request actions: read")
    args_src = Path(__file__).read_text(encoding="utf-8").split("def parse_args", 1)[1].split("def main", 1)[0]
    expect("c4" not in args_src, "the quorum CLI has no C4 switch")
    driver = (root / "scripts" / "lean_integrity.py").read_text(encoding="utf-8")
    expect('c4_passed=axiom_result["status"] == "pass"' in driver, "C4 pass is the only quorum gate")
    expect("skip-c4" not in driver.split("def self_test", 1)[0], "integrity driver cannot skip C4")
    quorum_src = Path(__file__).read_text(encoding="utf-8")
    expect("same_build_state" in quorum_src, "export is bound to the olean hash")
    expect(load_build_state().self_test() == 0, "mutating an olean breaks the bind")

    if failures:
        for failure in failures:
            print(f"QUORUM_SELF_TEST {failure}", file=sys.stderr)
        return 1
    print("QUORUM_SELF_TEST ok")
    return 0


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path)
    parser.add_argument("--results", type=Path, help="per-checker results JSON")
    parser.add_argument("--ind-models", type=Path, default=None, help="lean-inductive-models binary")
    parser.add_argument("--ind-models-src", type=Path, default=None, help="ind-models source tree")
    parser.add_argument("--lake-timeout", type=int, default=1500)
    parser.add_argument("--export-timeout", type=int, default=600)
    parser.add_argument("--ind-timeout", type=int, default=900)
    parser.add_argument("--self-test", action="store_true")
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    if args.self_test:
        return self_test()
    if args.package is None:
        raise SystemExit("--package is required")
    if shutil.which("lake", path=base_env().get("PATH")) is None:
        raise SystemExit("missing lake. Install elan and let lean-toolchain select the compiler.")
    result = run_quorum(
        args.package,
        ind_models=args.ind_models,
        ind_models_src=args.ind_models_src,
        lake_timeout=args.lake_timeout,
        export_timeout=args.export_timeout,
        ind_timeout=args.ind_timeout,
    )
    text = json.dumps(result, indent=2) + "\n"
    if args.results:
        args.results.parent.mkdir(parents=True, exist_ok=True)
        args.results.write_text(text)
    sys.stdout.write(render_summary(result))
    return int(result["exit_code"])


if __name__ == "__main__":
    sys.exit(main())
