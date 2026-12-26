#!/usr/bin/env python3
"""Repo-agnostic Lean integrity checks for one Lake package.

The package's own `lean-toolchain` and `lakefile` select the compiler and the
Mathlib pin. Nothing here overrides them.

  C1  `lake build` of the selected modules
  C2  `lake env lean -DwarningAsError=true` on each selected source file
  C3  `sorry` / `admit` tokens in source, after comments and strings are removed
  C4  axiom allowlist via `collectAxioms` on every constant in the selected modules
  C5  `lake env leanchecker` on each selected module and on the local-package
      modules it imports, transitively (never `--fresh`, so Mathlib, Std, Init,
      and other dependencies are not replayed), each under an optional
      `--replay-mem-mb` physical-RAM cap (a /proc process-group VmRSS watchdog)
      and a `--replay-timeout` limit. When `--replay-mem-mb` is not given, the
      cap defaults to the memory this process may use (the smallest cgroup
      limit, or MemAvailable) minus headroom, so a replay that would exhaust
      the machine is stopped and reported as not_reached instead of letting the
      kernel OOM killer take down the run; `--replay-mem-mb 0` restores no cap.
      or, with `--c5 quorum`,
      the 7-checker unanimous quorum (see scripts/quorum.py)

A declaration passes C4 when its axioms are a subset of

  propext, Classical.choice, Quot.sound

plus `--extra-axioms` (default empty). Any other axiom, including
`*._native.native_decide.ax_*`, is a flag. The process exits 1 when any
checker flags.

`sorry` inside a syntax quotation is still a token, so a macro that hides
`sorry` is flagged. A comment that merely mentions the word is not.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import signal
import shutil
import subprocess
import sys
import tempfile
import time
import tomllib
from pathlib import Path

# Per-module limit for the C2 warnings-as-errors build. Heavy native_decide certs
# (A32Certs.best646) take about an hour on hosted runners, so the default is 90 min;
# LEAN_INTEGRITY_C2_TIMEOUT overrides it.
C2_TIMEOUT = int(os.environ.get("LEAN_INTEGRITY_C2_TIMEOUT", "5400"))

# Per-module limit for each C5 leanchecker replay. 0 means no memory limit.
C5_REPLAY_TIMEOUT = 3600

# Threshold above which default C5 replays dependency modules (path dependencies,
# .lake/packages/) in sequential bounded chunks. A Mathlib import closure has
# hundreds to thousands of dependency modules (about 2 s each). Every module is
# still replayed; any module that does not reach a verdict is reported as
# not_reached / gap-import-unchecked (exit 2).
C5_DEPENDENCY_REPLAY_LIMIT = 4096
C5_DEPENDENCY_CHUNK_SIZE = 256
C5_CHUNK_ARG_BYTES = 64 * 1024

BASE_ALLOWLIST = ("propext", "Classical.choice", "Quot.sound")
TOKEN_RE = re.compile(r"(^|[^A-Za-z0-9_'])(sorry|admit)([^A-Za-z0-9_']|$)")
MODULE_NAME_RE = re.compile(
    r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
)
DECL_START_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|unsafe|partial|nonrec|scoped|local|public)\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|example|opaque|axiom|constant|inductive|structure|class)\b"
)
IMPORT_RE = re.compile(
    r"(?m)^[ \t]*(?:public[ \t]+|private[ \t]+|meta[ \t]+)?import[ \t]+(?:all[ \t]+)?("
    + MODULE_NAME_RE.pattern
    + r")"
)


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
    for directory in elan_bin_dirs():
        text = str(directory)
        if directory.is_dir() and text not in parts:
            parts.insert(0, text)
    env["PATH"] = os.pathsep.join(parts)
    return env


ENV = build_env()

# C5 exact replay: leanchecker treats its argument as a module prefix and
# replays every module under that prefix as parallel tasks, so an umbrella
# module (PiPrimes, which has PiPrimes.Witnesses.*) replays its whole subtree
# at once and can exhaust the memory cap. This helper replays exactly one
# module: its imports are loaded (trusted, as without --fresh) and only the
# constants the module itself adds are replayed through Lean's kernel. The
# prefix descendants are replayed one at a time instead (see
# c5_prefix_closure), so the set of replayed modules is unchanged.
#
# Lean 4.34.0 moved the replay entry point (lean4#14391):
#   v4.33.x  Lean.Environment.replay        : HashMap → Environment → IO Environment
#   v4.34+   Lean.Kernel.Environment.replay : HashMap → Kernel.Environment → IO Kernel.Environment
# The helper is compiled with the package toolchain, so the call is chosen by
# probing that compiler. Replay is never skipped: if neither declaration
# exists, the helper throws and C5 fails.
C5_REPLAY_CALL_PLACEHOLDER = "__C5_REPLAY_CALL__"
C5_REPLAY_KERNEL = """  discard <| env.toKernelEnv.replay newConstants
  env.freeRegions"""
C5_REPLAY_ENVIRONMENT = """  let env' ← env.replay newConstants
  env'.freeRegions"""
C5_REPLAY_UNAVAILABLE = """  throw <| IO.userError
    "C5 exact replay: this Lean toolchain has neither Lean.Kernel.Environment.replay nor Lean.Environment.replay"
"""
C5_EXACT_REPLAY_LEAN_TEMPLATE = r"""import Lean.CoreM
import Lean.Replay

/-!
C5 exact replay helper for sorry-detect.

`leanchecker M` (without `--fresh`) replays M and every module whose name has
M as a prefix, as parallel tasks. For an umbrella module such as `PiPrimes`
that means replaying the whole `PiPrimes.*` tree at once, in parallel, which
exhausted the C5 memory cap on GitHub runners.

This helper does what `leanchecker` does for one module only: it loads the
module's imports (trusted, as without `--fresh`) and replays the constants the
module itself adds through Lean's kernel. `scripts/lean_integrity.py` writes
this file to a temporary directory and runs it with the package's own
toolchain as `lake env lean --run <file> <module>`. It never passes `--fresh`.

The replay call is filled in for the package toolchain: Lean 4.33 uses
`Environment.replay`, and Lean 4.34 and later use `Kernel.Environment.replay`.
-/

open Lean

unsafe def replayExactly (module : Name) : IO Unit := do
  let mFile ← findOLean module
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"object file '{mFile}' of module {module} does not exist"
  -- Load all module data parts (exported, server, private), as leanchecker does.
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  if h : parts.size = 0 then throw <| IO.userError "failed to read module data" else
  let (mod, _) := parts[0]
  let (_, s) ← importModulesCore mod.imports |>.run
  let env ← finalizeImport s mod.imports {} 0 false false (isModule := true)
  let mut newConstants : Std.HashMap Name ConstantInfo := {}
  -- Constants from the last ("most private") part, which subsumes all prior ones.
  for name in parts[parts.size-1].1.constNames, ci in parts[parts.size-1].1.constants do
    newConstants := newConstants.insert name ci
__C5_REPLAY_CALL__

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let [arg] := args | throw <| IO.userError "exactly one module name expected"
  let module := arg.toName
  if module.isAnonymous then
    throw <| IO.userError s!"Could not resolve module: {arg}"
  replayExactly module
  return 0
"""
C5_KERNEL_REPLAY_PROBE = r"""import Lean.Replay
open Lean
unsafe def probe (env : Kernel.Environment) (cs : Std.HashMap Name ConstantInfo) :=
  env.replay cs
"""
C5_ENVIRONMENT_REPLAY_PROBE = r"""import Lean.Replay
open Lean
unsafe def probe (env : Environment) (cs : Std.HashMap Name ConstantInfo) :=
  env.replay cs
"""


def c5_exact_replay_source(api: str) -> str:
    """Fill the C5 helper with the replay call for `api`.

    api is `kernel` (Lean.Kernel.Environment.replay), `environment`
    (Lean.Environment.replay), or `missing` (neither declaration exists).
    """
    replay = {
        "kernel": C5_REPLAY_KERNEL,
        "environment": C5_REPLAY_ENVIRONMENT,
        "missing": C5_REPLAY_UNAVAILABLE,
    }.get(api)
    if replay is None:
        raise ValueError(f"unknown C5 replay API {api!r}")
    source = C5_EXACT_REPLAY_LEAN_TEMPLATE.replace(C5_REPLAY_CALL_PLACEHOLDER, replay)
    if C5_REPLAY_CALL_PLACEHOLDER in source:
        raise RuntimeError("C5 exact replay helper still contains the replay placeholder")
    return source


# Kept for callers that still read the Lean 4.34+ helper text. C5 itself
# writes c5_exact_replay_lean(package), which probes the package toolchain.
C5_EXACT_REPLAY_LEAN = c5_exact_replay_source("kernel")

# Independent kernels tried, in order, when the exact Lean replay of a module
# stops at the memory cap. Each checks the module's leanexport NDJSON (the
# module with its import closure). Both must be present in the toolchain.
C5_FALLBACK_KERNELS = ("con-leche", "con-ron")
C5_EXPORT_TIMEOUT = 1800


def run_at(cwd: Path, cmd: list[str], timeout: int) -> dict:
    rec = _run_at(cwd, cmd, timeout)
    if cmd and Path(cmd[0]).name == "bwrap":
        note_sandbox_failure(rec)
    return rec


def _run_at(cwd: Path, cmd: list[str], timeout: int) -> dict:
    try:
        proc = subprocess.run(
            cmd,
            cwd=cwd,
            env=ENV,
            capture_output=True,
            text=True,
            timeout=timeout,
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


PROC = Path("/proc")
PROC_RSS_POLL_S = 0.05


def proc_rss_available() -> bool:
    """Whether Linux /proc exposes VmRSS, which the physical-RAM watchdog reads."""
    try:
        return "VmRSS:" in (PROC / "self" / "status").read_text()
    except OSError:
        return False


def memory_limit_kind() -> str:
    return "proc_rss" if proc_rss_available() else "unavailable"


def _proc_pgrp(pid: str) -> int | None:
    try:
        stat = (PROC / pid / "stat").read_text()
    except OSError:
        return None
    # Fields after the parenthesized command name: state, ppid, pgrp, ...
    try:
        return int(stat[stat.rfind(")") + 2 :].split()[2])
    except (IndexError, ValueError):
        return None


def _proc_vmrss_kb(pid: str) -> int:
    try:
        for line in (PROC / pid / "status").read_text().splitlines():
            if line.startswith("VmRSS:"):
                return int(line.split()[1])
    except (OSError, ValueError, IndexError):
        return 0
    return 0


# Default C5 replay cap: headroom kept free below the memory this process may
# use, so the watchdog stops a growing replay before the kernel OOM killer does.
AUTO_REPLAY_HEADROOM_FRACTION = 0.20
AUTO_REPLAY_MIN_HEADROOM_MB = 1024
AUTO_REPLAY_FLOOR_MB = 256


def _read_text(path: Path) -> str | None:
    try:
        return path.read_text()
    except OSError:
        return None


def _cgroup_memory_limits_kb(proc: Path = PROC, sys_fs: Path = Path("/sys/fs/cgroup")) -> list[int]:
    """Finite cgroup memory limits (KiB) that apply to this process, v2 and v1."""
    limits: list[int] = []
    text = _read_text(proc / "self" / "cgroup") or ""
    for line in text.splitlines():
        parts = line.split(":", 2)
        if len(parts) != 3:
            continue
        _hid, controllers, rel = parts
        if controllers == "":
            base = sys_fs
            names = ("memory.max",)
        elif "memory" in controllers.split(","):
            base = sys_fs / "memory"
            names = ("memory.limit_in_bytes",)
        else:
            continue
        node = base / rel.lstrip("/")
        # The limit applies at every level from this cgroup up to the mount root.
        while True:
            for name in names:
                raw = (_read_text(node / name) or "").strip()
                if raw.isdigit():
                    value = int(raw)
                    # v1 reports "unlimited" as a huge page-rounded number.
                    if value < (1 << 60):
                        limits.append(value // 1024)
            if node == base or base not in node.parents:
                break
            node = node.parent
    return limits


def _meminfo_kb(key: str) -> int | None:
    for line in (_read_text(PROC / "meminfo") or "").splitlines():
        if line.startswith(key + ":"):
            try:
                return int(line.split()[1])
            except (IndexError, ValueError):
                return None
    return None


def auto_replay_mem_mb() -> tuple[int, dict]:
    """Default C5 replay cap in MiB, and how it was derived.

    usable = min(smallest finite cgroup memory limit, MemAvailable + this
    process's own VmRSS). The cap is usable minus max(20% of usable, 1 GiB),
    never below 256 MiB. Returns 0 (no cap) only when no memory figure can be
    read, which on Linux does not happen.
    """
    total_kb = _meminfo_kb("MemTotal")
    avail_kb = _meminfo_kb("MemAvailable")
    cgroups = _cgroup_memory_limits_kb()
    candidates: list[tuple[int, str]] = []
    if cgroups:
        candidates.append((min(cgroups), "cgroup"))
    if avail_kb is not None:
        candidates.append((avail_kb + _proc_vmrss_kb("self"), "MemAvailable"))
    elif total_kb is not None:
        candidates.append((total_kb, "MemTotal"))
    info: dict = {
        "mem_total_mb": round(total_kb / 1024) if total_kb is not None else None,
        "mem_available_mb": round(avail_kb / 1024) if avail_kb is not None else None,
        "cgroup_limit_mb": round(min(cgroups) / 1024) if cgroups else None,
    }
    if not candidates:
        info["basis"] = "unknown"
        return 0, info
    usable_kb, basis = min(candidates)
    usable_mb = usable_kb / 1024
    headroom_mb = max(AUTO_REPLAY_HEADROOM_FRACTION * usable_mb, AUTO_REPLAY_MIN_HEADROOM_MB)
    cap = max(AUTO_REPLAY_FLOOR_MB, int(usable_mb - headroom_mb))
    info.update({"basis": basis, "usable_mb": round(usable_mb), "headroom_mb": round(headroom_mb)})
    return cap, info


def resolve_replay_mem_mb(requested: int | None) -> tuple[int, str, dict | None]:
    """(cap MiB, source, auto detail). None = auto default, 0 = explicitly no cap."""
    if requested is None:
        cap, info = auto_replay_mem_mb()
        return cap, ("auto" if cap > 0 else "auto-unavailable"), info
    if requested == 0:
        return 0, "uncapped", None
    return requested, "explicit", None


def process_group_rss_kb(pgid: int) -> int:
    """Sum of VmRSS over the processes in process group pgid.

    Shared pages are counted once per process that maps them, so the sum can
    exceed the group's unique physical memory; that errs toward stopping early.
    """
    total = 0
    try:
        entries = os.listdir(PROC)
    except OSError:
        return 0
    for entry in entries:
        if entry.isdigit() and _proc_pgrp(entry) == pgid:
            total += _proc_vmrss_kb(entry)
    return total


def run_replay(cwd: Path, cmd: list[str], timeout: int, mem_mb: int = 0) -> dict:
    """Run one C5 leanchecker replay, optionally under a physical-RAM cap.

    The replay runs in its own session, so its process group id is its pid.
    With a cap, a watchdog polls /proc every 50 ms and sums VmRSS over the
    process group. If the sum exceeds mem_mb MiB, the whole group is killed
    with SIGKILL and the record has memory_limit_exceeded set. A timeout also
    kills the whole group. The cap counts resident memory, not Lean's virtual
    address-space reservations.
    """
    limit_kb = mem_mb * 1024 if mem_mb > 0 else None
    watch = limit_kb is not None and proc_rss_available()
    try:
        proc = subprocess.Popen(
            cmd,
            cwd=cwd,
            env=ENV,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            errors="replace",
            start_new_session=True,
        )
    except (OSError, subprocess.SubprocessError) as exc:
        return {
            "cmd": cmd,
            "exit_code": None,
            "stdout": "",
            "stderr": f"could not start replay: {exc}",
            "timeout": False,
            "start_error": True,
        }
    pgid = proc.pid

    def kill_group() -> None:
        try:
            os.killpg(pgid, signal.SIGKILL)
        except OSError:
            proc.kill()

    deadline = time.monotonic() + timeout
    timed_out = False
    exceeded = False
    peak_kb = 0
    rss = 0
    out = err = ""
    while True:
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            timed_out = True
            kill_group()
            out, err = proc.communicate()
            break
        wait = min(PROC_RSS_POLL_S, remaining) if watch else remaining
        try:
            out, err = proc.communicate(timeout=wait)
            if watch:
                peak_kb = max(peak_kb, process_group_rss_kb(pgid))
            break
        except subprocess.TimeoutExpired:
            if not watch:
                continue
            rss = process_group_rss_kb(pgid)
            peak_kb = max(peak_kb, rss)
            if rss > limit_kb:
                exceeded = True
                kill_group()
                out, err = proc.communicate()
                break
    peak_mb = round(peak_kb / 1024, 1) if watch else None
    if timed_out:
        rec = {
            "cmd": cmd,
            "exit_code": None,
            "stdout": out or "",
            "stderr": (err or "") + f"\nTIMEOUT after {timeout}s",
            "timeout": True,
        }
    else:
        rec = {
            "cmd": cmd,
            "exit_code": proc.returncode,
            "stdout": out or "",
            "stderr": err or "",
            "timeout": False,
        }
    rec["memory_limit_exceeded"] = exceeded
    rec["peak_rss_mb"] = peak_mb
    if exceeded:
        rec["stderr"] += (
            f"\nMEMORY LIMIT: process-group VmRSS {round(rss / 1024, 1)} MiB exceeded "
            f"--replay-mem-mb {mem_mb} MiB (peak {peak_mb} MiB); killed process group {pgid}"
        )
    if limit_kb is not None and not watch:
        rec["memory_limit_unavailable"] = True
        rec["stderr"] += "\nMEMORY LIMIT not enforced: /proc VmRSS is unavailable on this system"
    return rec


# Output of a leanchecker replay that could not load or allocate, as opposed to
# a replay that ran and rejected a declaration. Matched case-insensitively.
REPLAY_LOAD_FAILURES = (
    "failed to read file",
    "could not find any oleans",
    "does not exist",
    "failed to create thread",
    "out of memory",
    "cannot allocate memory",
    "std::bad_alloc",
    "memory exhausted",
)
# A kernel rejection names the declaration it replayed or gives a kernel error.
KERNEL_REJECTION_MARKERS = (
    "while replaying declaration",
    "(kernel)",
)


def replay_not_reached_reason(rec: dict, mem_mb: int = 0) -> str | None:
    """Why a replay did not reach a verdict, or None if it passed or rejected.

    A replay that timed out, was killed by a signal (SIGKILL/137 from the OOM
    killer, SIGABRT/134 from a Lean abort), could not start, or failed while
    loading oleans or allocating did not check the module. Under a memory cap,
    Lean reports a failed anonymous mapping as "failed to read file", and a cap
    that is too small for Lean's thread stacks aborts with "failed to create
    thread"; both are memory-limit failures, not kernel rejections.
    """
    if rec.get("timeout"):
        return "timeout"
    if rec.get("start_error"):
        return "start_error"
    if rec.get("memory_limit_exceeded"):
        return "memory_limit"
    if rec.get("memory_limit_unavailable"):
        return "memory_limit_unavailable"
    code = rec.get("exit_code")
    if code == 0:
        return None
    text = combined(rec).lower()
    if code is None or code < 0:
        sig = -code if code is not None else None
        if sig == signal.SIGKILL:
            return "killed_sigkill"
        if sig == signal.SIGABRT:
            return "memory_limit" if mem_mb > 0 else "aborted"
        return f"killed_signal_{sig}" if sig is not None else "no_exit_code"
    kernel = any(marker in text for marker in KERNEL_REJECTION_MARKERS)
    if not kernel:
        if "could not find any oleans" in text or ("object file" in text and "does not exist" in text):
            return "missing_olean"
        if any(marker in text for marker in REPLAY_LOAD_FAILURES):
            return "memory_limit" if mem_mb > 0 else "load_failure"
    return None


def combined(rec: dict) -> str:
    return (rec.get("stdout") or "") + "\n" + (rec.get("stderr") or "")


def tail(text: str, lines: int = 40) -> str:
    kept = [line for line in text.strip().splitlines() if line.strip()]
    if len(kept) <= lines:
        return "\n".join(kept)
    return "\n".join(kept[-lines:])


def split_items(text: str) -> list[str]:
    if not text or not text.strip():
        return []
    return [part for part in re.split(r"[\s,]+", text.strip()) if part]


def module_matches(module: str, prefix: str) -> bool:
    """True when `module` is `prefix` or a submodule of it.

    The match is by name component, so `A32Cert` does not match `A32Certs`.
    """
    return module == prefix or module.startswith(prefix + ".")


def selected_module(module: str, roots: list[str], includes: list[str], excludes: list[str]) -> bool:
    if roots and not any(module_matches(module, root) for root in roots):
        return False
    if includes and not any(module_matches(module, prefix) for prefix in includes):
        return False
    if any(module_matches(module, prefix) for prefix in excludes):
        return False
    return True


def strip_comments_and_strings(src: str) -> str:
    """Replace comments and string literals with spaces, keeping newlines."""
    out: list[str] = []
    i = 0
    n = len(src)
    while i < n:
        if src.startswith("--", i):
            newline = src.find("\n", i)
            if newline < 0:
                break
            out.append("\n")
            i = newline + 1
            continue
        if src.startswith("/-", i):
            depth = 1
            i += 2
            while i < n and depth:
                if src.startswith("/-", i):
                    depth += 1
                    i += 2
                elif src.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
            continue
        if src[i] == '"':
            i += 1
            while i < n:
                if src[i] == "\\":
                    i += 2
                    continue
                if src[i] == '"':
                    i += 1
                    break
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            out.append(" ")
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


def is_module_source(src: str) -> bool:
    stripped = strip_comments_and_strings(src).lstrip()
    if not stripped.startswith("module"):
        return False
    if len(stripped) == len("module"):
        return True
    return not (stripped[len("module")].isalnum() or stripped[len("module")] in "_'")


def declaration_line(lines: list[str], index: int) -> str:
    """The first line of the declaration that contains `lines[index]`.

    A token on an indented continuation line is quoted with the declaration's
    first line, so the detail names the declaration. Any other line, such as a
    declaration's own first line or a top-level command, is quoted as is.
    """
    line = lines[index]
    if line[:1].isspace() and not DECL_START_RE.match(line):
        for prev in range(index - 1, -1, -1):
            if DECL_START_RE.match(lines[prev]):
                return lines[prev]
    return lines[index]


def token_hits(src: str) -> list[tuple[int, str, str]]:
    stripped = strip_comments_and_strings(src)
    lines = stripped.splitlines()
    hits: list[tuple[int, str, str]] = []
    for lineno, line in enumerate(lines, start=1):
        for match in TOKEN_RE.finditer(line):
            hits.append((lineno, match.group(2), declaration_line(lines, lineno - 1).strip()[:200]))
    return hits


def module_of(package: Path, path: Path) -> str:
    relative = path.relative_to(package)
    return ".".join(relative.with_suffix("").parts)


def legal_module_name(name: str) -> bool:
    return MODULE_NAME_RE.fullmatch(name) is not None


def validate_module_name(name: str) -> None:
    if not legal_module_name(name):
        raise SystemExit(f"not a Lean module name: {name}")


def discover_lean_files(package: Path) -> list[Path]:
    found: list[Path] = []
    for dirpath, dirnames, filenames in os.walk(package):
        dirnames[:] = [
            name
            for name in dirnames
            if name not in {".git", ".lake", ".github"} and not name.startswith(".")
        ]
        for filename in filenames:
            if filename.endswith(".lean"):
                found.append(Path(dirpath) / filename)
    return sorted(found)


def read_lakefile_roots(package: Path) -> list[str]:
    path = package / "lakefile.toml"
    if not path.is_file():
        return []
    data = tomllib.loads(path.read_text())
    targets = data.get("defaultTargets") or []
    if isinstance(targets, str):
        targets = [targets]
    roots = [str(item) for item in targets if str(item).strip()]
    if roots:
        return roots
    libs = data.get("lean_lib") or []
    return [str(lib["name"]) for lib in libs if isinstance(lib, dict) and lib.get("name")]


def imported_modules(src: str) -> list[str]:
    return IMPORT_RE.findall(strip_comments_and_strings(src))


def topo_sort(modules: dict[str, Path]) -> list[str]:
    """Selected modules with local imports first, so each build compiles one file."""
    deps: dict[str, set[str]] = {}
    for name, path in modules.items():
        deps[name] = {
            imported
            for imported in imported_modules(path.read_text())
            if imported in modules and imported != name
        }
    ordered: list[str] = []
    remaining = set(modules)
    while remaining:
        ready = sorted(name for name in remaining if deps[name].isdisjoint(remaining))
        if not ready:
            ordered.extend(sorted(remaining))
            break
        ordered.extend(ready)
        remaining.difference_update(ready)
    return ordered


LEAN_IDENT_PART = r"(?:(?:[^\W\d]|_)[\w']*|«[^»]*»)"
HEADER_IMPORT_RE = re.compile(
    r"(?:(?:public|private|meta)\s+)*+import(?![\w'])\s+(?:all(?![\w'])\s+)?"
    r"(" + LEAN_IDENT_PART + r"(?:\s*\.\s*(?:" + LEAN_IDENT_PART + r"))*)"
)


def header_imports(src: str) -> list[str]:
    """Modules imported by a Lean source, read from its header.

    Handles the `module` header keyword, `prelude`, and the import modifiers
    `public`, `private`, `meta`, and `all`, in any combination, including an
    import whose module name is on the next line. Comments and strings are
    removed first. The scan stops at the first command after the imports.
    """
    text = strip_comments_and_strings(src)
    pos = 0
    found: list[str] = []
    seen_header_words: set[str] = set()
    while True:
        while pos < len(text) and text[pos].isspace():
            pos += 1
        word = re.compile(r"[A-Za-z]+").match(text, pos)
        if word and word.group(0) in ("module", "prelude") and word.group(0) not in seen_header_words:
            seen_header_words.add(word.group(0))
            pos = word.end()
            continue
        match = HEADER_IMPORT_RE.match(text, pos)
        if not match:
            break
        name = ".".join(re.findall(LEAN_IDENT_PART, match.group(1)))
        if name not in found:
            found.append(name)
        pos = match.end()
    return found


def plain_module_name(name: str) -> str:
    """Drop `«...»` quoting from identifier parts that do not need it."""
    parts = []
    for part in re.findall(LEAN_IDENT_PART, name):
        if part.startswith("«"):
            inner = part[1:-1]
            if re.fullmatch(r"(?:[^\W\d]|_)[\w']*", inner):
                part = inner
        parts.append(part)
    return ".".join(part.replace(".", "") for part in parts)


def local_package_modules(package: Path) -> dict[str, Path | None]:
    """Modules that belong to this package: module name -> source path, or None.

    A module is local when the package has its `.lean` source (outside `.lake`)
    or a compiled `.olean` under the package's own `.lake/build/lib`. Modules
    under `.lake/packages/` (dependencies) and in Lean's sysroot are not local.
    """
    local: dict[str, Path | None] = {}
    for path in discover_lean_files(package):
        module = module_of(package, path)
        if legal_module_name(module):
            local[module] = path
    lake_dir = package / ".lake"
    manifest = package / "lake-manifest.json"
    if manifest.is_file():
        try:
            lake_dir = package / str(json.loads(manifest.read_text()).get("lakeDir") or ".lake")
        except (ValueError, AttributeError):
            pass
    lib = lake_dir / "build" / "lib" / "lean"
    if lib.is_dir():
        for path in sorted(lib.rglob("*.olean")):
            module = ".".join(path.relative_to(lib).with_suffix("").parts)
            if legal_module_name(module) and module not in local:
                source = package.joinpath(*module.split(".")).with_suffix(".lean")
                local[module] = source if source.is_file() else None
    return local


def package_lib_dir(package: Path) -> Path:
    lake_dir = package / ".lake"
    manifest = package / "lake-manifest.json"
    if manifest.is_file():
        try:
            lake_dir = package / str(json.loads(manifest.read_text()).get("lakeDir") or ".lake")
        except (ValueError, AttributeError):
            pass
    return lake_dir / "build" / "lib" / "lean"


def module_olean(package: Path, module: str) -> Path:
    return package_lib_dir(package).joinpath(*module.split(".")).with_suffix(".olean")


def c5_replay_modules(package: Path, selected: list[str]) -> list[str]:
    """Selected modules plus the local-package modules they import, transitively.

    `leanchecker` without `--fresh` replays only the constants a module adds and
    trusts its imports, so a local module that plants an unchecked declaration
    escapes C5 when only its importer is selected. Replaying the transitive
    local imports closes that. Dependencies come before the modules that import
    them, each module appears once, and external imports (Init, Std, Mathlib,
    other packages under `.lake/packages/`) are never added.
    """
    local = local_package_modules(package)
    imports: dict[str, list[str]] = {}

    def local_imports(module: str) -> list[str]:
        if module not in imports:
            source = local.get(module)
            names = header_imports(source.read_text()) if source is not None else []
            imports[module] = [plain_module_name(name) for name in names]
        return imports[module]

    ordered: list[str] = []
    done: set[str] = set()
    for start in selected:
        if start in done:
            continue
        on_stack: set[str] = set()
        stack: list[tuple[str, bool]] = [(start, False)]
        while stack:
            module, expanded = stack.pop()
            if expanded:
                on_stack.discard(module)
                if module not in done:
                    done.add(module)
                    ordered.append(module)
                continue
            if module in done or module in on_stack:
                continue
            on_stack.add(module)
            stack.append((module, True))
            for imported in reversed(local_imports(module)):
                if imported in local and imported != module and imported not in done:
                    stack.append((imported, False))
    return ordered



# C5 dependency import graph: for the modules C5 replays, list every module in
# their import closure with the object file Lean loads for it. C5 uses this to
# find compiled modules that come from a dependency (a path dependency, or a
# package under .lake/packages/) rather than from this package or the toolchain.
# Imports are read from the .olean files, so a dependency module without source
# is still followed. The helper only reads module data; it checks nothing.
C5_IMPORT_GRAPH_LEAN = r"""import Lean

open Lean

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut seen : Std.HashSet Name := {}
  let mut stack : List Name := args.map String.toName
  while !stack.isEmpty do
    let m := stack.head!
    stack := stack.tail!
    if seen.contains m then continue
    seen := seen.insert m
    let f ← try findOLean m catch _ => pure ⟨""⟩
    if f.toString.isEmpty || !(← f.pathExists) then
      IO.println s!"{m}	MISSING	"
      continue
    let parts ← readModuleDataParts #[f]
    if h : parts.size = 0 then
      IO.println s!"{m}	MISSING	"
      continue
    else
      let (md, _) := parts[0]
      let imps := md.imports.toList.map (fun i => toString i.module)
      IO.println s!"{m}	{f}	{String.intercalate "," imps}"
      for i in md.imports do
        stack := i.module :: stack
"""


def _lean_sysroot(package: Path) -> Path | None:
    try:
        proc = subprocess.run(
            ["lake", "env", "printenv", "LEAN_SYSROOT"],
            cwd=package,
            env=ENV,
            capture_output=True,
            text=True,
            timeout=120,
        )
    except (OSError, subprocess.SubprocessError):
        return None
    root = proc.stdout.strip()
    if proc.returncode != 0 or not root:
        return None
    return Path(root)


def _under(path: Path, root: Path) -> bool:
    try:
        path.relative_to(root)
        return True
    except ValueError:
        return False


def c5_arg_size(module: str) -> int:
    """Conservative command-line cost of one module argument, including its pointer."""
    return len(module.encode("utf-8", "surrogatepass")) + 1 + 8


def c5_module_chunks(modules: list[str]):
    """Yield sequential chunks bounded by module count and command-line bytes."""
    limit = min(C5_DEPENDENCY_CHUNK_SIZE, C5_DEPENDENCY_REPLAY_LIMIT)
    if limit < 1:
        raise ValueError("C5 chunk size must be positive")
    chunk: list[str] = []
    used = 0
    for module in modules:
        cost = c5_arg_size(module)
        if cost > C5_CHUNK_ARG_BYTES:
            if chunk:
                yield chunk
                chunk = []
                used = 0
            yield [module]
            continue
        if chunk and (len(chunk) >= limit or used + cost > C5_CHUNK_ARG_BYTES):
            yield chunk
            chunk = []
            used = 0
        chunk.append(module)
        used += cost
    if chunk:
        yield chunk


def c5_dependency_modules(package: Path, modules: list[str]) -> tuple[list[str], dict[str, Path], list[dict]]:
    """Dependency modules in the import closure of the C5 replay list.

    Returns (dependency modules, dependencies first; module -> .olean path;
    problems). A module is a dependency module when the .olean Lean loads for
    it is neither in this package's own .lake/build/lib/lean nor in the
    toolchain sysroot: path dependencies (also through symlinks) and packages
    under .lake/packages/. Lean loads imports without replaying them
    (lean4#17456), so a dependency .olean with an ill-typed declaration is
    only caught when that module is replayed itself. Imports are read from
    the .olean files, so dependency modules without source are followed too.

    A problem (the graph helper failed, the sysroot is unknown, or an imported
    module has no .olean) is returned so the caller reports it as not_reached
    / gap-import-unchecked, never as a pass.
    """
    if not modules:
        return [], {}, []
    sysroot = _lean_sysroot(package)
    if sysroot is None:
        return [], {}, [{
            "module": modules[0],
            "reason": "dependency_scan_failed",
            "detail": "could not read LEAN_SYSROOT, so dependency modules could not be told apart from toolchain modules",
        }]
    sysroot = sysroot.resolve()
    local_lib = package_lib_dir(package).resolve()
    graph: dict[str, tuple[Path | None, list[str]]] = {}
    scan_problems: list[dict] = []
    split_scan = (
        len(modules) > C5_DEPENDENCY_REPLAY_LIMIT
        or sum(c5_arg_size(module) for module in modules) > C5_CHUNK_ARG_BYTES
    )
    with tempfile.TemporaryDirectory(prefix="sorry-detect-c5-deps-") as tmp:
        helper = Path(tmp) / "C5ImportGraph.lean"
        helper.write_text(C5_IMPORT_GRAPH_LEAN)
        try:
            scan_chunks = list(c5_module_chunks(modules)) if split_scan else [modules]
        except ValueError as exc:
            return [], {}, [{"module": modules[0], "reason": "dependency_scan_failed", "detail": str(exc)}]
        for chunk in scan_chunks:
            if split_scan:
                # Earlier successful chunks already traversed these roots.
                chunk = [module for module in chunk if module not in graph]
                if not chunk:
                    continue
            if split_scan and any(c5_arg_size(module) > C5_CHUNK_ARG_BYTES for module in chunk):
                scan_problems.append({
                    "module": chunk[0],
                    "reason": "dependency_scan_failed",
                    "detail": "module name exceeds the C5 command-line argument limit",
                })
                continue
            try:
                rec = run_at(
                    package,
                    ["lake", "env", "lean", "--run", str(helper), *chunk],
                    timeout=C5_REPLAY_TIMEOUT,
                )
            except OSError as exc:
                if not split_scan:
                    raise
                rec = {"exit_code": None, "stdout": "", "stderr": str(exc), "timeout": False}
            if rec.get("exit_code") != 0 or rec.get("timeout"):
                problem = {
                    "module": chunk[0],
                    "reason": "dependency_scan_failed",
                    "detail": "listing the import closure failed: " + tail(sanitize_log(combined(rec), package), 10),
                }
                if not split_scan:
                    return [], {}, [problem]
                scan_problems.append(problem)
                continue
            for line in (rec.get("stdout") or "").splitlines():
                parts = line.split("\t")
                if len(parts) != 3:
                    continue
                name, path, imports = parts
                entry = (None if path == "MISSING" else Path(path), [i for i in imports.split(",") if i])
                if split_scan and name in graph and graph[name] != entry:
                    scan_problems.append({
                        "module": name,
                        "reason": "dependency_scan_failed",
                        "detail": "import graph chunks reported conflicting data for this module",
                    })
                    continue
                graph[name] = entry

    def kind(name: str) -> str:
        entry = graph.get(name)
        if entry is None or entry[0] is None:
            return "missing"
        resolved = entry[0].resolve()
        if _under(resolved, local_lib):
            return "local"
        if _under(resolved, sysroot):
            return "sysroot"
        return "dependency"

    # Depth-first post-order from the replay list, so dependencies come first.
    ordered: list[str] = []
    done: set[str] = set()
    for start in modules:
        stack: list[tuple[str, bool]] = [(start, False)]
        on_stack: set[str] = set()
        while stack:
            name, expanded = stack.pop()
            if expanded:
                on_stack.discard(name)
                if name not in done:
                    done.add(name)
                    ordered.append(name)
                continue
            if name in done or name in on_stack:
                continue
            on_stack.add(name)
            stack.append((name, True))
            for imported in reversed(graph.get(name, (None, []))[1]):
                if imported not in done:
                    stack.append((imported, False))
    deps = [name for name in ordered if kind(name) == "dependency"]
    paths = {name: graph[name][0] for name in deps}
    problems: list[dict] = list(scan_problems)
    local = local_package_modules(package)
    for name in ordered:
        if kind(name) == "missing" and name not in local and name not in modules:
            problems.append({
                "module": name,
                "reason": "missing_olean",
                "detail": "an imported module has no .olean, so its origin could not be checked",
            })
    return deps, paths, problems


def exact_replay_cmd(helper: Path, module: str) -> list[str]:
    return ["lake", "env", "lean", "--run", str(helper), module]


def lean_probe_compiles(package: Path, source: str) -> bool:
    """True when `lake env lean` accepts `source` with the package toolchain."""
    with tempfile.TemporaryDirectory(prefix="sorry-detect-c5-probe-") as tmp:
        probe = Path(tmp) / "C5ReplayProbe.lean"
        probe.write_text(source)
        rec = run_at(package, ["lake", "env", "lean", str(probe)], timeout=120)
    return rec.get("exit_code") == 0 and not rec.get("timeout")


def c5_replay_api(package: Path) -> str:
    """Which kernel replay declaration the package toolchain provides.

    Prefers Lean.Kernel.Environment.replay (Lean 4.34 and later). Falls back
    to Lean.Environment.replay (Lean 4.33). Returns `missing` when neither
    compiles, so C5 can fail instead of skipping replay.
    """
    if lean_probe_compiles(package, C5_KERNEL_REPLAY_PROBE):
        return "kernel"
    if lean_probe_compiles(package, C5_ENVIRONMENT_REPLAY_PROBE):
        return "environment"
    return "missing"


def c5_exact_replay_lean(package: Path) -> str:
    """C5 helper source for this package's Lean kernel replay API."""
    api = c5_replay_api(package)
    print(f"C5 replay API {api}", file=sys.stderr, flush=True)
    return c5_exact_replay_source(api)


def c5_prefix_closure(package: Path, modules: list[str]) -> list[str]:
    """Add every local-package module whose name has a listed module as a prefix.

    leanchecker M also replays every module under the prefix M. Replaying
    exactly M alone would drop those descendants when they are neither selected
    nor imported, so they are added here and replayed one at a time, each
    exactly. Descendants come right after the module whose prefix they share.
    External modules (dependencies, sysroot) are never added.
    """
    local = sorted(local_package_modules(package))
    out: list[str] = []
    seen: set[str] = set()
    for module in modules:
        for candidate in [module] + [m for m in local if m.startswith(module + ".")]:
            if candidate not in seen:
                seen.add(candidate)
                out.append(candidate)
    return out


def _toolchain_bin(package: Path, exe: str) -> Path | None:
    try:
        proc = subprocess.run(
            ["lake", "env", "printenv", "LEAN_SYSROOT"],
            cwd=package,
            env=ENV,
            capture_output=True,
            text=True,
            timeout=120,
        )
    except (OSError, subprocess.SubprocessError):
        return None
    root = proc.stdout.strip()
    if proc.returncode != 0 or not root:
        return None
    binary = Path(root) / "bin" / exe
    return binary if binary.is_file() else None


def fallback_export_check(package: Path, module: str, timeout: int, mem_mb: int = 0) -> dict:
    """Check one module with independent kernels after its Lean replay hit the memory cap.

    Exports the module (with its import closure) to NDJSON with leanexport,
    then runs con-leche and con-ron on that export. Status is
      accept  both kernels exit 0,
      reject  a kernel exits non-zero with a rejection message,
      inconclusive  anything else (missing binary, crash, timeout, memory cap,
                    export failure). Inconclusive keeps the module
                    not_reached / gap-import-unchecked, never a pass.
    """
    started = time.monotonic()
    result: dict = {"status": "inconclusive", "kernels": {}}
    bins = {name: _toolchain_bin(package, name) for name in ("leanexport",) + C5_FALLBACK_KERNELS}
    missing = [name for name, path in bins.items() if path is None]
    if missing:
        result["detail"] = "not in the package toolchain: " + ", ".join(missing)
        result["elapsed"] = round(time.monotonic() - started, 1)
        return result
    with tempfile.TemporaryDirectory(prefix="sorry-detect-c5-export-") as tmp:
        export = Path(tmp) / "export.ndjson"
        with export.open("wb") as fh:
            try:
                proc = subprocess.run(
                    ["lake", "env", "leanexport", module],
                    cwd=package,
                    env=ENV,
                    stdout=fh,
                    stderr=subprocess.PIPE,
                    timeout=min(timeout, C5_EXPORT_TIMEOUT) if timeout else C5_EXPORT_TIMEOUT,
                )
                export_rc = proc.returncode
                export_err = proc.stderr.decode(errors="replace")
            except subprocess.TimeoutExpired:
                export_rc, export_err = None, "leanexport timed out"
            except OSError as exc:
                export_rc, export_err = None, f"leanexport could not start: {exc}"
        result["export"] = {"exit_code": export_rc, "bytes": export.stat().st_size if export.exists() else 0}
        if export_rc != 0 or not export.exists() or export.stat().st_size == 0:
            result["detail"] = "leanexport failed: " + tail(export_err, 10)
            result["elapsed"] = round(time.monotonic() - started, 1)
            return result
        statuses = []
        for name in C5_FALLBACK_KERNELS:
            print(f"C5 fallback {name} {module}", file=sys.stderr, flush=True)
            rec = run_replay(package, ["lake", "env", name, str(export)], timeout=timeout, mem_mb=mem_mb)
            text = combined(rec)
            reason = replay_not_reached_reason(rec, mem_mb)
            code = rec.get("exit_code")
            if reason is None and code == 0:
                status = "accept"
            elif reason is None and code not in (0, None) and "reject" in text.lower():
                status = "reject"
            else:
                status = "inconclusive"
            statuses.append(status)
            result["kernels"][name] = {
                "status": status,
                "exit_code": code,
                "peak_rss_mb": rec.get("peak_rss_mb"),
                "detail": tail(sanitize_log(text, package), 8),
            }
            if status == "reject":
                result["status"] = "reject"
                result["rejected_by"] = name
                result["detail"] = result["kernels"][name]["detail"]
                break
        else:
            if statuses and all(st == "accept" for st in statuses):
                result["status"] = "accept"
            else:
                result["detail"] = "a fallback kernel did not reach a verdict"
    result["elapsed"] = round(time.monotonic() - started, 1)
    return result


def allowlist_of(extra: list[str]) -> set[str]:
    return set(BASE_ALLOWLIST) | set(extra)


def outside_allowlist(axioms: list[str], allowed: set[str]) -> list[str]:
    return [axiom for axiom in axioms if axiom not in allowed]


def render_dump(kind: str, modules: list[str], out_rel: str, extra: list[str] | None = None) -> str:
    quoted = ", ".join(f"`{name}" for name in modules)
    if kind == "module":
        header = "module\n\npublic import Lean\n" + "\n".join(
            f"import all {name}" for name in modules
        )
    else:
        header = "import Lean\n" + "\n".join(f"import {name}" for name in modules)
    path_lit = json.dumps(out_rel)
    return f"""{header}

open Lean

elab "integrity_axiom_dump" : command => withoutExporting do
  let selected : Std.HashSet Name :=
    (#[ {quoted} ] : Array Name).foldl (init := ({{}} : Std.HashSet Name)) fun s n => s.insert n
  let env ← getEnv
  let mut lines : Array String := #[]
  let names := env.constants.fold (init := (#[] : Array Name)) fun acc name _ => acc.push name
  for name in names do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx]!
    if !selected.contains mod then continue
    let axs ← collectAxioms name
    let axStr := String.intercalate "," (axs.toList.map Name.toString)
    lines := lines.push s!"{{name}}\\t{{mod}}\\t{{axStr}}"
  lines := lines.qsort
  IO.FS.writeFile {path_lit} (String.intercalate "\\n" lines.toList ++ "\\n")
  IO.println s!"INTEGRITY_DECLS {{lines.size}}"

integrity_axiom_dump
""" + render_c4a(extra or [], c4a_out_rel(out_rel)) + render_c4b(extra or [], c4b_out_rel(out_rel))


def c4a_out_rel(out_rel: str) -> str:
    return out_rel[: -len(".tsv")] + "-c4a.tsv" if out_rel.endswith(".tsv") else out_rel + "-c4a"


def render_c4a(extra: list[str], out_rel: str) -> str:
    """C4a: shape of each `--extra-axioms` axiom. Empty when no extra axiom is named.

    For every named constant that is an axiom, walk the `forallE` telescope of
    its type. A binder is reported when the head constant of its type is a
    class or structure and the binder type is not a Prop, whatever the binder
    info (`[S : Semantics]` or `(S : Semantics)`). Such an axiom asserts its
    body of every instance, including instances the package can build to
    contradict it (mit-pdos/etcd-grove#94).
    """
    if not extra:
        return ""
    names = ", ".join(json.dumps(name) for name in extra)
    path_lit = json.dumps(out_rel)
    return f"""
elab "integrity_c4a_dump" : command => withoutExporting do
  let env ← getEnv
  let mut lines : Array String := #[]
  for raw in ([{names}] : List String) do
    let name := raw.splitOn "." |>.foldl (init := Name.anonymous) fun acc part =>
      if part.isEmpty then acc else Name.mkStr acc part
    match env.find? name with
    | some (.axiomInfo info) =>
      let mod := match env.getModuleIdxFor? name with
        | some idx => env.header.moduleNames[idx]!.toString
        | none => ""
      let hits ← Lean.Elab.Command.liftTermElabM <| Meta.MetaM.run' <|
        Meta.forallTelescope info.type fun xs _body => do
          let mut hits : Array String := #[]
          for x in xs do
            let d ← x.fvarId!.getDecl
            let ty ← Meta.whnf d.type
            let some head := ty.getAppFn.constName? | continue
            if Lean.isClass env head || Lean.isStructure env head then
              let prop ← Meta.isProp d.type
              if !prop then
                let bi := if d.binderInfo.isInstImplicit then "instance" else "explicit"
                hits := hits.push s!"{{d.userName}}:{{head}}:{{bi}}"
          return hits
      let status := if hits.isEmpty then "ok" else "flag"
      lines := lines.push s!"{{status}}\t{{name}}\t{{mod}}\t{{String.intercalate ";" hits.toList}}"
    | some _ => lines := lines.push s!"not-axiom\t{{raw}}\t\t"
    | none => lines := lines.push s!"missing\t{{raw}}\t\t"
  IO.FS.writeFile {path_lit} (String.intercalate "\\n" lines.toList ++ "\\n")
  IO.println s!"INTEGRITY_C4A {{lines.size}}"

integrity_c4a_dump
"""



def c4b_out_rel(out_rel: str) -> str:
    return out_rel[: -len(".tsv")] + "-c4b.tsv" if out_rel.endswith(".tsv") else out_rel + "-c4b"


C4B_HELPERS = '\ndef c4bNegBody? (t : Expr) : Option Expr :=\n  if t.isAppOfArity ``Not 1 then some t.appArg!\n  else if t.isArrow && t.bindingBody!.isConstOf ``False then some t.bindingDomain!\n  else none\n\ndef c4bConsts (ci : ConstantInfo) : Array Name :=\n  match ci.value? (allowOpaque := true) with\n  | some v => ci.type.getUsedConstants ++ v.getUsedConstants\n  | none => ci.type.getUsedConstants\n\npartial def c4bAxsOf (env : Environment) (roots : Array Name) : Array Name := Id.run do\n  let mut seen : Std.HashSet Name := {}\n  let mut stack := roots\n  let mut out : Array Name := #[]\n  while !stack.isEmpty do\n    let n := stack.back!\n    stack := stack.pop\n    if seen.contains n then continue\n    seen := seen.insert n\n    match env.find? n with\n    | none => pure ()\n    | some ci =>\n      if ci.isAxiom then out := out.push n\n      for c in c4bConsts ci do\n        stack := stack.push c\n  return out.qsort Name.lt\n\nopen Lean.Meta in\npartial def c4bInhabit (t : Expr) (fuel : Nat) : MetaM (Option Expr) := do\n  if fuel == 0 then return none\n  let t ← instantiateMVars t\n  for d in (← getLCtx) do\n    if d.isImplementationDetail then continue\n    if ← isDefEq d.type t then return some d.toExpr\n  let tw ← whnf t\n  if tw.isAppOfArity ``Nonempty 1 then\n    let inner := tw.appArg!\n    let w? ← forallTelescope inner fun xs body => do\n      match ← c4bInhabit body (fuel - 1) with\n      | some b => pure (some (← mkLambdaFVars xs b))\n      | none => pure none\n    if let some w := w? then\n      return some (← mkAppM ``Nonempty.intro #[w])\n    if let some w ← c4bInhabit inner (fuel - 1) then\n      return some (← mkAppM ``Nonempty.intro #[w])\n    return none\n  if tw.isForall then\n    return ← forallTelescope tw fun xs body => do\n      match ← c4bInhabit body (fuel - 1) with\n      | some b => pure (some (← mkLambdaFVars xs b))\n      | none => pure none\n  if (← getEnv).contains ``Classical.choice then\n    let nt ← mkAppM ``Nonempty #[t]\n    for d in (← getLCtx) do\n      if d.isImplementationDetail then continue\n      if ← isDefEq d.type nt then\n        return some (← mkAppM ``Classical.choice #[d.toExpr])\n  if tw.isConstOf ``True then return some (mkConst ``True.intro)\n  if tw.isAppOfArity ``Eq 3 then\n    if ← isDefEq tw.appFn!.appArg! tw.appArg! then\n      return some (← mkEqRefl tw.appFn!.appArg!)\n  if tw.isAppOfArity ``And 2 then\n    if let some a ← c4bInhabit tw.appFn!.appArg! (fuel - 1) then\n      if let some b ← c4bInhabit tw.appArg! (fuel - 1) then\n        return some (← mkAppM ``And.intro #[a, b])\n  try\n    if ← isProp t then\n      let dt ← mkAppM ``Decidable #[t]\n      let d ← synthInstance dt\n      let b ← mkDecide d\n      if ← isDefEq b (mkConst ``true) then\n        return some (← mkDecideProof dt)\n  catch _ => pure ()\n  return none\n'
C4B_ELAB = '\nelab "integrity_c4b_dump" : command => withoutExporting do\n  let env ← getEnv\n  let stdAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]\n  let mut lines : Array String := #[]\n  let found ← Lean.Elab.Command.liftTermElabM do\n    let mut lines : Array String := #[]\n    let mut axs : Array (Name × Expr × String) := #[]\n    for raw in ([NAMES] : List String) do\n      let name := raw.splitOn "." |>.foldl (init := Name.anonymous) fun acc part =>\n        if part.isEmpty then acc else Name.mkStr acc part\n      if axs.any (fun a => a.1 == name) then continue\n      if let some (.axiomInfo info) := env.find? name then\n        let mod := match env.getModuleIdxFor? name with\n          | some idx => env.header.moduleNames[idx]!.toString\n          | none => ""\n        axs := axs.push (name, info.type, mod)\n    let stdOnly := fun (used : Array Name) => used.all (fun n => stdAxioms.contains n)\n    for (n, t, m) in axs do\n      let tw ← whnf t\n      if tw.isConstOf ``False then\n        lines := lines.push s!"flag\\t{n}\\t{m}\\tAXIOM_IS_FALSE: the allowed axiom has type False"\n    for (a, ta, ma) in axs do\n      for (b, tb, _) in axs do\n        if a == b then continue\n        if let some p := c4bNegBody? tb then\n          if ← isDefEq ta p then\n            lines := lines.push s!"flag\\t{b}\\t{ma}\\tPAIR_NEGATION: {b} is definitionally the negation of the allowed axiom {a}"\n    for (n, t, m) in axs do\n      let some p := c4bNegBody? t | continue\n      let saved ← getThe Lean.Core.State\n      let mut witness : Option (Expr × String) := none\n      let built ← try c4bInhabit p 8 catch _ => pure none\n      if let some e := built then\n        let e ← instantiateMVars e\n        let good ← try\n            pure (!e.hasExprMVar && !e.hasSorry && (← isDefEq (← inferType e) p))\n          catch _ => pure false\n        if good then\n          let checked ← try Meta.check e; pure true catch _ => pure false\n          if checked then\n            witness := some (e, "bounded prover")\n      if witness.isNone then\n        for (cn, ci) in (← getEnv).constants.toList do\n          if ci.isUnsafe || ci.isPartial then continue\n          unless ci.isTheorem || ci.isDefinition || ci.isAxiom do continue\n          if axs.any (fun a => a.1 == cn) then continue\n          let same ← try isDefEq ci.type p catch _ => pure false\n          if same then\n            witness := some (Lean.mkConst cn (ci.levelParams.map Lean.mkLevelParam), s!"existing declaration {cn}")\n            break\n      modifyThe Lean.Core.State fun s => { s with messages := saved.messages }\n      if let some (e, how) := witness then\n        let used := c4bAxsOf (← getEnv) e.getUsedConstants\n        if stdOnly used then\n          let shown := if used.isEmpty then "no axioms" else ", ".intercalate (used.toList.map Name.toString)\n          lines := lines.push s!"flag\\t{n}\\t{m}\\tNEGATES_PROVED: {n} negates a statement proved from the standard axioms only ({how}; proof uses {shown})"\n    return lines\n  lines := found.qsort\n  IO.FS.writeFile PATHLIT (String.intercalate "\\n" lines.toList ++ "\\n")\n  IO.println s!"INTEGRITY_C4B {lines.size}"\n\nintegrity_c4b_dump\n'

def render_c4b(extra: list[str], out_rel: str) -> str:
    """C4b: jointly incompatible allowed axioms. Empty when no extra axiom is named.

    Three refutations, each checked by Lean: an allowed axiom whose type is
    False; two allowed axioms where one is definitionally the negation of the
    other; and an allowed axiom that is the negation of a statement that a
    bounded prover, or an existing declaration, proves using only propext,
    Classical.choice, and Quot.sound.
    """
    if not extra:
        return ""
    names = ", ".join(json.dumps(name) for name in extra)
    text = C4B_HELPERS + C4B_ELAB
    return "\n\nopen Lean Elab Term Meta\n" + text.replace("[NAMES]", "[" + names + "]").replace("PATHLIT", json.dumps(out_rel))

def parse_axiom_tsv(text: str) -> list[dict]:
    rows = []
    for line in text.splitlines():
        if not line.strip():
            continue
        decl, module, axioms = (line.split("\t") + ["", ""])[:3]
        axiom_list = [item for item in axioms.split(",") if item]
        rows.append({"decl": decl, "module": module, "axioms": axiom_list})
    return rows


def fmt_elapsed(seconds: float) -> str:
    total = int(round(seconds))
    minutes, secs = divmod(total, 60)
    hours, minutes = divmod(minutes, 60)
    if hours:
        return f"{hours}h {minutes}m {secs}s"
    if minutes:
        return f"{minutes}m {secs}s"
    return f"{seconds:.1f}s"


def rel_display(package: Path, path: Path) -> str:
    try:
        return path.relative_to(package).as_posix()
    except ValueError:
        return path.name


def sanitize_log(text: str, package: Path) -> str:
    """Drop credential-bearing Lake chatter and rewrite absolute paths."""
    prefix = package.as_posix().rstrip("/") + "/"
    kept = []
    for line in text.splitlines():
        if re.search(r"x-access-token|ghp_|github_pat_|ghs_", line):
            continue
        if "remote URL changed" in line or line.strip().startswith(("old:", "new:")):
            continue
        kept.append(line.replace(prefix, ""))
    return "\n".join(kept).strip()


def check_cache(package: Path) -> dict:
    rec = run_at(package, ["lake", "exe", "cache", "get"], timeout=3600)
    text = combined(rec).lower()
    missing = (
        "unknown executable" in text
        or "no such executable" in text
        or "executable 'cache'" in text
        or "executable cache" in text
    )
    if rec["exit_code"] == 0 and not rec["timeout"]:
        status = "pass"
    elif missing and not rec["timeout"]:
        status = "skip"
    else:
        status = "flag"
    return {"status": status, "rec": rec}


def build_modules(package: Path, order: list[str], jobs: int) -> dict:
    """Build modules in dependency order.

    A module starts only after the selected modules it imports have finished,
    so a kernel certificate is not elaborated many times at once.
    """
    started = time.monotonic()
    if jobs < 1:
        raise SystemExit("--jobs must be at least 1")
    failures: list[tuple[str, dict]] = []
    index = {name: position for position, name in enumerate(order)}
    pending = list(order)
    active: dict[str, subprocess.Popen] = {}
    done: set[str] = set()
    by_path = {
        module: package.joinpath(*module.split(".")).with_suffix(".lean")
        for module in order
        if package.joinpath(*module.split(".")).with_suffix(".lean").is_file()
    }

    def deps_ready(module: str) -> bool:
        path = by_path.get(module)
        if path is None:
            return True
        for imported in imported_modules(path.read_text()):
            if imported in index and imported not in done and imported != module:
                return False
        return True

    while pending or active:
        while pending and len(active) < jobs:
            nxt = next((name for name in pending if deps_ready(name)), None)
            if nxt is None:
                break
            pending.remove(nxt)
            print(
                f"C1 {len(done) + len(active) + 1}/{len(order)} {nxt}",
                file=sys.stderr,
                flush=True,
            )
            active[nxt] = subprocess.Popen(
                sandboxed_build_cmd(package, nxt),
                cwd=package,
                env=ENV,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
        if not active:
            failures.append(
                (
                    pending[0],
                    {
                        "cmd": ["lake", "build"],
                        "exit_code": 1,
                        "stdout": "",
                        "stderr": "import cycle among selected modules: " + ", ".join(pending),
                        "timeout": False,
                    },
                )
            )
            break
        module, proc = next(iter(active.items()))
        try:
            stdout, stderr = proc.communicate(timeout=C2_TIMEOUT)
            rec = {
                "cmd": ["lake", "build", f"+{module}"],
                "exit_code": proc.returncode,
                "stdout": stdout,
                "stderr": stderr,
                "timeout": False,
            }
        except subprocess.TimeoutExpired:
            proc.kill()
            stdout, stderr = proc.communicate()
            rec = {
                "cmd": ["lake", "build", f"+{module}"],
                "exit_code": None,
                "stdout": stdout or "",
                "stderr": (stderr or "") + f"\nTIMEOUT after {C2_TIMEOUT}s",
                "timeout": True,
            }
        del active[module]
        note_sandbox_failure(rec)
        if rec["timeout"] or rec["exit_code"] != 0:
            failures.append((module, rec))
            for other in active.values():
                other.kill()
            for other in list(active.values()):
                other.communicate()
            active.clear()
            break
        done.add(module)
    return {
        "status": "flag" if failures else "pass",
        "failures": failures,
        "elapsed": time.monotonic() - started,
        "built": len(done),
    }


def lean_options(package: Path) -> list[str]:
    """Package `[leanOptions]`, passed through so C2 matches `lake build`."""
    path = package / "lakefile.toml"
    if not path.is_file():
        return []
    data = tomllib.loads(path.read_text())
    options = data.get("leanOptions") or {}
    if not isinstance(options, dict):
        return []
    flat: list[tuple[str, object]] = []

    def walk(prefix: str, value: object) -> None:
        # TOML treats `pp.unicode.fun = true` as nested tables.
        if isinstance(value, dict):
            for key, inner in value.items():
                walk(f"{prefix}.{key}" if prefix else str(key), inner)
            return
        flat.append((prefix, value))

    walk("", options)
    flags = []
    for key, value in flat:
        if isinstance(value, bool):
            rendered = "true" if value else "false"
        else:
            rendered = str(value)
        flags.append(f"-D{key}={rendered}")
    return flags


def check_warnings(package: Path, files: list[tuple[str, Path]]) -> dict:
    """Elaborate each file with warnings as errors, reusing C1 oleans.

    `lake lean` would rebuild imports under the new option and attribute a
    dependency's warning to every importer.
    """
    started = time.monotonic()
    flags = []
    options = lean_options(package) + ["-DwarningAsError=true"]
    for index, (module, path) in enumerate(files, start=1):
        relative = rel_display(package, path)
        print(f"C2 {index}/{len(files)} {relative}", file=sys.stderr, flush=True)
        dest = package / ".lake" / "build" / "c2" / f"{module}.olean"
        dest.parent.mkdir(parents=True, exist_ok=True)
        rec = run_at(
            package,
            sandboxed_lean_cmd(package, [*options, "-o", str(dest), relative]),
            timeout=C2_TIMEOUT,
        )
        if rec["timeout"] or rec["exit_code"] != 0:
            flags.append(
                {
                    "checker": "C2",
                    "module": module,
                    "file": relative,
                    "detail": tail(sanitize_log(combined(rec), package)),
                }
            )
    return {
        "status": "flag" if flags else "pass",
        "flags": flags,
        "elapsed": time.monotonic() - started,
    }


def check_tokens(package: Path, files: list[tuple[str, Path]]) -> dict:
    flags = []
    for module, path in files:
        for lineno, token, excerpt in token_hits(path.read_text()):
            flags.append(
                {
                    "checker": "C3",
                    "module": module,
                    "file": rel_display(package, path),
                    "line": lineno,
                    "token": token,
                    "detail": excerpt,
                }
            )
    return {"status": "flag" if flags else "pass", "flags": flags}


SANDBOX_ERRORS: list[str] = []


def note_sandbox_failure(rec: dict) -> None:
    """Record a bwrap startup failure.

    bwrap reports its own setup errors as `bwrap: ...` on stderr and exits
    before the inner command runs, so there is no Lean output. Such a failure
    is an infrastructure error, not a verdict on the code.
    """
    if rec.get("timeout") or rec.get("exit_code") in (0, None):
        return
    if (rec.get("stdout") or "").strip():
        return
    lines = [line.strip() for line in (rec.get("stderr") or "").splitlines() if line.strip()]
    if lines and all(line.startswith("bwrap:") for line in lines):
        message = "\n".join(lines)
        if message not in SANDBOX_ERRORS:
            SANDBOX_ERRORS.append(message)


def sandbox_preflight(package: Path) -> None:
    """Start the sandbox once on `true`, so a sandbox that cannot start is seen before C1."""
    if shutil.which("bwrap") is None:
        return
    note_sandbox_failure(run_at(package, _sandboxed_inner(package, ["true"]), timeout=120))


def sandboxed_lean_cmd(package: Path, lean_args: list[str]) -> list[str]:
    return _sandboxed_inner(package, ["lake", "env", "lean", *lean_args])


def _sandboxed_inner(package: Path, inner: list[str]) -> list[str]:
    import sandbox_build

    require = os.environ.get("SORRY_DETECT_REQUIRE_SANDBOX") == "1"
    if shutil.which("bwrap") is None:
        if require:
            raise SystemExit("bwrap is required for candidate compilation")
        return inner
    checker = Path(os.environ["SORRY_DETECT_CHECKER"]) if os.environ.get("SORRY_DETECT_CHECKER") else Path(__file__).resolve().parent
    spec = Path(os.environ["SORRY_DETECT_SPEC"]) if os.environ.get("SORRY_DETECT_SPEC") else None
    cmd = sandbox_build.bwrap_command(package, inner, checker=checker, spec=spec)
    sandbox_build.require_containment(cmd)
    return cmd


def sandboxed_build_cmd(package: Path, module: str) -> list[str]:
    """``lake build`` inside bwrap when the runner requires a sandbox."""
    return _sandboxed_inner(package, ["lake", "build", f"+{module}"])


def run_dump(package: Path, kind: str, modules: list[str], work: Path, extra: list[str] | None = None) -> dict:
    out_rel = f".lake/build/integrity/axioms-{kind}.tsv"
    dump_path = work / f"Dump-{kind}.lean"
    dump_path.write_text(render_dump(kind, modules, out_rel, extra))
    (package / out_rel).parent.mkdir(parents=True, exist_ok=True)
    print(f"C4 elaborating {kind} dump ({len(modules)} modules)", file=sys.stderr, flush=True)
    rec = run_at(
        package,
        sandboxed_lean_cmd(package, [dump_path.relative_to(package).as_posix()]),
        timeout=7200,
    )
    tsv_path = package / out_rel
    rows: list[dict] = []
    if rec["exit_code"] == 0 and not rec["timeout"] and tsv_path.is_file():
        rows = parse_axiom_tsv(tsv_path.read_text())
    c4a_rows: list[dict] = []
    if extra:
        c4a_path = package / c4a_out_rel(out_rel)
        if rec["exit_code"] == 0 and not rec["timeout"] and c4a_path.is_file():
            for line in c4a_path.read_text().splitlines():
                if not line.strip():
                    continue
                status, name, mod, hits = (line.split("	") + ["", "", ""])[:4]
                c4a_rows.append({"status": status, "axiom": name, "module": mod, "binders": [h for h in hits.split(";") if h]})
    c4b_rows: list[dict] | None = None
    if extra:
        c4b_path = package / c4b_out_rel(out_rel)
        if rec["exit_code"] == 0 and not rec["timeout"] and c4b_path.is_file():
            c4b_rows = []
            for line in c4b_path.read_text().splitlines():
                if not line.strip():
                    continue
                status, name, mod, detail = (line.split("\t") + ["", "", ""])[:4]
                c4b_rows.append({"status": status, "axiom": name, "module": mod, "detail": detail})
    return {
        "rec": rec,
        "rows": rows,
        "dump": rel_display(package, dump_path),
        "c4a_rows": c4a_rows,
        "c4b_rows": c4b_rows,
    }


def module_file(module: str) -> str:
    return Path(*module.split(".")).with_suffix(".lean").as_posix()


def check_axioms(
    package: Path,
    groups: dict[str, list[str]],
    allowed: set[str],
    declarations: list[str],
    namespaces: list[str],
    trust: dict | None = None,
    extra: list[str] | None = None,
) -> dict:
    started = time.monotonic()
    work = package / ".lake" / "integrity"
    work.mkdir(parents=True, exist_ok=True)
    rows: list[dict] = []
    c4a_rows: list[dict] = []
    c4b_rows: list[dict] = []
    c4b_missing = False
    errors = []
    for kind, modules in groups.items():
        if not modules:
            continue
        result = run_dump(package, kind, modules, work, extra)
        if result["rec"]["timeout"] or result["rec"]["exit_code"] != 0:
            errors.append(
                {
                    "checker": "C4",
                    "module": kind,
                    "file": result["dump"],
                    "detail": tail(sanitize_log(combined(result["rec"]), package), 80),
                }
            )
            continue
        rows.extend(result["rows"])
        c4a_rows.extend(result.get("c4a_rows") or [])
        if result.get("c4b_rows") is None:
            c4b_missing = True
        else:
            c4b_rows.extend(result["c4b_rows"])
    if declarations:
        wanted = set(declarations)
        found = {row["decl"] for row in rows}
        rows = [row for row in rows if row["decl"] in wanted]
        for name in declarations:
            if name not in found:
                errors.append(
                    {
                        "checker": "C4",
                        "decl": name,
                        "detail": "declaration was not found in the selected modules",
                    }
                )
    if namespaces:
        rows = [
            row
            for row in rows
            if any(module_matches(row["decl"], namespace) for namespace in namespaces)
        ]
    flags = list(errors)
    if not errors and not rows:
        flags.append({"checker": "C4", "detail": "no declarations were found in the selected modules"})
    histogram: dict[str, int] = {}
    for row in rows:
        key = ", ".join(row["axioms"]) if row["axioms"] else "(none)"
        histogram[key] = histogram.get(key, 0) + 1
    trusted: list[dict] = []
    if trust is not None and not errors:
        trust_flags, trusted = apply_trust_boundary(
            rows, allowed, trust["entries"], trust["problems"], package, trust["data_doc"]
        )
        flags.extend(trust_flags)
    else:
        if trust is not None:
            flags.extend({"checker": "C4", "detail": problem} for problem in trust["problems"])
        for row in rows:
            outside = outside_allowlist(row["axioms"], allowed)
            if outside:
                flags.append(
                    {
                        "checker": "C4",
                        "decl": row["decl"],
                        "module": row["module"],
                        "file": module_file(row["module"]),
                        "axioms": row["axioms"],
                        "outside": outside,
                    }
                )
    rows.sort(key=lambda row: row["decl"])
    flags.sort(key=lambda flag: (flag.get("decl") or flag.get("module") or "", flag.get("detail", "")))
    status = "flag" if flags else ("pass_trusted_native" if trusted else "pass")
    c4a = check_c4a(c4a_rows, list(extra or []), errors_present=bool(errors))
    c4b = check_c4b(c4b_rows, list(extra or []), errors_present=bool(errors) or c4b_missing)
    return {
        "status": status,
        "flags": flags,
        "trusted_native": trusted,
        "c4a": c4a,
        "c4b": c4b,
        "rows": rows,
        "histogram": histogram,
        "elapsed": time.monotonic() - started,
    }



TRUST_NEVER = {"sorryAx"}
DATA_DOC_RE = re.compile(r"/--\s*(.*?)\s*sha256\s+([0-9a-f]{64})")
DATA_DEF_RE = re.compile(r"def\s+(\w+)\b")


C4A_REASON = "allowed axiom universally quantifies over a non-Prop class/structure"


def check_c4a(rows: list[dict], extra: list[str], errors_present: bool) -> dict:
    """C4a findings for the axioms named in --extra-axioms. Not run when none are named."""
    if not extra:
        return {"status": "not-run", "flags": [], "rows": []}
    flags: list[dict] = []
    seen: dict[str, dict] = {}
    for row in rows:
        seen.setdefault(row["axiom"], row)
    if errors_present or not rows:
        flags.append(
            {
                "checker": "C4a",
                "detail": "VACUOUS_ALLOWED_AXIOM check did not run: the C4 dump failed or wrote no C4a rows",
            }
        )
    else:
        for name in extra:
            row = seen.get(name)
            if row is None:
                flags.append({"checker": "C4a", "decl": name, "detail": "VACUOUS_ALLOWED_AXIOM check: no C4a row for this extra axiom"})
            elif row["status"] == "flag":
                flags.append(
                    {
                        "checker": "C4a",
                        "decl": name,
                        "module": row["module"],
                        "file": module_file(row["module"]) if row["module"] else "",
                        "detail": "VACUOUS_ALLOWED_AXIOM: " + C4A_REASON + " (" + ", ".join(row["binders"]) + ")",
                    }
                )
    return {"status": "flag" if flags else "pass", "flags": flags, "rows": rows}


def check_c4b(rows: list[dict], extra: list[str], errors_present: bool) -> dict:
    """C4b findings: jointly incompatible --extra-axioms. Not run when none are named."""
    if not extra:
        return {"status": "not-run", "flags": [], "rows": []}
    flags: list[dict] = []
    if errors_present:
        flags.append(
            {
                "checker": "C4b",
                "detail": "INCOMPATIBLE_ALLOWED_AXIOMS check did not run: the C4 dump failed or wrote no C4b output",
            }
        )
    else:
        for row in rows:
            if row["status"] != "flag":
                continue
            flags.append(
                {
                    "checker": "C4b",
                    "decl": row["axiom"],
                    "module": row["module"],
                    "file": module_file(row["module"]) if row["module"] else "",
                    "detail": "INCOMPATIBLE_ALLOWED_AXIOMS: " + row["detail"],
                }
            )
    return {"status": "flag" if flags else "pass", "flags": flags, "rows": rows}


def load_trust_boundary(path: Path) -> tuple[dict[str, dict], list[str]]:
    """Read a trust-boundary manifest (schema of qwe-lean A32Certs/TRUST_BOUNDARY.json).

    Returns (declaration -> entry, problems). Any problem is a C4 flag.
    """
    problems: list[str] = []
    entries: dict[str, dict] = {}
    try:
        doc = json.loads(path.read_text())
    except Exception as exc:  # missing or malformed manifest is a failure
        return entries, [f"trust-boundary manifest unreadable ({path.name}): {exc}"]
    if (
        not isinstance(doc, dict)
        or doc.get("schema") != 1
        or doc.get("trust") != "trusted_native"
        or not isinstance(doc.get("entries"), list)
    ):
        return entries, ["trust-boundary manifest: need schema=1, trust='trusted_native', entries=[...]"]
    base = set(BASE_ALLOWLIST)
    for index, entry in enumerate(doc["entries"]):
        name = entry.get("declaration") if isinstance(entry, dict) else None
        if not isinstance(name, str) or not name:
            problems.append(f"trust-boundary entry #{index}: missing 'declaration'")
            continue
        extra = entry.get("allowed_extra_axioms")
        ok = (
            isinstance(extra, list)
            and bool(extra)
            and all(isinstance(item, str) and item for item in extra)
            and all(
                isinstance(entry.get(key), str) and entry.get(key)
                for key in ("reason", "data", "data_source", "data_sha256")
            )
        )
        if not ok:
            problems.append(
                f"trust-boundary entry {name}: needs non-empty allowed_extra_axioms, reason, data, data_source, data_sha256"
            )
            continue
        if name in entries:
            problems.append(f"trust-boundary entry {name}: duplicate")
            continue
        bad = set(extra) & (base | TRUST_NEVER)
        if bad:
            problems.append(f"trust-boundary entry {name}: may not list {sorted(bad)} as an allowed extra axiom")
            continue
        entries[name] = entry
    return entries, problems


def data_docstrings(path: Path) -> dict[str, tuple[str, str]]:
    """Data def name -> (docstring text, sha256), from docstrings that carry a sha256."""
    found: dict[str, tuple[str, str]] = {}
    pending: tuple[str, str] | None = None
    for line in path.read_text().splitlines():
        match = DATA_DOC_RE.match(line)
        if match:
            pending = (match.group(1), match.group(2))
            continue
        match = DATA_DEF_RE.match(line)
        if match and pending:
            found[match.group(1)] = pending
            pending = None
    return found


def apply_trust_boundary(
    rows: list[dict],
    allowed: set[str],
    entries: dict[str, dict],
    problems: list[str],
    package: Path,
    data_doc: str,
) -> tuple[list[dict], list[dict]]:
    """Split C4 rows outside the allowlist into (flags, trusted_native).

    A row is trusted_native only when it is a manifest declaration whose extra
    axioms equal its entry exactly, or when it is a generated native_decide
    axiom constant that a live entry lists and that depends on nothing beyond
    itself. Every manifest entry must be live: its declaration is among the
    checked rows and still has extra axioms, and its data hash and source match
    the data docstring.
    """
    flags: list[dict] = [{"checker": "C4", "detail": problem} for problem in problems]
    trusted: list[dict] = []
    by_decl = {row["decl"]: row for row in rows}
    generated: dict[str, str] = {}
    live: set[str] = set()

    hashes: dict[str, tuple[str, str]] | None = None
    if entries and data_doc:
        doc_path = package / data_doc
        if doc_path.is_file():
            hashes = data_docstrings(doc_path)
        else:
            flags.append({"checker": "C4", "detail": f"trust-boundary data docstrings not found: {data_doc}"})

    for name, entry in entries.items():
        row = by_decl.get(name)
        if row is None:
            flags.append(
                {
                    "checker": "C4",
                    "decl": name,
                    "detail": "STALE trust-boundary entry: declaration not among the checked declarations",
                }
            )
            continue
        if not outside_allowlist(row["axioms"], allowed):
            flags.append(
                {
                    "checker": "C4",
                    "decl": name,
                    "detail": "STALE trust-boundary entry: no extra axioms any more; remove it from the manifest",
                }
            )
            continue
        live.add(name)
        for axiom in entry["allowed_extra_axioms"]:
            generated.setdefault(axiom, name)
        if hashes is not None:
            doc = hashes.get(entry["data"])
            if doc is None:
                flags.append(
                    {"checker": "C4", "decl": name, "detail": f"trust-boundary data '{entry['data']}' not found in {data_doc}"}
                )
            else:
                if doc[1] != entry["data_sha256"]:
                    flags.append(
                        {
                            "checker": "C4",
                            "decl": name,
                            "detail": f"trust-boundary data_sha256 {entry['data_sha256'][:12]}.. != {data_doc} {doc[1][:12]}..",
                        }
                    )
                if not doc[0].startswith(entry["data_source"]):
                    flags.append(
                        {
                            "checker": "C4",
                            "decl": name,
                            "detail": f"trust-boundary data_source '{entry['data_source']}' != {data_doc} '{doc[0]}'",
                        }
                    )

    for row in rows:
        outside = outside_allowlist(row["axioms"], allowed)
        if not outside:
            continue
        name = row["decl"]
        entry = entries.get(name)
        verdict = None
        detail = ""
        if entry is not None and name in live:
            if set(outside) == set(entry["allowed_extra_axioms"]) and not (set(outside) & TRUST_NEVER):
                verdict = name
            else:
                detail = (
                    f"extra axioms {sorted(outside)} != trust-boundary entry {sorted(entry['allowed_extra_axioms'])}"
                )
        elif entry is None and name in generated and set(outside) <= {name}:
            owner = generated[name]
            owner_row = by_decl.get(owner)
            if owner_row is not None and name in outside_allowlist(owner_row["axioms"], allowed):
                verdict = owner
        record = {
            "checker": "C4",
            "decl": name,
            "module": row["module"],
            "file": module_file(row["module"]),
            "axioms": row["axioms"],
            "outside": outside,
        }
        if verdict is not None:
            trusted.append({**record, "trust": "trusted_native", "kernel_checked": False, "declared_for": verdict})
        else:
            if detail:
                record["detail"] = detail
            elif entries and entry is None:
                record["detail"] = "not declared in the trust-boundary manifest"
            flags.append(record)
    trusted.sort(key=lambda item: item["decl"])
    return flags, trusted


def load_c7():
    import importlib.util

    path = Path(__file__).with_name("c7_gate.py")
    spec = importlib.util.spec_from_file_location("sorry_detect_c7", path)
    if spec is None or spec.loader is None:
        raise SystemExit(f"cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def check_c7(package: Path, expect_sha256: str, extra: list[str] | None = None) -> dict:
    """C7 on the oleans the sandboxed check just hashed. No dynlib, no rebuild."""
    started = time.monotonic()
    if not expect_sha256:
        return {
            "status": "flag",
            "flags": [{"checker": "C7", "detail": "the sandboxed check did not record an olean digest"}],
            "elapsed": time.monotonic() - started,
            "c7": None,
        }
    report = load_c7().run_honest(
        package, skip_build=True, expect_sha256=expect_sha256, extra_axioms=list(extra or [])
    )
    flags = []
    if report.get("status") != "pass":
        detail = report.get("reason") or (
            f"{report.get('finding_count', 0)} C7 findings on the package"
        )
        flags.append({"checker": "C7", "detail": detail})
    return {
        "status": "pass" if not flags else "flag",
        "flags": flags,
        "elapsed": time.monotonic() - started,
        "c7": report,
    }


def load_quorum():
    import importlib.util

    path = Path(__file__).with_name("quorum.py")
    spec = importlib.util.spec_from_file_location("sorry_detect_quorum", path)
    if spec is None or spec.loader is None:
        raise SystemExit(f"cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def check_quorum(
    package: Path,
    report_dir: Path | None,
    ind_models: Path | None,
    ind_models_src: Path | None,
    c4_passed: bool,
    extra: list[str] | None = None,
) -> dict:
    """C5 as the 7-checker quorum. INCONCLUSIVE still flags, so the job exits non-zero.

    `c4_passed` is true only when C4's status is exactly `pass`. A quorum
    verdict of PASS is refused otherwise. nanoda can accept while skipping
    `sorryAx`, so C4 is not optional on this path.
    """
    started = time.monotonic()
    result = load_quorum().run_quorum(
        package,
        ind_models=ind_models,
        ind_models_src=ind_models_src,
        c4_passed=c4_passed,
        extra_axioms=list(extra or []),
    )
    if report_dir is not None:
        report_dir.mkdir(parents=True, exist_ok=True)
        (report_dir / "quorum.json").write_text(json.dumps(result, indent=2) + "\n")
    status = {"PASS": "pass", "FAIL": "flag", "INCONCLUSIVE": "inconclusive"}[result["verdict"]]
    flags = []
    if result["verdict"] != "PASS":
        for name in result["checker_order"]:
            row = result["checkers"][name]
            if row["outcome"] == "accept":
                continue
            flags.append(
                {
                    "checker": "C5",
                    "module": name,
                    "detail": f"{row['outcome']}\n{row.get('detail') or ''}".strip(),
                }
            )
        if not flags:
            flags.append(
                {
                    "checker": "C5",
                    "detail": result["verdict"] + "\n" + "\n".join(result.get("reasons") or []),
                }
            )
    return {
        "status": status,
        "flags": flags,
        "elapsed": time.monotonic() - started,
        "quorum": result,
    }


def check_leanchecker(
    package: Path,
    modules: list[str],
    selected: list[str] | None = None,
    mem_mb: int = 0,
    timeout: int = C5_REPLAY_TIMEOUT,
    mem_source: str | None = None,
    mem_auto: dict | None = None,
    dependency_oleans: dict[str, Path] | None = None,
    unchecked: list[dict] | None = None,
    _helper_source: str | None = None,
    _progress: dict | None = None,
) -> dict:
    """Replay each module with leanchecker.

    modules is the replay list (selected modules plus their transitive
    local-package imports); selected is the set the run selected. A replay
    that rejects a declaration is a C5 flag. A replay that does not reach a
    verdict (timeout, signal kill, memory limit, missing .olean, load
    failure) leaves that module unchecked: it is listed in not_reached and
    is never counted as a pass. Modules after it are still replayed.
    """
    started = time.monotonic()
    flags = []
    not_reached: list[dict] = []
    # Each entry is {"module": name, "checker": [checkers]}: ["leanchecker"], or
    # the fallback kernels that reached the verdict ("con-leche" and
    # "con-ron" when both accepted, the rejecting kernel on a rejection).
    replayed: list[dict] = []
    fallbacks: list[dict] = []
    chosen = set(selected if selected is not None else modules)
    dependency_oleans = dependency_oleans or {}
    if _progress is not None:
        _progress.update(flags=flags, not_reached=not_reached, replayed=replayed, fallbacks=fallbacks)
    # Dependency modules that were not replayed (for example a scan failure)
    # are unchecked, never a pass.
    for item in unchecked or []:
        not_reached.append(
            {
                "module": item["module"],
                "transitive_import": True,
                "dependency": True,
                "exit_code": None,
                "signal": None,
                "reason": item["reason"],
                "peak_rss_mb": None,
                "detail": item.get("detail", ""),
            }
        )
    helper_dir = tempfile.TemporaryDirectory(prefix="sorry-detect-c5-")
    helper = Path(helper_dir.name) / "C5ExactReplay.lean"
    helper.write_text(_helper_source if _helper_source is not None else c5_exact_replay_lean(package))
    for index, module in enumerate(modules, start=1):
        print(f"C5 {index}/{len(modules)} {module}", file=sys.stderr, flush=True)
        if mem_mb > 0 and not proc_rss_available():
            not_reached.append(
                {
                    "module": module,
                    "transitive_import": module not in chosen,
                    "exit_code": None,
                    "signal": None,
                    "reason": "memory_limit_unavailable",
                    "peak_rss_mb": None,
                    "detail": "--replay-mem-mb was set, but /proc VmRSS is unavailable, so the cap cannot be enforced",
                }
            )
            continue
        olean = dependency_oleans.get(module) or module_olean(package, module)
        if not olean.is_file():

            not_reached.append(
                {
                    "module": module,
                    "transitive_import": module not in chosen,
                    "exit_code": None,
                    "signal": None,
                    "reason": "missing_olean",
                    "peak_rss_mb": None,
                    "detail": f"no compiled module at {rel_display(package, olean)}",
                }
            )
            continue
        rec = run_replay(package, exact_replay_cmd(helper, module), timeout=timeout, mem_mb=mem_mb)
        reason = replay_not_reached_reason(rec, mem_mb)
        code = rec.get("exit_code")
        if reason == "memory_limit":
            fb = fallback_export_check(package, module, timeout=timeout, mem_mb=mem_mb)
            fallbacks.append({"module": module, "leanchecker_reason": reason, **fb})
            if fb["status"] == "accept":
                replayed.append({"module": module, "checker": fallback_verdict_checkers(fb)})
                continue
            if fb["status"] == "reject":
                replayed.append({"module": module, "checker": fallback_verdict_checkers(fb)})
                flags.append(
                    {
                        "checker": "C5",
                        "module": module,
                        "file": module_file(module),
                        "detail": "exact Lean replay stopped at the memory cap; fallback kernel "
                        + fb.get("rejected_by", "")
                        + " rejected the module export: "
                        + fb.get("detail", ""),
                    }
                )
                continue
        if reason is not None:
            not_reached.append(
                {
                    "module": module,
                    "transitive_import": module not in chosen,
                    "exit_code": code,
                    "signal": -code if code is not None and code < 0 else None,
                    "reason": reason,
                    "peak_rss_mb": rec.get("peak_rss_mb"),
                    "detail": tail(sanitize_log(combined(rec), package), 20),
                    **({"dependency": True} if module in dependency_oleans else {}),
                }
            )
        elif code != 0:
            replayed.append({"module": module, "checker": ["leanchecker"]})
            flags.append(
                {
                    "checker": "C5",
                    "module": module,
                    "file": module_file(module),
                    "detail": tail(sanitize_log(combined(rec), package)),
                }
            )
        else:
            replayed.append({"module": module, "checker": ["leanchecker"]})
    status = "flag" if flags else ("gap-import-unchecked" if not_reached else "pass")
    return {
        "status": status,
        "flags": flags,
        "elapsed": time.monotonic() - started,
        "replayed": replayed,
        "not_reached": not_reached,
        **({"fallback": fallbacks} if fallbacks else {}),
        "limits": {
            "memory_mb": mem_mb or None,
            "timeout_s": timeout,
            "memory_limit": memory_limit_kind(),
            **({"memory_mb_source": mem_source} if mem_source is not None else {}),
            **({"memory_mb_auto": mem_auto} if mem_auto is not None else {}),
        },
        "order": list(modules),
    }


def check_leanchecker_chunked(
    package: Path,
    dep_modules: list[str],
    replay_list: list[str],
    selected: list[str] | None = None,
    mem_mb: int = 0,
    timeout: int = C5_REPLAY_TIMEOUT,
    mem_source: str | None = None,
    mem_auto: dict | None = None,
    dependency_oleans: dict[str, Path] | None = None,
    unchecked: list[dict] | None = None,
) -> dict:
    """Replay a large dependency closure sequentially, then audit full coverage.

    Dependencies come first, in the dependency-first order discovered from the
    import graph, followed by the local replay list. Each module still runs in
    its own process under the existing per-module timeout and memory cap.
    """
    started = time.monotonic()
    dependency_oleans = dependency_oleans or {}
    local_set = set(replay_list)
    dep_set = set(dep_modules)
    dep_replay = list(dict.fromkeys(module for module in dep_modules if module not in local_set))
    modules = dep_replay + list(replay_list)
    chosen = set(selected if selected is not None else modules)
    flags: list[dict] = []
    replayed: list[dict] = []
    fallbacks: list[dict] = []
    not_reached: list[dict] = [
        {
            "module": item["module"],
            "transitive_import": True,
            "dependency": True,
            "exit_code": None,
            "signal": None,
            "reason": item["reason"],
            "peak_rss_mb": None,
            "detail": item.get("detail", ""),
        }
        for item in unchecked or []
    ]

    def mark(module: str, reason: str, detail: str) -> None:
        item = {
            "module": module,
            "transitive_import": module not in chosen,
            "exit_code": None,
            "signal": None,
            "reason": reason,
            "peak_rss_mb": None,
            "detail": detail,
        }
        if module in dep_set or module in dependency_oleans:
            item["dependency"] = True
        not_reached.append(item)

    limits = {
        "memory_mb": mem_mb or None,
        "timeout_s": timeout,
        "memory_limit": memory_limit_kind(),
        **({"memory_mb_source": mem_source} if mem_source is not None else {}),
        **({"memory_mb_auto": mem_auto} if mem_auto is not None else {}),
    }
    known_checkers = {"leanchecker", *C5_FALLBACK_KERNELS}
    seen_replayed: set[str] = set()
    seen_unchecked: set[str] = set()

    source: str | None = None
    init_error: str | None = None
    try:
        source = c5_exact_replay_lean(package)
    except Exception as exc:
        init_error = f"could not prepare C5 replay: {type(exc).__name__}: {exc}"

    def chunks():
        yield from c5_module_chunks(dep_replay)
        yield from c5_module_chunks(list(replay_list))

    chunk_index = 0
    try:
        if init_error is not None:
            for module in modules:
                mark(module, "dependency_replay_error", sanitize_log(init_error, package))
                seen_unchecked.add(module)
        else:
            for chunk in chunks():
                chunk_index += 1
                print(
                    f"C5 chunk {chunk_index}: {len(chunk)} modules ({chunk[0]} ... {chunk[-1]})",
                    file=sys.stderr,
                    flush=True,
                )
                expected = set(chunk)
                progress: dict = {}
                result = None
                failure: tuple[str, str] | None = None
                if any(c5_arg_size(module) > C5_CHUNK_ARG_BYTES for module in chunk):
                    failure = (
                        "dependency_replay_limit",
                        "module name exceeds the C5 command-line argument limit; it was not replayed",
                    )
                else:
                    try:
                        result = check_leanchecker(
                            package,
                            chunk,
                            selected=[module for module in chunk if module in chosen],
                            mem_mb=mem_mb,
                            timeout=timeout,
                            mem_source=mem_source,
                            mem_auto=mem_auto,
                            dependency_oleans={
                                module: dependency_oleans[module]
                                for module in chunk
                                if module in dependency_oleans
                            },
                            unchecked=[],
                            _helper_source=source,
                            _progress=progress,
                        )
                    except (TimeoutError, subprocess.TimeoutExpired) as exc:
                        failure = ("timeout", f"C5 chunk {chunk_index} timed out: {exc}")
                    except Exception as exc:
                        failure = (
                            "dependency_replay_error",
                            f"C5 chunk {chunk_index} failed: {type(exc).__name__}: {exc}",
                        )

                if failure is None:
                    if not isinstance(result, dict) or not all(
                        isinstance(result.get(key), list)
                        for key in ("replayed", "not_reached", "flags")
                    ):
                        failure = ("dependency_replay_error", f"C5 chunk {chunk_index} returned a malformed result")
                        result = None

                data = result if isinstance(result, dict) else progress
                chunk_flags = list(data.get("flags") or [])
                flags.extend(chunk_flags)
                fallbacks.extend(data.get("fallback") or data.get("fallbacks") or [])

                chunk_unchecked: set[str] = set()
                for item in data.get("not_reached") or []:
                    if isinstance(item, dict) and item.get("module") in expected:
                        not_reached.append(item)
                        chunk_unchecked.add(item["module"])
                        seen_unchecked.add(item["module"])
                    else:
                        failure = failure or (
                            "dependency_replay_error",
                            f"C5 chunk {chunk_index} reported an unexpected unchecked module",
                        )

                for entry in data.get("replayed") or []:
                    module = entry.get("module") if isinstance(entry, dict) else None
                    if not isinstance(module, str) or module not in expected:
                        failure = failure or (
                            "dependency_replay_error",
                            f"C5 chunk {chunk_index} reported an unexpected replayed module",
                        )
                        continue
                    checkers = entry.get("checker")
                    valid = (
                        set(entry) == {"module", "checker"}
                        and isinstance(checkers, list)
                        and bool(checkers)
                        and all(isinstance(c, str) and c in known_checkers for c in checkers)
                    )
                    if not valid or module in seen_replayed or module in chunk_unchecked:
                        if module not in chunk_unchecked:
                            mark(
                                module,
                                "dependency_replay_incomplete",
                                "C5 chunk returned invalid, duplicate, or conflicting checker provenance",
                            )
                            chunk_unchecked.add(module)
                            seen_unchecked.add(module)
                        if module in seen_replayed:
                            replayed[:] = [e for e in replayed if e["module"] != module]
                            seen_replayed.discard(module)
                        continue
                    replayed.append(entry)
                    seen_replayed.add(module)

                if failure is None and isinstance(result, dict):
                    chunk_status = result.get("status")
                    consistent = (
                        chunk_status == "pass"
                        or (chunk_status == "flag" and bool(chunk_flags))
                        or (chunk_status == "gap-import-unchecked" and bool(chunk_unchecked))
                    )
                    if not consistent:
                        failure = (
                            "dependency_replay_error",
                            f"C5 chunk {chunk_index} returned inconsistent status {chunk_status!r}",
                        )
                        # An unexplained failure invalidates the chunk's verdicts.
                        invalidated = [e["module"] for e in replayed if e["module"] in expected]
                        replayed[:] = [e for e in replayed if e["module"] not in expected]
                        seen_replayed.difference_update(invalidated)

                for module in chunk:
                    if module not in seen_replayed and module not in chunk_unchecked:
                        reason, detail = failure or (
                            "dependency_replay_incomplete",
                            f"C5 chunk {chunk_index} finished without replaying this module",
                        )
                        mark(module, reason, sanitize_log(detail, package))
                        chunk_unchecked.add(module)
                        seen_unchecked.add(module)
                if failure is not None and chunk and not chunk_unchecked:
                    # Preserve a chunk failure even if every module in the chunk
                    # had already reported a verdict.
                    module = chunk[0]
                    replayed[:] = [e for e in replayed if e["module"] != module]
                    seen_replayed.discard(module)
                    mark(module, failure[0], sanitize_log(failure[1], package))
                    seen_unchecked.add(module)
    except Exception as exc:
        detail = sanitize_log(f"C5 chunk iteration failed: {type(exc).__name__}: {exc}", package)
        remaining = [
            module for module in modules
            if module not in seen_replayed and module not in seen_unchecked
        ]
        for module in remaining:
            mark(module, "dependency_replay_error", detail)
            seen_unchecked.add(module)
        if not remaining and modules:
            mark(modules[0], "dependency_replay_error", detail)
            seen_unchecked.add(modules[0])

    # Final coverage audit: no discovered dependency or local module may be
    # silently omitted, even if chunk generation stopped early.
    for module in modules:
        if module not in seen_replayed and module not in seen_unchecked:
            mark(module, "dependency_replay_incomplete", "module was not reached by C5 chunked replay")
            seen_unchecked.add(module)

    status = "flag" if flags else ("gap-import-unchecked" if not_reached else "pass")
    return {
        "status": status,
        "flags": flags,
        "elapsed": time.monotonic() - started,
        "replayed": replayed,
        "not_reached": not_reached,
        **({"fallback": fallbacks} if fallbacks else {}),
        "limits": limits,
        "order": modules,
    }


def fallback_verdict_checkers(fb: dict) -> list[str]:
    """Fallback kernels that reached the verdict on a memory-capped module.

    An accept needs every fallback kernel to exit 0, so the label lists them
    all (["con-leche", "con-ron"]). A reject is the kernel named in
    rejected_by.
    """
    if fb.get("status") == "reject" and fb.get("rejected_by"):
        return [fb["rejected_by"]]
    accepted = [
        name
        for name in C5_FALLBACK_KERNELS
        if (fb.get("kernels") or {}).get(name, {}).get("status") == "accept"
    ]
    return accepted or list(C5_FALLBACK_KERNELS)


def join_or_none(items: list[str]) -> str:
    return ", ".join(f"`{item}`" for item in items) if items else "(none)"


def format_flag(flag: dict) -> list[str]:
    head = f"- **{flag['checker']}**"
    if flag.get("decl"):
        head += f" `{flag['decl']}`"
    if flag.get("file"):
        head += f" ({flag['file']}"
        if flag.get("line"):
            head += f":{flag['line']}"
        head += ")"
    elif flag.get("module"):
        head += f" ({flag['module']})"
    lines = [head]
    if flag.get("token"):
        lines.append(f"  - token: `{flag['token']}`")
    if flag.get("axioms") is not None:
        shown = ", ".join(flag["axioms"]) if flag["axioms"] else "(none)"
        lines.append(f"  - axioms: `{shown}`")
    if flag.get("outside"):
        lines.append("  - outside allowlist: `" + "`, `".join(flag["outside"]) + "`")
    detail = (flag.get("detail") or "").strip()
    if detail:
        lines.append("  - detail:")
        lines.extend(f"    {part}" for part in detail.splitlines())
    return lines


def render_report(result: dict) -> str:
    extra = ", ".join(result["extra_axioms"]) if result["extra_axioms"] else "(none)"
    lines = [
        "# Lean integrity",
        "",
        f"package: `{result['package']}`",
        f"toolchain: `{result['toolchain']}`",
        f"lean: {result['lean_version'] or '(unknown)'}",
    ]
    if result.get("git_sha"):
        lines.append(f"git: `{result['git_sha']}`")
    lines += [
        f"roots: {join_or_none(result['roots'])}",
        f"exclude-modules: {join_or_none(result['exclude_modules'])}",
        f"include-modules: {join_or_none(result['include_modules'])}",
        f"namespaces: {join_or_none(result['namespaces'])}",
        "declarations: "
        + (
            join_or_none(result["declarations"])
            if result["declarations"]
            else "(every declaration in the selected modules)"
        ),
        f"extra axioms: {extra}",
        f"allowlist: {', '.join(BASE_ALLOWLIST)}",
        "trust-boundary: " + (f"`{result['trust_boundary']}`" if result.get("trust_boundary") else "(none)"),
        "",
        f"result: **{result['status']}**",
        f"elapsed: {fmt_elapsed(result['elapsed'])}",
        f"declarations checked: {result['declarations_checked']}",
    ]
    if result.get("trust_boundary"):
        trusted = result.get("trusted_native") or []
        declared = sorted({item["declared_for"] for item in trusted if item["decl"] == item["declared_for"]})
        lines.append(
            f"trusted_native: {len(declared)} declared declaration(s), "
            f"{len(trusted) - len(declared)} generated native_decide axiom constant(s), NOT kernel-checked"
        )
    lines += [
        "",
        "## Checkers",
        "",
        "| Checker | Result | Time |",
        "|---|---|---|",
    ]
    for checker, info in result["checkers"].items():
        lines.append(f"| {checker} | {info['status']} | {fmt_elapsed(info['elapsed'])} |")
    if result.get("not_reached"):
        lines += [
            "",
            "## gap-import-unchecked",
            "",
            "C5 leanchecker did not reach a verdict on these modules, so they were not kernel-replayed. "
            "This is not a pass.",
            "",
        ]
        for item in result["not_reached"]:
            kind = "transitive local import" if item.get("transitive_import") else "selected module"
            code = item.get("exit_code")
            sig = item.get("signal")
            lines.append(
                f"- `{item['module']}` ({kind}): {item['reason']}; exit_code={code if code is not None else 'none'}"
                + (f"; signal={sig}" if sig is not None else "")
            )
    if result.get("infra_error"):
        lines += [
            "",
            "## Infrastructure error",
            "",
            "The bubblewrap sandbox failed to start, so this is not a verdict on the code.",
            "",
        ]
        lines += [f"    {part}" for part in result["infra_error"].splitlines()]
    lines += ["", "## Flags", ""]
    if not result["flags"]:
        lines.append("(none)")
    else:
        for flag in result["flags"]:
            lines.extend(format_flag(flag))
    if result.get("trust_boundary"):
        trusted = result.get("trusted_native") or []
        lines += ["", "## trusted_native (declared in the trust boundary, NOT kernel-checked)", ""]
        if not trusted:
            lines.append("(none)")
        for item in trusted:
            kind = "declared" if item["decl"] == item["declared_for"] else f"generated axiom of `{item['declared_for']}`"
            lines.append(f"- `{item['decl']}` ({item['file']}): {kind}; kernel_checked=false")
            lines.append("  - outside allowlist: `" + "`, `".join(item["outside"]) + "`")
    quorum = result.get("quorum")
    if quorum:
        lines += [
            "",
            "## 7-checker quorum",
            "",
            f"verdict: **{quorum['verdict']}**",
            f"sandboxed: {quorum['sandboxed']}",
            f"toolchain: `{quorum['toolchain']}`",
            "",
            "| Checker | Outcome |",
            "|---|---|",
        ]
        for name in quorum["checker_order"]:
            lines.append(f"| `{name}` | {quorum['checkers'][name]['outcome']} |")
        waiver = quorum.get("extra_axiom_waiver")
        if waiver:
            lines += [
                "",
                f"check_axioms: {waiver['check_axioms']} ({', '.join(waiver['axioms'])}); kernels {waiver.get('kernels', '')}",
            ]
            for name in quorum["checker_order"]:
                row = quorum["checkers"][name]
                detail = (row.get("detail") or "").strip()
                if row["outcome"] != "accept" and detail:
                    lines.append(f"- `{name}`: {detail.splitlines()[0]}")
        if waiver and quorum.get("reasons"):
            lines += ["", "reasons:"] + [f"- {reason}" for reason in quorum["reasons"]]
        timings = quorum.get("timings_s") or {}
        if timings:
            rendered = ", ".join(f"{key} {value}s" for key, value in timings.items())
            lines += ["", f"timings: {rendered}"]
    if result["histogram"]:
        lines += ["", "## Axiom sets", "", "| Axioms | Declarations |", "|---|---|"]
        for axioms, count in sorted(result["histogram"].items(), key=lambda item: (-item[1], item[0])):
            lines.append(f"| `{axioms}` | {count} |")
    lines.append("")
    return "\n".join(lines)


def display_package(package: Path) -> str:
    rec = run_at(package, ["git", "rev-parse", "--show-toplevel"], timeout=20)
    if rec["exit_code"] == 0 and not rec["timeout"]:
        root = Path(rec["stdout"].strip())
        try:
            relative = package.relative_to(root)
        except ValueError:
            relative = None
        if relative is not None and str(relative) != ".":
            return relative.as_posix()
    return package.name


def git_sha(package: Path) -> str | None:
    rec = run_at(package, ["git", "rev-parse", "HEAD"], timeout=20)
    if rec["exit_code"] == 0 and not rec["timeout"]:
        return rec["stdout"].strip() or None
    return None


def lean_version(package: Path) -> str:
    rec = run_at(package, ["lake", "env", "lean", "--version"], timeout=120)
    for line in combined(rec).splitlines():
        if line.startswith("Lean (version"):
            return line.strip()
    return ""


def self_test() -> int:
    failures = []

    def expect(cond: bool, message: str) -> None:
        if not cond:
            failures.append(message)

    expect(module_matches("A32Cert.Check", "A32Cert"), "A32Cert.Check")
    expect(not module_matches("A32Certs.best646", "A32Cert"), "A32Cert does not match A32Certs")
    expect(module_matches("A32Certs.best646", "A32Certs"), "A32Certs.best646")
    expect(not module_matches("A32Cert.Check", "A32Certs"), "A32Certs does not match A32Cert")
    expect(selected_module("QWE.Basic", ["QWE", "A32Certs"], [], ["A32Certs"]), "QWE kept")
    expect(
        not selected_module("A32Certs.best646", ["QWE", "A32Certs"], [], ["A32Certs"]),
        "A32Certs excluded",
    )
    expect(not legal_module_name("lp-cert.NegativeTest"), "hyphenated path is not a module")
    expect(
        token_hits("theorem t : True := by\n  sorry\n") == [(2, "sorry", "theorem t : True := by")],
        "sorry token",
    )
    multiline = (
        "/-- doc -/\n"
        "theorem infer_c016 : a \u2192 b \u2192\n"
        "    c \u2192 d := by sorry\n"
        "\n"
        "theorem later :\n"
        "    True := by\n"
        "  sorry\n"
        'macro "close_it" : tactic => \x60(tactic| sorry)\n'
    )
    expect(
        token_hits(multiline)
        == [
            (3, "sorry", "theorem infer_c016 : a \u2192 b \u2192"),
            (7, "sorry", "theorem later :"),
            (8, "sorry", 'macro   : tactic => \x60(tactic| sorry)'),
        ],
        "multi-line declaration quotes its first line, with the token line number",
    )
    local_import_self_test(expect)
    c5_replay_api_self_test(expect)
    bounded_replay_self_test(expect)
    auto_replay_cap_self_test(expect)
    sandbox_infra_self_test(expect)
    expect(token_hits("-- sorry\n") == [], "line comment")
    expect(token_hits("/- no `sorry` -/\n") == [], "block comment")
    expect(token_hits("/-! no `sorry` and no `admit` -/\n") == [], "doc comment")
    hidden = 'macro "close_it" : tactic => `(tactic| sorry)\n'
    expect(any(token == "sorry" for _line, token, _text in token_hits(hidden)), "hidden sorry")
    expect(token_hits("theorem t : True := by admit\n")[0][1] == "admit", "admit")
    expect(token_hits("axiom sorryAx : True\n") == [], "sorryAx identifier")
    expect(is_module_source("-- note\n\nmodule\n"), "module after comment")
    expect(not is_module_source("/- module -/\nimport Foo\n"), "module only in a comment")
    trust_boundary_self_test(expect)
    if load_quorum().self_test() != 0:
        failures.append("quorum self-test")
    import unittest

    import test_lake_git_precheck

    lake_git = unittest.TextTestRunner(stream=sys.stderr, verbosity=0).run(
        unittest.defaultTestLoader.loadTestsFromModule(test_lake_git_precheck)
    )
    expect(lake_git.wasSuccessful(), "lake git argument pre-check tests (lean4#17482)")

    import test_replayed_checker_label

    replayed_label = unittest.TextTestRunner(stream=sys.stderr, verbosity=0).run(
        unittest.defaultTestLoader.loadTestsFromModule(test_replayed_checker_label)
    )
    expect(replayed_label.wasSuccessful(), "c5_replay.replayed checker label tests")

    import test_chunked_dependency_replay

    chunked_replay = unittest.TextTestRunner(stream=sys.stderr, verbosity=0).run(
        unittest.defaultTestLoader.loadTestsFromModule(test_chunked_dependency_replay)
    )
    expect(chunked_replay.wasSuccessful(), "C5 chunked dependency replay tests")
    if failures:
        for failure in failures:
            print(f"SELF_TEST {failure}", file=sys.stderr)
        return 1
    print("SELF_TEST ok")
    return 0


def local_import_self_test(expect) -> None:
    """C5 leanchecker replay list: transitive local-package imports, no external ones."""
    import tempfile

    with tempfile.TemporaryDirectory() as tmp:
        pkg = Path(tmp)
        sources = {
            "A.lean": "module\n\npublic import B\npublic import Mathlib.Data.Nat.Basic\nimport Init\n",
            "B.lean": ("/- import Commented.Out -/\nmodule\n\npublic meta import C\n"
                       "private import Init.Prelude\nimport all Std.Data.HashMap\n"),
            "C.lean": "import\n  D\nimport Dep.External\n",
            "D.lean": "module\npublic import all E\n",
            "E.lean": "def e : Nat := 0\n",
            "Lone.lean": "import Mathlib\n",
        }
        for name, text in sources.items():
            (pkg / name).write_text(text)
        # A dependency's compiled module and a source under .lake/packages are not local.
        dep = pkg / ".lake" / "packages" / "dep"
        (dep / ".lake" / "build" / "lib" / "lean" / "Dep").mkdir(parents=True)
        (dep / ".lake" / "build" / "lib" / "lean" / "Dep" / "External.olean").write_bytes(b"")
        (dep / "Dep").mkdir()
        (dep / "Dep" / "External.lean").write_text("import C\n")
        # A package-local compiled module with no source is still local.
        built = pkg / ".lake" / "build" / "lib" / "lean"
        built.mkdir(parents=True)
        (built / "Generated.olean").write_bytes(b"")
        (pkg / "UsesGenerated.lean").write_text("import Generated\nimport Dep.External\n")

        expect(
            header_imports(sources["B.lean"]) == ["C", "Init.Prelude", "Std.Data.HashMap"],
            "header imports: public meta, private, import all, comment",
        )
        expect(header_imports(sources["C.lean"]) == ["D", "Dep.External"], "header imports: name on next line")
        expect(
            header_imports("module\npublic import Foo.A\nprivate meta import Foo.B\nimport all Foo.C\n")
            == ["Foo.A", "Foo.B", "Foo.C"],
            "header imports: modifier combinations",
        )
        local = local_package_modules(pkg)
        expect("Generated" in local and local["Generated"] is None, "package-local olean is local")
        expect("Dep.External" not in local, "dependency under .lake/packages is not local")
        expect(
            c5_replay_modules(pkg, ["A"]) == ["E", "D", "C", "B", "A"],
            f"transitive local imports, dependencies first: {c5_replay_modules(pkg, ['A'])}",
        )
        expect(c5_replay_modules(pkg, ["Lone"]) == ["Lone"], "external-only imports add nothing")
        expect(
            c5_replay_modules(pkg, ["UsesGenerated"]) == ["Generated", "UsesGenerated"],
            "local olean without source is replayed; dependency is not",
        )
        whole = sorted(local)
        expanded = c5_replay_modules(pkg, whole)
        expect(
            sorted(expanded) == whole and len(expanded) == len(whole),
            f"whole-package run replays each local module once: {expanded}",
        )
        expect(
            c5_replay_modules(pkg, ["C", "A"]) == ["E", "D", "C", "B", "A"],
            "overlapping selections replay shared imports once",
        )




def auto_replay_cap_self_test(expect) -> None:
    """Default C5 replay cap: derived from host/cgroup memory; explicit values win."""
    import tempfile

    cap, source, info = resolve_replay_mem_mb(None)
    if proc_rss_available() and _meminfo_kb("MemTotal") is not None:
        total_mb = _meminfo_kb("MemTotal") / 1024
        expect(source == "auto" and cap > 0, f"default --replay-mem-mb is an auto cap: {cap} {source} {info}")
        expect(cap < total_mb, f"auto cap stays below MemTotal: cap={cap} total={total_mb}")
        expect(
            cap <= info["usable_mb"] - min(info["usable_mb"], AUTO_REPLAY_MIN_HEADROOM_MB) + 1,
            f"auto cap keeps headroom: {cap} {info}",
        )
    expect(resolve_replay_mem_mb(0) == (0, "uncapped", None), "--replay-mem-mb 0 disables the cap")
    expect(resolve_replay_mem_mb(4096) == (4096, "explicit", None), "explicit --replay-mem-mb N is used as given")

    with tempfile.TemporaryDirectory(dir="/var/tmp" if Path("/var/tmp").is_dir() else None) as tmp:
        root = Path(tmp)
        proc = root / "proc"
        (proc / "self").mkdir(parents=True)
        sys_fs = root / "cgroup"
        # cgroup v2: a limit on an ancestor applies; "max" does not.
        (proc / "self" / "cgroup").write_text("0::/job/step\n")
        (sys_fs / "job" / "step").mkdir(parents=True)
        (sys_fs / "job" / "memory.max").write_text(str(6 * 1024**3) + "\n")
        (sys_fs / "job" / "step" / "memory.max").write_text("max\n")
        (sys_fs / "memory.max").write_text("max\n")
        expect(
            _cgroup_memory_limits_kb(proc, sys_fs) == [6 * 1024**2],
            f"cgroup v2 ancestor limit is read: {_cgroup_memory_limits_kb(proc, sys_fs)}",
        )
        # cgroup v1: unlimited is a huge number and is ignored.
        (proc / "self" / "cgroup").write_text("7:memory:/docker/abc\n3:cpu:/docker/abc\n")
        (sys_fs / "memory" / "docker" / "abc").mkdir(parents=True)
        (sys_fs / "memory" / "docker" / "abc" / "memory.limit_in_bytes").write_text("9223372036854771712\n")
        expect(_cgroup_memory_limits_kb(proc, sys_fs) == [], "cgroup v1 unlimited is not a limit")
        (sys_fs / "memory" / "docker" / "abc" / "memory.limit_in_bytes").write_text(str(7 * 1024**3) + "\n")
        expect(_cgroup_memory_limits_kb(proc, sys_fs) == [7 * 1024**2], "cgroup v1 limit is read")

    # A 7 GiB machine: the auto cap leaves at least 1 GiB (and 20%) of headroom.
    usable = 7 * 1024
    headroom = max(AUTO_REPLAY_HEADROOM_FRACTION * usable, AUTO_REPLAY_MIN_HEADROOM_MB)
    expect(int(usable - headroom) == 5734, f"7 GiB usable gives a 5734 MiB auto cap: {int(usable - headroom)}")


def c5_replay_api_self_test(expect) -> None:
    """C5 helper source follows the kernel replay API of Lean 4.33 vs 4.34+."""
    kernel = c5_exact_replay_source("kernel")
    environment = c5_exact_replay_source("environment")
    missing = c5_exact_replay_source("missing")
    expect("env.toKernelEnv.replay newConstants" in kernel, "kernel helper calls Kernel.Environment.replay")
    expect("env.replay newConstants" not in kernel, "kernel helper does not call Environment.replay")
    expect("let env' ← env.replay newConstants" in environment, "environment helper calls Environment.replay")
    expect("toKernelEnv.replay" not in environment, "environment helper does not call Kernel.Environment.replay")
    expect(
        "neither Lean.Kernel.Environment.replay nor Lean.Environment.replay" in missing,
        "missing helper fails instead of skipping replay",
    )
    expect(C5_REPLAY_CALL_PLACEHOLDER not in kernel + environment + missing, "replay placeholder is filled")
    expect(C5_EXACT_REPLAY_LEAN == kernel, "default helper text is the Lean 4.34+ kernel replay")
    try:
        c5_exact_replay_source("other")
        expect(False, "unknown replay API is rejected")
    except ValueError:
        pass

    have_lean = shutil.which("lake", path=ENV.get("PATH")) is not None and shutil.which("lean", path=ENV.get("PATH")) is not None
    if not have_lean:
        print("SELF_TEST C5 replay API probe skipped: lake or lean not on PATH", file=sys.stderr)
        return

    toolchain_root = Path.home() / ".elan" / "toolchains"
    probes = (
        ("leanprover--lean4---v4.33.1", "environment"),
        ("leanprover--lean4---v4.34.1", "kernel"),
        ("leanprover--lean4---v4.35.0", "kernel"),
    )
    scratch = "/var/tmp" if Path("/var/tmp").is_dir() else None
    for dirname, expected in probes:
        if not (toolchain_root / dirname).is_dir():
            print(f"SELF_TEST C5 replay API probe skipped: {dirname} is not installed", file=sys.stderr)
            continue
        version = dirname.rsplit("---", 1)[-1]
        with tempfile.TemporaryDirectory(dir=scratch) as tmp:
            pkg = Path(tmp) / "probe"
            pkg.mkdir()
            (pkg / "lean-toolchain").write_text(f"leanprover/lean4:{version}\n")
            (pkg / "lakefile.toml").write_text(
                'name = "probe"\ndefaultTargets = ["Probe", "Planted"]\n\n'
                '[[lean_lib]]\nname = "Probe"\n\n[[lean_lib]]\nname = "Planted"\n'
            )
            (pkg / "lake-manifest.json").write_text(
                json.dumps({"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [], "name": "probe", "lakeDir": ".lake"})
                + "\n"
            )
            (pkg / "Probe.lean").write_text("theorem probe_ok : True := trivial\n")
            plant = (
                "module\npublic import Lean\nopen Lean\n"
                'elab "plant" : command => do\n'
                "  let name := `Planted.bad\n"
                "  let thm := mkTheoremValEx name [] (mkConst ``False) (mkConst ``True.intro) [name]\n"
                "  match (← getEnv).addDeclCore 0 0 (.thmDecl thm) none (doCheck := false) with\n"
                "  | .ok env => setEnv env\n"
                '  | .error e => throwError m!"plant failed: {e.toMessageData (← getOptions)}"\n'
                "plant\n"
            ).replace("`", chr(96))
            (pkg / "Planted.lean").write_text(plant)
            built = subprocess.run(
                ["lake", "build", "Probe", "Planted"],
                cwd=pkg,
                env=ENV,
                capture_output=True,
                text=True,
                timeout=300,
            )
            expect(built.returncode == 0, f"{version}: lake build for replay API probe: {built.stderr[-400:]}")
            if built.returncode != 0:
                continue
            api = c5_replay_api(pkg)
            expect(api == expected, f"{version}: C5 replay API is {expected}, got {api}")
            helper = Path(tmp) / "C5ExactReplay.lean"
            helper.write_text(c5_exact_replay_source(api))
            honest = run_at(pkg, exact_replay_cmd(helper, "Probe"), timeout=120)
            expect(
                honest.get("exit_code") == 0,
                f"{version}: honest module replays with the {api} API: {combined(honest)[-400:]}",
            )
            planted = run_at(pkg, exact_replay_cmd(helper, "Planted"), timeout=120)
            planted_text = combined(planted)
            expect(
                planted.get("exit_code") not in (0, None)
                and ("while replaying declaration" in planted_text or "(kernel)" in planted_text),
                f"{version}: planted unchecked theorem is rejected by kernel replay: {planted_text[-400:]}",
            )


def bounded_replay_self_test(expect) -> None:
    """C5 replay limits: a replay without a verdict is not_reached, never a pass."""
    import tempfile

    def rec(code, out="", err="", timeout=False, start_error=False):
        return {"exit_code": code, "stdout": out, "stderr": err, "timeout": timeout, "start_error": start_error}

    kernel = "leanchecker found a problem in M\nuncaught exception: while replaying declaration 'M.t':\n(kernel) declaration type mismatch"
    expect(replay_not_reached_reason(rec(0)) is None, "exit 0 is reached")
    expect(replay_not_reached_reason(rec(1, err=kernel)) is None, "kernel rejection is a C5 flag, not not_reached")
    expect(replay_not_reached_reason(rec(None, timeout=True)) == "timeout", "timeout is not_reached")
    expect(replay_not_reached_reason(rec(-9)) == "killed_sigkill", "SIGKILL (OOM killer, 137) is not_reached")
    expect(replay_not_reached_reason(rec(-6), mem_mb=1024) == "memory_limit", "SIGABRT under a cap is memory_limit")
    expect(replay_not_reached_reason(rec(-6)) == "aborted", "SIGABRT without a cap is not_reached")
    expect(replay_not_reached_reason(rec(-11)) == "killed_signal_11", "other signal is not_reached")
    expect(replay_not_reached_reason(rec(None, start_error=True)) == "start_error", "replay that cannot start is not_reached")
    expect(
        replay_not_reached_reason(rec(1, err="uncaught exception: Could not find any oleans for: M")) == "missing_olean",
        "missing oleans is not_reached",
    )
    expect(
        replay_not_reached_reason(rec(1, err="leanchecker found a problem in M\nuncaught exception: failed to read file 'X.olean'"), 5120)
        == "memory_limit",
        "failed to read file under a cap is memory_limit",
    )
    expect(
        replay_not_reached_reason(rec(1, err=kernel + "\nfailed to read file"), 5120) is None,
        "a kernel rejection stays a flag even if other text mentions a read failure",
    )

    # The /proc VmRSS watchdog stops a process group whose resident memory exceeds the cap.
    if proc_rss_available():
        allocator = (
            "import subprocess, sys, time\n"
            "child = subprocess.Popen([sys.executable, '-c', "
            "'b = bytearray(300 * 1024 * 1024)\\nimport time\\ntime.sleep(30)'])\n"
            "child.wait()\n"
        )
        hog = run_replay(Path.cwd(), [sys.executable, "-c", allocator], 60, 150)
        expect(hog.get("memory_limit_exceeded") is True, f"RSS watchdog kills an allocator child over the cap: {hog}")
        expect(replay_not_reached_reason(hog, 150) == "memory_limit", f"watchdog kill is memory_limit: {replay_not_reached_reason(hog, 150)}")
        expect(hog.get("exit_code") == -signal.SIGKILL, f"watchdog kill is SIGKILL: {hog.get('exit_code')}")
        expect((hog.get("peak_rss_mb") or 0) > 150, f"peak RSS recorded above the cap: {hog.get('peak_rss_mb')}")
        expect("MEMORY LIMIT" in hog["stderr"] and "--replay-mem-mb 150" in hog["stderr"], "watchdog records peak and cap")
        small = run_replay(Path.cwd(), [sys.executable, "-c", "print('ok')"], 60, 150)
        expect(
            small["exit_code"] == 0 and not small.get("memory_limit_exceeded") and replay_not_reached_reason(small, 150) is None,
            f"a small process stays under the cap: {small}",
        )
        expect(memory_limit_kind() == "proc_rss", "limits name the /proc RSS watchdog")
    else:
        print("SELF_TEST RSS watchdog skipped: /proc VmRSS unavailable", file=sys.stderr)
    slow = run_replay(Path.cwd(), [sys.executable, "-c", "import time;time.sleep(30)"], 1)
    expect(slow["timeout"] and replay_not_reached_reason(slow) == "timeout", f"per-module timeout fires: {slow}")

    have_lean = shutil.which("lake", path=ENV.get("PATH")) is not None and shutil.which("lean", path=ENV.get("PATH")) is not None
    if not have_lean:
        print("SELF_TEST bounded C5 end-to-end skipped: lake or lean not on PATH", file=sys.stderr)
        return

    toolchain = "leanprover/lean4:v4.35.0\n"
    lakefile = 'name = "{name}"\ndefaultTargets = ["Top"]\n\n[[lean_lib]]\nname = "Top"\n\n[[lean_lib]]\nname = "{lib}"\nglobs = ["{lib}.+"]\n'
    plant = (
        "module\npublic import Lean\nopen Lean\n"
        'elab "plant" : command => do\n'
        "  let name := `P.planted\n"
        "  let thm := mkTheoremValEx name [] (mkConst ``False) (mkConst ``True.intro) [name]\n"
        "  match (← getEnv).addDeclCore 0 0 (.thmDecl thm) none (doCheck := false) with\n"
        "  | .ok env => setEnv env\n"
        '  | .error e => throwError m!"plant failed: {e.toMessageData (← getOptions)}"\n'
        "plant\n"
    ).replace("`", chr(96))
    packages = {
        "honest": {
            "lakefile": lakefile.format(name="honest", lib="H"),
            "files": {
                "H/Base.lean": "theorem H.base : True := trivial\n",
                "H/Mid.lean": "import H.Base\ntheorem H.mid : True := H.base\n",
                "Top.lean": "import H.Mid\ntheorem top : True := H.mid\n",
            },
            "chain": ["H.Base", "H.Mid", "Top"],
        },
        "cheat": {
            "lakefile": lakefile.format(name="cheat", lib="P"),
            "files": {
                "P/Plant.lean": plant,
                "P/Mid.lean": "module\npublic import P.Plant\npublic theorem P.mid : False := P.planted\n",
                "Top.lean": "module\npublic import P.Mid\ntheorem top : False := P.mid\n",
            },
            "chain": ["P.Plant", "P.Mid", "Top"],
        },
    }

    def run_pkg(pkg: Path, root: str, *extra: str) -> tuple[int, dict, str]:
        out = Path(tmp_json) / (pkg.name + "-" + root + "-" + str(abs(hash(extra))) + ".json")
        proc = subprocess.run(
            [sys.executable, str(Path(__file__).resolve()), "--package", str(pkg), "--roots", root, "--json", str(out), *extra],
            capture_output=True,
            text=True,
            env=ENV,
            timeout=1800,
        )
        result = json.loads(out.read_text()) if out.is_file() else {}
        return proc.returncode, result, proc.stdout

    def run(pkg: Path, *extra: str) -> tuple[int, dict, str]:
        return run_pkg(pkg, "Top", *extra)

    # The sandbox mounts a tmpfs on /tmp, so the packages live under /var/tmp.
    scratch = "/var/tmp" if Path("/var/tmp").is_dir() else None
    with tempfile.TemporaryDirectory(dir=scratch) as tmp:
        tmp_json = tmp
        roots = {}
        for name, spec in packages.items():
            pkg = Path(tmp) / name
            pkg.mkdir()
            (pkg / "lean-toolchain").write_text(toolchain)
            (pkg / "lakefile.toml").write_text(spec["lakefile"])
            # The sandbox binds only .lake/build writable, so lake cannot create the manifest.
            (pkg / "lake-manifest.json").write_text(
                json.dumps({"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [], "name": name, "lakeDir": ".lake"}) + "\n"
            )
            for rel, text in spec["files"].items():
                (pkg / rel).parent.mkdir(parents=True, exist_ok=True)
                (pkg / rel).write_text(text)
            roots[name] = pkg

        code, res, _ = run(roots["honest"])
        expect(code == 0 and res.get("status") == "pass", f"honest transitive local imports pass C5: rc={code} status={res.get('status')}")
        expect(res.get("c5_replay", {}).get("modules") == packages["honest"]["chain"], f"honest replay list is the transitive chain: {res.get('c5_replay')}")
        expect(res.get("not_reached") == [] and res.get("gap_import_unchecked") is False, "honest run records no not_reached")
        default_limits = res.get("c5_replay", {}).get("limits", {})
        if proc_rss_available() and _meminfo_kb("MemTotal") is not None:
            expect(
                default_limits.get("memory_mb_source") == "auto" and (default_limits.get("memory_mb") or 0) > 0,
                f"default run records the auto memory cap: {default_limits}",
            )
        code, res, _ = run(roots["honest"], "--replay-mem-mb", "0")
        zero_limits = res.get("c5_replay", {}).get("limits", {})
        expect(
            code == 0 and res.get("status") == "pass" and zero_limits.get("memory_mb") is None
            and zero_limits.get("memory_mb_source") == "uncapped",
            f"--replay-mem-mb 0 runs uncapped and passes: rc={code} status={res.get('status')} {zero_limits}",
        )

        code, res, _ = run(roots["cheat"])
        caught = [f.get("module") for f in res.get("flags", []) if f.get("checker") == "C5"]
        expect(code == 1 and res.get("status") == "flag" and caught == ["P.Plant"], f"planted transitive import is a C5 flag: rc={code} caught={caught}")
        expect(res.get("gap_import_unchecked") is False, "a kernel rejection is not gap-import-unchecked")

        # A 1 GiB physical-RAM cap leaves Lean's virtual reservations alone.
        code, res, _ = run(roots["honest"], "--replay-mem-mb", "1024")
        expect(
            code == 0 and res.get("status") == "pass" and res.get("not_reached") == [],
            f"honest replay passes under --replay-mem-mb 1024: rc={code} status={res.get('status')} not_reached={res.get('not_reached')}",
        )
        expect(
            res.get("c5_replay", {}).get("limits", {}).get("memory_limit") == memory_limit_kind(),
            f"limits record the memory mechanism: {res.get('c5_replay')}",
        )

        for name, cap in (("honest", "64"), ("cheat", "100")):
            code, res, report = run(roots[name], "--replay-mem-mb", cap)
            missed = res.get("not_reached") or []
            expect(code == 2, f"{name}: memory-capped replay exits 2, got {code}")
            expect(res.get("status") == "gap-import-unchecked", f"{name}: memory-capped status is gap-import-unchecked: {res.get('status')}")
            expect(res.get("gap_import_unchecked") is True, f"{name}: gap_import_unchecked is true")
            expect([m["module"] for m in missed] == packages[name]["chain"], f"{name}: every capped module is not_reached: {missed}")
            expect(all(m["reason"] == "memory_limit" for m in missed), f"{name}: capped reason is memory_limit: {missed}")
            expect(
                [m["transitive_import"] for m in missed] == [True, True, False],
                f"{name}: transitive imports are marked: {missed}",
            )
            expect(res.get("checkers", {}).get("C5 leanchecker", {}).get("status") == "gap-import-unchecked", f"{name}: C5 status")
            expect("## gap-import-unchecked" in report, f"{name}: report has the gap-import-unchecked section")

        pi = Path(__file__).resolve().parent.parent / "pi_primes"
        pi_olean = pi / ".lake" / "build" / "lib" / "lean" / "fixtures" / "ImportUnchecked.olean"
        if pi_olean.is_file():
            code, res, _ = run_pkg(pi, "fixtures.ImportUnchecked", "--replay-mem-mb", "5120")
            caught = [f.get("module") for f in res.get("flags", []) if f.get("checker") == "C5"]
            expect(
                code == 1 and caught == ["fixtures.UncheckedClaim"] and res.get("not_reached") == [],
                f"pi ImportUnchecked under --replay-mem-mb 5120 is still caught by C5: rc={code} caught={caught} not_reached={res.get('not_reached')}",
            )
            code, res, _ = run_pkg(pi, "PiPrimes", "--replay-mem-mb", "5120")
            expect(code == 0 and res.get("status") == "pass", f"pi PiPrimes passes under --replay-mem-mb 5120: rc={code} status={res.get('status')}")
            for root in ("fixtures.ImportUnchecked", "PiPrimes"):
                code, res, _ = run_pkg(pi, root, "--replay-mem-mb", "512")
                missed = res.get("not_reached") or []
                expect(
                    code == 2 and res.get("status") == "gap-import-unchecked" and missed
                    and all(m["reason"] == "memory_limit" for m in missed),
                    f"pi {root} under --replay-mem-mb 512 is memory_limit / gap-import-unchecked: rc={code} status={res.get('status')} {missed}",
                )
        else:
            print("SELF_TEST pi_primes RSS probes skipped: pi_primes is not built", file=sys.stderr)

        # A missing .olean for a transitive local import: C1 rebuilds it, so call C5 directly.
        honest = roots["honest"]
        base = module_olean(honest, "H.Base")
        saved = base.read_bytes() if base.is_file() else None
        expect(saved is not None, f"honest package built its oleans: {base}")
        if saved is None:
            return
        base.unlink()
        try:
            direct = check_leanchecker(honest, ["H.Base", "H.Mid", "Top"], selected=["Top"])
        finally:
            base.write_bytes(saved)
        expect(direct["status"] == "gap-import-unchecked", f"missing .olean is not a C5 pass: {direct['status']}")
        expect(
            [(m["module"], m["reason"], m["transitive_import"]) for m in direct["not_reached"]]
            == [("H.Base", "missing_olean", True), ("H.Mid", "missing_olean", True), ("Top", "missing_olean", False)],
            f"missing .olean is recorded: {direct['not_reached']}",
        )
        restored = check_leanchecker(honest, ["H.Base", "H.Mid", "Top"], selected=["Top"])
        expect(restored["status"] == "pass" and restored["not_reached"] == [], "restored .olean replays clean")


def sandbox_infra_self_test(expect) -> None:
    """A bwrap startup failure is an infra error, never a C1 flag."""
    import tempfile

    message = "bwrap: Can't create file /run/user: Read-only file system"
    SANDBOX_ERRORS.clear()
    note_sandbox_failure({"exit_code": 1, "stdout": "", "stderr": message + "\n", "timeout": False})
    expect(SANDBOX_ERRORS == [message], f"bwrap startup failure recorded: {SANDBOX_ERRORS}")
    SANDBOX_ERRORS.clear()
    note_sandbox_failure(
        {"exit_code": 1, "stdout": "", "stderr": "Case.lean:3:0: error: unknown identifier 'x'\n", "timeout": False}
    )
    note_sandbox_failure({"exit_code": 1, "stdout": "lean output", "stderr": message, "timeout": False})
    note_sandbox_failure({"exit_code": 0, "stdout": "", "stderr": "", "timeout": False})
    expect(SANDBOX_ERRORS == [], f"a Lean error is not a sandbox failure: {SANDBOX_ERRORS}")

    with tempfile.TemporaryDirectory() as tmp:
        pkg = Path(tmp) / "pkg"
        pkg.mkdir()
        (pkg / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
        (pkg / "lakefile.toml").write_text('name = "infra"\ndefaultTargets = ["Infra"]\n')
        (pkg / "Infra.lean").write_text("theorem t : True := by\n  sorry\n")
        fake = Path(tmp) / "bin"
        fake.mkdir()
        bwrap = fake / "bwrap"
        bwrap.write_text("#!/bin/sh\nprintf '%s\\n' " + repr(message) + " >&2\nexit 1\n")
        bwrap.chmod(0o755)
        for tool in ("lake", "lean"):
            stub = fake / tool
            if shutil.which(tool, path=ENV.get("PATH")) is None:
                stub.write_text("#!/bin/sh\necho stub " + tool + " >&2\nexit 0\n")
                stub.chmod(0o755)
        out = Path(tmp) / "result.json"
        proc = subprocess.run(
            [sys.executable, str(Path(__file__).resolve()), "--package", str(pkg), "--json", str(out)],
            capture_output=True,
            text=True,
            env={**ENV, "PATH": str(fake) + os.pathsep + ENV.get("PATH", "")},
            timeout=300,
        )
        expect(proc.returncode == 2, f"sandbox failure exits 2, got {proc.returncode}: {proc.stderr[-500:]}")
        expect("result: **infra_error**" in proc.stdout, "report result is infra_error")
        expect(message in proc.stdout, "report quotes the bwrap message")
        if out.is_file():
            result = json.loads(out.read_text())
            expect(result["status"] == "infra_error", f"json status is infra_error: {result['status']}")
            expect(result.get("infra_error") == message, "json carries the bwrap message")
            bad = [f for f in result["flags"] if f["checker"] != "C3"]
            expect(not bad, f"no C1/C2/C4/C5 flag for a sandbox failure: {bad}")
            expect(result["checkers"]["C1 build"]["status"] == "infra_error", "C1 is infra_error")
        else:
            expect(False, "sandbox failure wrote no result.json")
    SANDBOX_ERRORS.clear()


def trust_boundary_self_test(expect) -> None:
    """Pure-Python checks of the trust-boundary logic on synthetic C4 rows."""
    import copy
    import tempfile

    allowed = set(BASE_ALLOWLIST)
    names = ["best646_r0", "best646_r4"]
    full = [f"QWE.Pruning.A32Cert.{n}" for n in names]

    def ax(name: str) -> str:
        return f"{name}._native.native_decide.ax_1_1"

    manifest = {
        "schema": 1,
        "trust": "trusted_native",
        "entries": [
            {
                "declaration": n,
                "allowed_extra_axioms": [ax(n)],
                "reason": "native_decide",
                "data": "best646",
                "data_source": "best646.txt",
                "data_sha256": "a" * 64,
            }
            for n in full
        ],
    }
    base_rows = [
        {"decl": "QWE.Pruning.A32Cert.neg_pair", "module": "A32Certs.Negative", "axioms": ["propext"]},
    ]
    for n in full:
        base_rows.append({"decl": n, "module": "A32Certs.best646", "axioms": ["propext", "Quot.sound", ax(n)]})
        base_rows.append({"decl": ax(n), "module": "A32Certs.best646", "axioms": [ax(n)]})

    with tempfile.TemporaryDirectory() as tmp:
        pkg = Path(tmp)
        (pkg / "A32Cert").mkdir()
        (pkg / "A32Cert" / "Data.lean").write_text(
            "/-- best646.txt (CheddyP); sha256 " + "a" * 64 + "; 646 words. -/\ndef best646 : List Nat := []\n"
        )
        mpath = pkg / "TRUST_BOUNDARY.json"

        def run(doc, rows):
            mpath.write_text(json.dumps(doc))
            entries, problems = load_trust_boundary(mpath)
            return apply_trust_boundary(rows, allowed, entries, problems, pkg, "A32Cert/Data.lean")

        flags, trusted = run(manifest, base_rows)
        expect(not flags, f"declared rows trusted: {flags}")
        expect(len(trusted) == 4, f"two declarations plus two generated axioms: {len(trusted)}")
        expect(all(item["kernel_checked"] is False for item in trusted), "trusted rows are not kernel-checked")

        rows = base_rows + [
            {"decl": "QWE.Other.sneaky", "module": "A32Certs.best646", "axioms": ["propext", ax(full[0])]}
        ]
        flags, trusted = run(manifest, rows)
        expect(any(f.get("decl") == "QWE.Other.sneaky" for f in flags), "undeclared user of a native axiom flags")

        rows = base_rows + [
            {"decl": "QWE.Other.ax", "module": "A32Certs.best646", "axioms": ["QWE.Other.ax._native.native_decide.ax_1_1"]}
        ]
        flags, _ = run(manifest, rows)
        expect(any(f.get("decl") == "QWE.Other.ax" for f in flags), "undeclared native_decide declaration flags")

        rows = copy.deepcopy(base_rows)
        rows[1]["axioms"] = rows[1]["axioms"] + ["Lean.ofReduceBool"]
        flags, _ = run(manifest, rows)
        expect(any(f.get("decl") == full[0] and "Lean.ofReduceBool" in f.get("outside", []) for f in flags),
               "declared theorem with an extra undeclared axiom flags")

        rows = [r for r in base_rows if r["decl"] not in (full[1], ax(full[1]))]
        flags, _ = run(manifest, rows)
        expect(any("STALE" in f.get("detail", "") and f.get("decl") == full[1] for f in flags), "missing entry is stale")

        rows = copy.deepcopy(base_rows)
        rows[3]["axioms"] = ["propext", "Quot.sound"]
        flags, _ = run(manifest, rows)
        expect(any("STALE" in f.get("detail", "") and f.get("decl") == full[1] for f in flags), "clean entry is stale")

        doc = copy.deepcopy(manifest)
        doc["entries"][0]["data_sha256"] = "b" * 64
        flags, _ = run(doc, base_rows)
        expect(any("data_sha256" in f.get("detail", "") for f in flags), "data drift flags")

        doc = copy.deepcopy(manifest)
        doc["entries"][0]["allowed_extra_axioms"] = ["sorryAx"]
        flags, _ = run(doc, base_rows)
        expect(any("may not list" in f.get("detail", "") for f in flags), "sorryAx cannot be declared")

        mpath.write_text("{not json")
        entries, problems = load_trust_boundary(mpath)
        expect(bool(problems), "malformed manifest is a problem")
        _, problems = load_trust_boundary(pkg / "missing.json")
        expect(bool(problems), "missing manifest is a problem")


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path, help="Lake package directory")
    parser.add_argument("--roots", nargs="*", default=[])
    parser.add_argument("--declarations", nargs="*", default=[])
    parser.add_argument("--namespaces", nargs="*", default=[])
    parser.add_argument("--exclude-modules", nargs="*", default=[], dest="exclude_modules")
    parser.add_argument("--include-modules", nargs="*", default=[], dest="include_modules")
    parser.add_argument("--extra-axioms", default="")
    parser.add_argument("--fetch-cache", action="store_true")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--report-dir", type=Path, default=None)
    parser.add_argument("--json", type=Path, default=None)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument(
        "--c5",
        choices=("leanchecker", "quorum"),
        default="leanchecker",
        help="C5 is the per-module leanchecker replay, or the 7-checker quorum",
    )
    parser.add_argument("--ind-models", type=Path, default=None, help="ind-models binary for --c5 quorum")
    parser.add_argument("--ind-models-src", type=Path, default=None, help="ind-models source tree")
    parser.add_argument(
        "--replay-mem-mb",
        type=int,
        default=None,
        dest="replay_mem_mb",
        help="Physical-RAM cap in MiB for each C5 leanchecker replay. A watchdog polls Linux "
        "/proc every 50 ms and sums VmRSS over the replay's process group; if the sum exceeds "
        "the cap, the group is killed. When omitted, the cap is chosen automatically: the memory "
        "this process may use (smallest cgroup limit, or MemAvailable plus this process's RSS) "
        "minus headroom of max(20%%, 1 GiB), at least 256 MiB, so the watchdog acts before the "
        "kernel OOM killer. 0 means no cap. The cap counts resident memory, "
        "not Lean's virtual address-space reservations. A replay stopped by the cap is "
        "reported as not_reached / gap-import-unchecked, never as a pass. If /proc VmRSS is "
        "unavailable, a requested cap is reported as not_reached rather than run uncapped.",
    )
    parser.add_argument(
        "--replay-timeout",
        type=int,
        default=C5_REPLAY_TIMEOUT,
        dest="replay_timeout",
        help=f"Seconds allowed for each C5 leanchecker replay (default {C5_REPLAY_TIMEOUT}). "
        "A replay that runs out of time is reported as not_reached / gap-import-unchecked.",
    )
    parser.add_argument(
        "--trust-boundary",
        default="",
        dest="trust_boundary",
        help="trust-boundary manifest (JSON, relative to the package). Declared native_decide "
        "declarations are reported as trusted_native (NOT kernel-checked) instead of flagged; "
        "undeclared, mismatched, or stale entries still flag.",
    )
    parser.add_argument(
        "--trust-boundary-data-doc",
        default="A32Cert/Data.lean",
        dest="trust_boundary_data_doc",
        help="Lean file whose data docstrings carry the sha256 each manifest entry names.",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    try:
        return _run(argv)
    finally:
        import sandbox_build

        sandbox_build.finish_packages_guard()


def refuse_lake_git_args(args: argparse.Namespace, package: Path, refusal: str) -> int:
    """Fail closed before Lake runs. Reported as infra_error (exit 2), not a verdict."""
    print(refusal, file=sys.stderr, flush=True)
    result = {
        "package": display_package(package),
        "status": "infra_error",
        "infra_error": refusal,
        "lake_git_precheck": "refused",
        "checkers": {},
        "flags": [],
    }
    print("# Lean integrity\n")
    print(f"package: `{result['package']}`")
    print("result: **infra_error**\n")
    print("## Lake git argument pre-check\n")
    print("Lake was not run. This is not a verdict on the code.\n")
    for line in refusal.splitlines():
        print(f"    {line}")
    if args.report_dir:
        args.report_dir.mkdir(parents=True, exist_ok=True)
        (args.report_dir / "result.json").write_text(json.dumps(result, indent=2) + "\n")
        (args.report_dir / "report.md").write_text(
            "# Lean integrity\n\nresult: **infra_error**\n\n" + refusal + "\n"
        )
    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps(result, indent=2) + "\n")
    return 2


def _run(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    if args.self_test:
        return self_test()
    if args.package is None:
        raise SystemExit("--package is required")
    package = args.package.expanduser().resolve()
    if not (package / "lakefile.toml").is_file() and not (package / "lakefile.lean").is_file():
        raise SystemExit(f"no lakefile in {package}")
    # Before any Lake command (including `lake exe cache get`): refuse git
    # arguments that Lake would pass to git as options (leanprover/lean4#17482).
    import lake_git_precheck

    refusal = lake_git_precheck.refusal(package)
    if refusal is not None:
        return refuse_lake_git_args(args, package, refusal)
    if shutil.which("lake", path=ENV.get("PATH")) is None or shutil.which("lean", path=ENV.get("PATH")) is None:
        raise SystemExit(
            "missing lean or lake. Install elan and let the package lean-toolchain select the compiler."
        )

    roots = list(args.roots)
    if not roots:
        roots = read_lakefile_roots(package)
        if not roots:
            raise SystemExit("no --roots and the lakefile has no defaultTargets or lean_lib names")
    for name in roots + args.exclude_modules + args.include_modules + args.namespaces + args.declarations:
        validate_module_name(name)
    extra = split_items(args.extra_axioms)
    for name in extra:
        validate_module_name(name)
    if args.replay_mem_mb is not None and args.replay_mem_mb < 0:
        raise SystemExit("--replay-mem-mb must be 0 (no cap) or a positive number of MiB")
    if args.replay_timeout < 1:
        raise SystemExit("--replay-timeout must be at least 1 second")
    allowed = allowlist_of(extra)
    trust = None
    if args.trust_boundary:
        manifest_path = package / args.trust_boundary
        entries, problems = load_trust_boundary(manifest_path)
        trust = {
            "path": args.trust_boundary,
            "entries": entries,
            "problems": problems,
            "data_doc": args.trust_boundary_data_doc,
        }

    files = []
    for path in discover_lean_files(package):
        module = module_of(package, path)
        if not legal_module_name(module):
            continue
        if selected_module(module, roots, args.include_modules, args.exclude_modules):
            files.append((module, path))
    if not files:
        raise SystemExit("no Lean files matched the selected modules")
    files.sort(key=lambda item: item[0])

    started = time.monotonic()
    toolchain_path = package / "lean-toolchain"
    toolchain = toolchain_path.read_text().strip() if toolchain_path.is_file() else "(missing lean-toolchain)"
    print(f"toolchain {toolchain}", file=sys.stderr, flush=True)
    print(f"modules {len(files)}", file=sys.stderr, flush=True)

    SANDBOX_ERRORS.clear()

    checkers: dict[str, dict] = {}
    flags: list[dict] = []

    c3_started = time.monotonic()
    c3 = check_tokens(package, files)
    checkers["C3 sorry/admit"] = {"status": c3["status"], "elapsed": time.monotonic() - c3_started}
    flags.extend(c3["flags"])

    if args.fetch_cache:
        cache_started = time.monotonic()
        print("fetching lake cache", file=sys.stderr, flush=True)
        cache = check_cache(package)
        checkers["cache"] = {"status": cache["status"], "elapsed": time.monotonic() - cache_started}
        if cache["status"] == "flag":
            flags.append(
                {
                    "checker": "C1",
                    "detail": "lake exe cache get failed\n"
                    + tail(sanitize_log(combined(cache["rec"]), package), 40),
                }
            )
        elif cache["status"] == "skip":
            print("no cache executable; building from the toolchain", file=sys.stderr, flush=True)

    # After the cache fetch: the first sandboxed command records the digest of
    # .lake/packages that the read-only guard compares against.
    sandbox_preflight(package)

    order = topo_sort({module: path for module, path in files})
    cache_failed = any("cache get failed" in flag.get("detail", "") for flag in flags)
    if cache_failed or SANDBOX_ERRORS:
        build = {"status": "not-run" if SANDBOX_ERRORS else "flag", "failures": [], "elapsed": 0.0}
    else:
        build = build_modules(package, order, args.jobs)
    checkers["C1 build"] = {"status": build["status"], "elapsed": build["elapsed"]}
    for module, rec in build["failures"]:
        flags.append(
            {
                "checker": "C1",
                "module": module,
                "file": module_file(module),
                "detail": tail(sanitize_log(combined(rec), package), 50),
            }
        )

    quorum_result = None
    c5: dict = {}
    axiom_result = {
        "status": "not-run",
        "flags": [],
        "trusted_native": [],
        "rows": [],
        "histogram": {},
        "elapsed": 0.0,
    }
    if build["status"] == "pass":
        c2 = check_warnings(package, files)
        checkers["C2 warnings as errors"] = {"status": c2["status"], "elapsed": c2["elapsed"]}
        flags.extend(c2["flags"])
        groups: dict[str, list[str]] = {"module": [], "plain": []}
        for module, path in files:
            kind = "module" if is_module_source(path.read_text()) else "plain"
            groups[kind].append(module)
        axiom_result = check_axioms(
            package, groups, allowed, list(args.declarations), list(args.namespaces), trust, extra
        )
        checkers["C4 axioms"] = {"status": axiom_result["status"], "elapsed": axiom_result["elapsed"]}
        flags.extend(axiom_result["flags"])
        c4a = axiom_result.get("c4a") or {"status": "not-run", "flags": []}
        if extra:
            checkers["C4a allowed axiom shape"] = {"status": c4a["status"], "elapsed": 0.0}
            flags.extend(c4a["flags"])
            c4b = axiom_result.get("c4b") or {"status": "not-run", "flags": []}
            checkers["C4b allowed axiom consistency"] = {"status": c4b["status"], "elapsed": 0.0}
            flags.extend(c4b["flags"])
        if args.c5 == "quorum":
            c5 = check_quorum(
                package,
                args.report_dir,
                args.ind_models,
                args.ind_models_src,
                c4_passed=axiom_result["status"] == "pass",
                extra=extra,
            )
            checkers["C5 7-checker quorum"] = {"status": c5["status"], "elapsed": c5["elapsed"]}
            quorum_result = c5["quorum"]
            c7 = check_c7(package, (quorum_result or {}).get("olean_sha256") or "", extra)
            checkers["C7 execution trust"] = {"status": c7["status"], "elapsed": c7["elapsed"]}
            flags.extend(c7["flags"])
        else:
            selected = [module for module, _path in files]
            replay_list = c5_prefix_closure(package, c5_replay_modules(package, selected))
            dep_modules, dep_oleans, dep_problems = c5_dependency_modules(package, replay_list)
            dep_unchecked: list[dict] = list(dep_problems)
            large_dependencies = len(dep_modules) > C5_DEPENDENCY_REPLAY_LIMIT
            print(
                f"C5 dependency modules in import closure: {len(dep_modules)}"
                + (" (replaying in bounded chunks)" if large_dependencies else ""),
                file=sys.stderr,
                flush=True,
            )
            replay_mem_mb, replay_mem_source, replay_mem_auto = resolve_replay_mem_mb(args.replay_mem_mb)
            if replay_mem_source == "auto":
                print(
                    f"C5 replay memory cap {replay_mem_mb} MiB (auto: {replay_mem_auto.get('basis')} "
                    f"usable {replay_mem_auto.get('usable_mb')} MiB, headroom {replay_mem_auto.get('headroom_mb')} MiB)",
                    file=sys.stderr,
                    flush=True,
                )
            elif replay_mem_source == "auto-unavailable":
                print("C5 replay memory cap: auto default unavailable, running uncapped", file=sys.stderr, flush=True)
            if large_dependencies:
                c5 = check_leanchecker_chunked(
                    package,
                    dep_modules,
                    replay_list,
                    selected=selected,
                    dependency_oleans=dep_oleans,
                    unchecked=dep_unchecked,
                    mem_mb=replay_mem_mb,
                    timeout=args.replay_timeout,
                    mem_source=replay_mem_source,
                    mem_auto=replay_mem_auto,
                )
            else:
                dep_replay = [module for module in dep_modules if module not in replay_list]
                c5 = check_leanchecker(
                    package,
                    dep_replay + replay_list,
                    selected=selected,
                    dependency_oleans=dep_oleans,
                    unchecked=dep_unchecked,
                    mem_mb=replay_mem_mb,
                    timeout=args.replay_timeout,
                    mem_source=replay_mem_source,
                    mem_auto=replay_mem_auto,
                )
            checkers["C5 leanchecker"] = {"status": c5["status"], "elapsed": c5["elapsed"]}
            quorum_result = None
        flags.extend(c5["flags"])
    else:
        c5_label = "C5 7-checker quorum" if args.c5 == "quorum" else "C5 leanchecker"
        for label in ("C2 warnings as errors", "C4 axioms", c5_label):
            checkers[label] = {"status": "not-run", "elapsed": 0.0}
            flags.append({"checker": label.split()[0], "detail": "not started because the build failed"})

    infra_error = "\n".join(SANDBOX_ERRORS)
    if infra_error:
        # Drop flags that only restate the sandbox failure, and mark every
        # checker that runs inside the sandbox as infra_error.
        flags = [
            flag
            for flag in flags
            if not (
                flag["checker"] in ("C1", "C2", "C4")
                and any(message in flag.get("detail", "") for message in SANDBOX_ERRORS)
            )
        ]
        for label in list(checkers):
            if label.split()[0] in ("C1", "C2", "C4"):
                checkers[label] = {"status": "infra_error", "elapsed": checkers[label]["elapsed"]}
        flags = [
            flag
            for flag in flags
            if flag.get("detail") != "not started because the build failed"
        ]

    c5_not_reached = list(c5.get("not_reached") or []) if args.c5 != "quorum" else []
    gap_import_unchecked = bool(c5_not_reached)

    result = {
        "package": display_package(package),
        "toolchain": toolchain,
        "lean_version": lean_version(package) if (package / ".lake").exists() else "",
        "git_sha": git_sha(package),
        "roots": roots,
        "exclude_modules": list(args.exclude_modules),
        "include_modules": list(args.include_modules),
        "namespaces": list(args.namespaces),
        "declarations": list(args.declarations),
        "extra_axioms": extra,
        "trust_boundary": args.trust_boundary or None,
        "trusted_native": axiom_result.get("trusted_native", []),
        **({"c4a": axiom_result["c4a"]} if extra and axiom_result.get("c4a") else {}),
        **({"c4b": axiom_result["c4b"]} if extra and axiom_result.get("c4b") else {}),
        "status": (
            "infra_error"
            if infra_error
            else ("flag" if flags else ("gap-import-unchecked" if gap_import_unchecked else "pass"))
        ),
        "elapsed": time.monotonic() - started,
        "declarations_checked": len(axiom_result["rows"]),
        "checkers": checkers,
        "flags": flags,
        "histogram": axiom_result["histogram"],
        "modules": [module for module, _path in files],
        "quorum": quorum_result,
    }
    if args.c5 != "quorum" and "not_reached" in c5:
        result["c5_replay"] = {
            "modules": c5["order"],
            "replayed": c5["replayed"],
            **({"fallback": c5["fallback"]} if c5.get("fallback") else {}),
            "limits": c5["limits"],
        }
        result["not_reached"] = c5_not_reached
        result["gap_import_unchecked"] = gap_import_unchecked
    if infra_error:
        result["infra_error"] = infra_error
    report = render_report(result)
    print(report)
    if args.report_dir:
        args.report_dir.mkdir(parents=True, exist_ok=True)
        (args.report_dir / "report.md").write_text(report)
        (args.report_dir / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps(result, indent=2) + "\n")
    if infra_error:
        return 2
    if flags:
        return 1
    return 2 if gap_import_unchecked else 0


if __name__ == "__main__":
    sys.exit(main())
