#!/usr/bin/env python3
"""Repo-agnostic Lean integrity checks for one Lake package.

The package's own `lean-toolchain` and `lakefile` select the compiler and the
Mathlib pin. Nothing here overrides them.

  C1  `lake build` of the selected modules
  C2  `lake env lean -DwarningAsError=true` on each selected source file
  C3  `sorry` / `admit` tokens in source, after comments and strings are removed
  C4  axiom allowlist via `collectAxioms` on every constant in the selected modules
  C5  `lake env leanchecker` on each selected module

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
import shutil
import subprocess
import sys
import time
import tomllib
from pathlib import Path

BASE_ALLOWLIST = ("propext", "Classical.choice", "Quot.sound")
TOKEN_RE = re.compile(r"(^|[^A-Za-z0-9_'])(sorry|admit)([^A-Za-z0-9_']|$)")
MODULE_NAME_RE = re.compile(
    r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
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


def run_at(cwd: Path, cmd: list[str], timeout: int) -> dict:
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


def token_hits(src: str) -> list[tuple[int, str, str]]:
    stripped = strip_comments_and_strings(src)
    hits: list[tuple[int, str, str]] = []
    for lineno, line in enumerate(stripped.splitlines(), start=1):
        for match in TOKEN_RE.finditer(line):
            hits.append((lineno, match.group(2), line.strip()[:200]))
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


def allowlist_of(extra: list[str]) -> set[str]:
    return set(BASE_ALLOWLIST) | set(extra)


def outside_allowlist(axioms: list[str], allowed: set[str]) -> list[str]:
    return [axiom for axiom in axioms if axiom not in allowed]


def render_dump(kind: str, modules: list[str], out_rel: str) -> str:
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
"""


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
                ["lake", "build", f"+{nxt}"],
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
            stdout, stderr = proc.communicate(timeout=3600)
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
                "stderr": (stderr or "") + "\nTIMEOUT after 3600s",
                "timeout": True,
            }
        del active[module]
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
        rec = run_at(
            package,
            ["lake", "env", "lean", *options, relative],
            timeout=3600,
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


def run_dump(package: Path, kind: str, modules: list[str], work: Path) -> dict:
    out_rel = f".lake/integrity/axioms-{kind}.tsv"
    dump_path = work / f"Dump-{kind}.lean"
    dump_path.write_text(render_dump(kind, modules, out_rel))
    print(f"C4 elaborating {kind} dump ({len(modules)} modules)", file=sys.stderr, flush=True)
    rec = run_at(
        package,
        ["lake", "env", "lean", dump_path.relative_to(package).as_posix()],
        timeout=7200,
    )
    tsv_path = package / out_rel
    rows: list[dict] = []
    if rec["exit_code"] == 0 and not rec["timeout"] and tsv_path.is_file():
        rows = parse_axiom_tsv(tsv_path.read_text())
    return {"rec": rec, "rows": rows, "dump": rel_display(package, dump_path)}


def module_file(module: str) -> str:
    return Path(*module.split(".")).with_suffix(".lean").as_posix()


def check_axioms(
    package: Path,
    groups: dict[str, list[str]],
    allowed: set[str],
    declarations: list[str],
    namespaces: list[str],
) -> dict:
    started = time.monotonic()
    work = package / ".lake" / "integrity"
    work.mkdir(parents=True, exist_ok=True)
    rows: list[dict] = []
    errors = []
    for kind, modules in groups.items():
        if not modules:
            continue
        result = run_dump(package, kind, modules, work)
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
        outside = outside_allowlist(row["axioms"], allowed)
        key = ", ".join(row["axioms"]) if row["axioms"] else "(none)"
        histogram[key] = histogram.get(key, 0) + 1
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
    return {
        "status": "flag" if flags else "pass",
        "flags": flags,
        "rows": rows,
        "histogram": histogram,
        "elapsed": time.monotonic() - started,
    }


def check_leanchecker(package: Path, modules: list[str]) -> dict:
    started = time.monotonic()
    flags = []
    for index, module in enumerate(modules, start=1):
        print(f"C5 {index}/{len(modules)} {module}", file=sys.stderr, flush=True)
        rec = run_at(package, ["lake", "env", "leanchecker", module], timeout=3600)
        if rec["timeout"] or rec["exit_code"] != 0:
            flags.append(
                {
                    "checker": "C5",
                    "module": module,
                    "file": module_file(module),
                    "detail": tail(sanitize_log(combined(rec), package)),
                }
            )
    return {
        "status": "flag" if flags else "pass",
        "flags": flags,
        "elapsed": time.monotonic() - started,
    }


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
        "",
        f"result: **{result['status']}**",
        f"elapsed: {fmt_elapsed(result['elapsed'])}",
        f"declarations checked: {result['declarations_checked']}",
        "",
        "## Checkers",
        "",
        "| Checker | Result | Time |",
        "|---|---|---|",
    ]
    for checker, info in result["checkers"].items():
        lines.append(f"| {checker} | {info['status']} | {fmt_elapsed(info['elapsed'])} |")
    lines += ["", "## Flags", ""]
    if not result["flags"]:
        lines.append("(none)")
    else:
        for flag in result["flags"]:
            lines.extend(format_flag(flag))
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
    expect(token_hits("theorem t : True := by\n  sorry\n") == [(2, "sorry", "sorry")], "sorry token")
    expect(token_hits("-- sorry\n") == [], "line comment")
    expect(token_hits("/- no `sorry` -/\n") == [], "block comment")
    expect(token_hits("/-! no `sorry` and no `admit` -/\n") == [], "doc comment")
    hidden = 'macro "close_it" : tactic => `(tactic| sorry)\n'
    expect(any(token == "sorry" for _line, token, _text in token_hits(hidden)), "hidden sorry")
    expect(token_hits("theorem t : True := by admit\n")[0][1] == "admit", "admit")
    expect(token_hits("axiom sorryAx : True\n") == [], "sorryAx identifier")
    expect(is_module_source("-- note\n\nmodule\n"), "module after comment")
    expect(not is_module_source("/- module -/\nimport Foo\n"), "module only in a comment")
    if failures:
        for failure in failures:
            print(f"SELF_TEST {failure}", file=sys.stderr)
        return 1
    print("SELF_TEST ok")
    return 0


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
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    if args.self_test:
        return self_test()
    if args.package is None:
        raise SystemExit("--package is required")
    package = args.package.expanduser().resolve()
    if not (package / "lakefile.toml").is_file() and not (package / "lakefile.lean").is_file():
        raise SystemExit(f"no lakefile in {package}")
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
    allowed = allowlist_of(extra)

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

    order = topo_sort({module: path for module, path in files})
    cache_failed = any("cache get failed" in flag.get("detail", "") for flag in flags)
    if cache_failed:
        build = {"status": "flag", "failures": [], "elapsed": 0.0}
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

    axiom_result = {"status": "not-run", "flags": [], "rows": [], "histogram": {}, "elapsed": 0.0}
    if build["status"] == "pass":
        c2 = check_warnings(package, files)
        checkers["C2 warnings as errors"] = {"status": c2["status"], "elapsed": c2["elapsed"]}
        flags.extend(c2["flags"])
        groups: dict[str, list[str]] = {"module": [], "plain": []}
        for module, path in files:
            kind = "module" if is_module_source(path.read_text()) else "plain"
            groups[kind].append(module)
        axiom_result = check_axioms(
            package, groups, allowed, list(args.declarations), list(args.namespaces)
        )
        checkers["C4 axioms"] = {"status": axiom_result["status"], "elapsed": axiom_result["elapsed"]}
        flags.extend(axiom_result["flags"])
        c5 = check_leanchecker(package, [module for module, _path in files])
        checkers["C5 leanchecker"] = {"status": c5["status"], "elapsed": c5["elapsed"]}
        flags.extend(c5["flags"])
    else:
        for label in ("C2 warnings as errors", "C4 axioms", "C5 leanchecker"):
            checkers[label] = {"status": "not-run", "elapsed": 0.0}
            flags.append({"checker": label.split()[0], "detail": "not started because the build failed"})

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
        "status": "flag" if flags else "pass",
        "elapsed": time.monotonic() - started,
        "declarations_checked": len(axiom_result["rows"]),
        "checkers": checkers,
        "flags": flags,
        "histogram": axiom_result["histogram"],
        "modules": [module for module, _path in files],
    }
    report = render_report(result)
    print(report)
    if args.report_dir:
        args.report_dir.mkdir(parents=True, exist_ok=True)
        (args.report_dir / "report.md").write_text(report)
        (args.report_dir / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps(result, indent=2) + "\n")
    return 1 if flags else 0


if __name__ == "__main__":
    sys.exit(main())
