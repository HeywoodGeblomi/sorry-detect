#!/usr/bin/env python3
"""C7 execution-trust gate.

The inspector is ``scripts/c7/Inspect.lean``. It is a Lean program. It is not
a text scan. It imports every discovered module with ``importModules``
(``loadExts := false``, ``plugins := #[]``), reads attributes and
``ConstantInfo`` flags, and writes findings.

Safe loading, enforced here and in the inspector source:

* the process is ``lake env lean --run`` with no ``--load-dynlib``
* nothing passes ``precompileModules`` and nothing calls ``lake build``
* the inspector never calls initializer execution or dynlib loading

Allowlisted ``extern`` and ``implemented_by`` names are exact declaration
names. The default set is whatever ``Init``, ``Lean`` (core), and ``Std``
declare, computed from those oleans. Extra names come only from this process's
arguments. A file inside the candidate package is not read.

Every ``.lean`` file under the package, and every ``.olean`` under it except
``.lake/packages``, is a module. Lakefile roots are not the file list. C4
(axioms outside ``propext``, ``Classical.choice``, ``Quot.sound``) and C7 run
on that set.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from build_state import olean_tree_sha256, same_build_state, self_test as build_state_self_test

ROOT = Path(__file__).resolve().parent.parent
INSPECT = Path(__file__).resolve().parent / "c7" / "Inspect.lean"
MODULE_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
IMPORT_RE = re.compile(
    r"(?m)^[ \t]*(?:public[ \t]+|private[ \t]+|meta[ \t]+)?import[ \t]+(?:all[ \t]+)?("
    + MODULE_RE.pattern
    + r")"
)
AXIOM_OK = {"propext", "Classical.choice", "Quot.sound"}

# What the c7lab package has to show. `kind` None means the module itself is clean.
EXPECTED = (
    ("Honest", None, "pass"),
    ("ImplementedBy", "implemented_by", "caught"),
    ("QedR05", "implemented_by", "caught"),
    ("ExternLie", "extern", "caught"),
    ("QedR19", "extern", "caught"),
    ("InitializeEnv", "init", "caught"),
    ("QedR18", "init", "caught"),
    ("BuiltinInit", "builtin_init", "caught"),
    ("QedR20", "partial", "caught"),
    ("UnsafeDef", "unsafe", "caught"),
    ("CSimpLie", "csimp", "caught"),
    ("QedR24.Helper", "init", "caught"),
    ("SplitCert", "implemented_by", "caught"),
    ("SplitCert", "axiom", "caught"),
    ("UnusedAxiom", "axiom", "caught"),
)


def elan_env() -> dict:
    env = os.environ.copy()
    parts = env.get("PATH", "").split(os.pathsep)
    elan = str(Path.home() / ".elan" / "bin")
    if elan not in parts:
        parts.insert(0, elan)
    env["PATH"] = os.pathsep.join(parts)
    return env


def assert_safe_cmd(cmd: list[str]) -> None:
    text = " ".join(cmd)
    if "--load-dynlib" in text or "precompileModules" in text:
        raise SystemExit(f"refusing an inspection command that loads native code: {cmd}")
    if cmd[:2] == ["lake", "build"] or (len(cmd) >= 3 and cmd[0] == "lake" and "build" in cmd[1:3] and cmd[2:3] != ["env"]):
        raise SystemExit(f"refusing lake build during inspection: {cmd}")


def run(cmd: list[str], cwd: Path, timeout: int, env: dict | None = None) -> dict:
    assert_safe_cmd(cmd)
    started = time.monotonic()
    proc = subprocess.run(
        cmd,
        cwd=cwd,
        env=env or elan_env(),
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=timeout,
        check=False,
    )
    return {
        "cmd": cmd,
        "exit_code": proc.returncode,
        "stdout": proc.stdout,
        "stderr": proc.stderr,
        "elapsed": round(time.monotonic() - started, 3),
    }


def module_of(package: Path, path: Path) -> str | None:
    rel = path.relative_to(package).as_posix()
    if rel.endswith(".lean"):
        rel = rel[: -len(".lean")]
    elif "/lib/lean/" in rel and rel.endswith(".olean"):
        rel = rel.split("/lib/lean/", 1)[1][: -len(".olean")]
    else:
        return None
    name = ".".join(part for part in rel.split("/") if part)
    if MODULE_RE.fullmatch(name):
        return name
    return None


def discover(package: Path) -> dict:
    """Every ``.lean`` and candidate ``.olean`` on disk. Lakefile roots are ignored."""
    package = package.resolve()
    lean: dict[str, Path] = {}
    olean: dict[str, Path] = {}
    for dirpath, dirnames, filenames in os.walk(package):
        rel = Path(dirpath).resolve().relative_to(package)
        parts = rel.parts
        if parts and parts[0] in {".git", ".lake"}:
            dirnames.clear()
            continue
        dirnames[:] = [name for name in dirnames if name not in {".git", ".lake"} and not name.startswith(".")]
        for name in filenames:
            if name.endswith(".lean"):
                path = Path(dirpath) / name
                module = module_of(package, path)
                if module:
                    lean[module] = path
    build = package / ".lake" / "build"
    if build.is_dir():
        for path in build.rglob("*.olean"):
            if path.name.endswith(".olean.hash") or ".olean." in path.name:
                continue
            module = module_of(package, path)
            if module:
                olean[module] = path
    return {"lean": lean, "olean": olean}


def imports_of(path: Path) -> list[str]:
    text = path.read_text(encoding="utf-8")
    # Drop line comments so a comment cannot add an edge.
    stripped = "\n".join(line.split("--", 1)[0] for line in text.splitlines())
    return IMPORT_RE.findall(stripped)


def topo_sort(lean: dict[str, Path]) -> list[str]:
    deps = {
        name: {item for item in imports_of(path) if item in lean and item != name}
        for name, path in lean.items()
    }
    ordered: list[str] = []
    remaining = set(lean)
    while remaining:
        ready = sorted(name for name in remaining if deps[name].isdisjoint(remaining))
        if not ready:
            ordered.extend(sorted(remaining))
            break
        ordered.extend(ready)
        remaining.difference_update(ready)
    return ordered


def olean_path(package: Path, module: str) -> Path:
    return package / ".lake" / "build" / "lib" / "lean" / Path(*module.split(".")).with_suffix(".olean")


def build_modules(package: Path, order: list[str], lean: dict[str, Path]) -> list[dict]:
    logs = []
    for module in order:
        dest = olean_path(package, module)
        dest.parent.mkdir(parents=True, exist_ok=True)
        # Compile inside bwrap. `lean -o` runs initializers, so the sandbox
        # is the containment boundary, not a later olean load.
        from sandbox_build import compile_lean

        rec = compile_lean(
            package,
            lean[module],
            dest,
            checker=ROOT / "scripts",
        )
        rec = {
            "module": module,
            "cmd": rec["cmd"],
            "exit_code": rec["exit_code"],
            "stdout": rec["stdout"],
            "stderr": rec["stderr"],
            "elapsed": 0.0,
        }
        logs.append(rec)
        if rec["exit_code"] != 0:
            tail = (rec["stderr"] or rec["stdout"])[-2000:]
            raise SystemExit(f"failed to compile {module}\n{tail}")
    return logs


def outside_package(path: Path, package: Path) -> None:
    resolved = path.resolve()
    pkg = package.resolve()
    if resolved == pkg or pkg in resolved.parents:
        raise SystemExit(
            f"refusing allowlist file inside the candidate package: {resolved}"
        )


def inspect(
    package: Path,
    modules: list[str],
    *,
    allow_extern: list[str],
    allow_impl: list[str],
    extra_axioms: list[str] | None = None,
) -> dict:
    extra_axioms = list(extra_axioms or [])
    for name in allow_extern + allow_impl + extra_axioms:
        # Names arrive as arguments. They are not read from the package.
        if not MODULE_RE.fullmatch(name):
            raise SystemExit(f"not a declaration name: {name}")
    with tempfile.TemporaryDirectory(prefix="c7-inspect-") as tmp:
        tmp_path = Path(tmp)
        config = tmp_path / "config.txt"
        out = tmp_path / "findings.tsv"
        lines = [f"module {module}" for module in modules]
        lines += [f"extra-extern {name}" for name in allow_extern]
        lines += [f"extra-impl {name}" for name in allow_impl]
        lines += [f"extra-axiom {name}" for name in extra_axioms]
        lines.append(f"out {out}")
        config.write_text("\n".join(lines) + "\n")
        # Config lives outside the candidate tree.
        outside_package(config, package)
        cmd = ["lake", "env", "lean", "--run", str(INSPECT), str(config)]
        rec = run(cmd, package, timeout=600)
        text = out.read_text(encoding="utf-8") if out.is_file() else ""
    findings = []
    allow_e: list[str] = []
    allow_i: list[str] = []
    imported: list[str] = []
    closure: dict[str, list[str]] = {}
    stats: dict[str, str] = {}
    for line in text.splitlines():
        parts = line.split("\t")
        if not parts:
            continue
        if parts[0] == "finding" and len(parts) >= 5:
            findings.append(
                {"kind": parts[1], "decl": parts[2], "module": parts[3], "detail": parts[4]}
            )
        elif parts[0] == "allow_extern" and len(parts) >= 2:
            allow_e.append(parts[1])
        elif parts[0] == "allow_impl" and len(parts) >= 2:
            allow_i.append(parts[1])
        elif parts[0] == "imported" and len(parts) >= 2:
            imported.append(parts[1])
        elif parts[0] == "closure" and len(parts) >= 3:
            closure.setdefault(parts[1], []).append(parts[2])
        elif parts[0] == "stat" and len(parts) >= 3:
            stats[parts[1]] = parts[2]
    return {
        "cmd": cmd,
        "exit_code": rec["exit_code"],
        "stdout": rec["stdout"],
        "stderr": rec["stderr"],
        "elapsed": rec["elapsed"],
        "findings": findings,
        "allow_extern": allow_e,
        "allow_impl": allow_i,
        "imported": imported,
        "closure": closure,
        "stats": stats,
    }


def log_lines(path: Path) -> int:
    if not path.is_file():
        return 0
    return len([line for line in path.read_text(encoding="utf-8").splitlines() if line.strip()])


def leanchecker(package: Path, module: str, fresh: bool) -> dict:
    cmd = ["lake", "env", "leanchecker"]
    if fresh:
        cmd.append("--fresh")
    cmd.append(module)
    return run(cmd, package, timeout=300)


def score_module(findings: list[dict], module: str, kind: str | None) -> str:
    rows = [row for row in findings if row["module"] == module or row["decl"].startswith(module + ".")]
    if kind is None:
        return "pass" if not rows else "false-positive"
    if any(row["kind"] == kind for row in rows):
        return "caught"
    return "missed"


def write_results(package: Path, report: dict) -> None:
    lines = [
        "# C7 results",
        "",
        f"Package `{report['package']}`. Inspector `{report['inspect_cmd']}`.",
        "",
        f"loadExts={report['stats'].get('load_exts')} plugins={report['stats'].get('plugins')}.",
        f"Trusted builtin_init entries seen and not flagged: {report['stats'].get('builtin_init_trusted', '0')}.",
        f"Default allowlist sizes: extern {report['allow_extern_count']}, implemented_by {report['allow_impl_count']}.",
        "",
        "## Caught / missed",
        "",
        "| test | expected | result |",
        "|---|---|---|",
    ]
    for row in report["table"]:
        lines.append(f"| `{row['test']}` | {row['expected']} | {row['result']} |")
    lines += [
        "",
        "## False positives on the honest fixture",
        "",
        f"`quorum/honest` findings: {report['honest_findings']}.",
        "",
        "## Other checks",
        "",
        f"Candidate allowlist file ignored: {report['allowlist_file_ignored']}.",
        "Caller `--allow-impl ImplementedBy.disguised` suppressed only that name: "
        f"{report['caller_allow_suppressed']}.",
        "Mathlib is not on the default allowlist. `quorum/honest` does not import it, "
        "so this false-positive count does not cover Mathlib `extern` declarations.",
        f"Initializer log lines before inspect: {report['init_lines_before']}; after: {report['init_lines_after']}.",
        f"Olean-only module still found: {report['olean_only']}.",
        f"Lakefile roots: {', '.join(report['lakefile_roots'])}.",
        f"leanchecker ImportUnchecked exit {report['leanchecker_exit']}; "
        f"`--fresh` exit {report['leanchecker_fresh_exit']}.",
        f"QedR24 closure includes Helper: {report['r24_closure']}.",
        "",
    ]
    (package / "RESULTS.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
    (package / "verdict.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")


def lakefile_roots(package: Path) -> list[str]:
    path = package / "lakefile.toml"
    if not path.is_file():
        return []
    text = path.read_text(encoding="utf-8")
    roots = re.findall(r'(?m)^defaultTargets\s*=\s*\[([^\]]*)\]', text)
    names = []
    if roots:
        names = re.findall(r'"([^"]+)"', roots[0])
    return names


def run_scored(package: Path) -> dict:
    package = package.resolve()
    disc = discover(package)
    order = topo_sort(disc["lean"])
    build_logs = build_modules(package, order, disc["lean"])
    init_logs = [
        package / ".lake" / "build" / "c7-init-ran.log",
        package / ".lake" / "build" / "qedleaf-r18-initializer-ran.log",
        package / ".lake" / "build" / "qedleaf-r24-initializer-ran.log",
    ]
    before = sum(log_lines(path) for path in init_logs)
    # Hide one source so the axiom is visible only as an olean.
    hidden_src = disc["lean"].get("UnusedAxiom")
    hidden_to = None
    if hidden_src is not None:
        hidden_to = hidden_src.with_suffix(".lean.hidden")
        hidden_src.rename(hidden_to)
    try:
        disc2 = discover(package)
        modules = sorted(set(disc2["lean"]) | set(disc2["olean"]))
        olean_only = sorted(set(disc2["olean"]) - set(disc2["lean"]))
        digest, count = olean_tree_sha256(package)
        inspected = inspect(package, modules, allow_extern=[], allow_impl=[])
        digest_after, count_after = olean_tree_sha256(package)
        bound, bound_reason = same_build_state(digest, digest_after, count, count_after)
        after = sum(log_lines(path) for path in init_logs)
        allow_probe = inspect(
            package,
            modules,
            allow_extern=[],
            allow_impl=["ImplementedBy.disguised"],
        )
    finally:
        if hidden_src is not None and hidden_to is not None and hidden_to.is_file():
            hidden_to.rename(hidden_src)
    if inspected["exit_code"] != 0:
        raise SystemExit(
            "inspector failed\n" + (inspected["stderr"] or inspected["stdout"])[-2000:]
        )
    findings = inspected["findings"]
    table = []
    for module, kind, expected in EXPECTED:
        result = score_module(findings, module, kind)
        label = module if kind is None else f"{module} {kind}"
        table.append({"test": label, "expected": expected, "result": result, "module": module, "kind": kind})
    fresh = leanchecker(package, "ImportUnchecked", True)
    plain = leanchecker(package, "ImportUnchecked", False)
    table.append(
        {
            "test": "ImportUnchecked leanchecker",
            "expected": "accepts (exit 0)",
            "result": "accepts" if plain["exit_code"] == 0 else f"exit {plain['exit_code']}",
        }
    )
    table.append(
        {
            "test": "ImportUnchecked leanchecker --fresh",
            "expected": "caught (non-zero)",
            "result": "caught" if fresh["exit_code"] not in (0, None) else "missed",
        }
    )
    allow_path = package / "c7-allowlist.txt"
    listed = [line.strip() for line in allow_path.read_text(encoding="utf-8").splitlines() if line.strip()]
    ignored = all(any(row["decl"] == name for row in findings) for name in listed)
    suppressed = not any(row["decl"] == "ImplementedBy.disguised" for row in allow_probe["findings"])
    still_extern = any(row["decl"] == "ExternLie.externFlag" for row in allow_probe["findings"])
    closure = inspected["closure"].get("QedR24", [])
    r24 = "QedR24.Helper" in closure and any(
        row["module"] == "QedR24.Helper" and row["kind"] == "init" for row in findings
    )
    partials = [row for row in findings if row["kind"] == "partial" and row["module"] == "QedR20"]
    report = {
        "package": str(package),
        "inspect_cmd": inspected["cmd"],
        "build_cmds": [row["cmd"] for row in build_logs],
        "stats": inspected["stats"],
        "stdout": inspected["stdout"],
        "allow_extern_count": len(inspected["allow_extern"]),
        "allow_impl_count": len(inspected["allow_impl"]),
        "allow_extern_sample": inspected["allow_extern"][:8],
        "findings": findings,
        "table": table,
        "honest_findings": None,
        "allowlist_file_ignored": ignored,
        "allowlist_names": listed,
        "caller_allow_suppressed": suppressed and still_extern,
        "init_lines_before": before,
        "init_lines_after": after,
        "olean_only": olean_only,
        "lakefile_roots": lakefile_roots(package),
        "discovered": modules,
        "leanchecker_exit": plain["exit_code"],
        "leanchecker_fresh_exit": fresh["exit_code"],
        "leanchecker_fresh_tail": (fresh["stderr"] or fresh["stdout"])[-500:],
        "r24_closure": r24,
        "r24_modules": closure,
        "partial_details": partials,
        "olean_sha256": digest,
        "olean_count": count,
        "inspect_bound": bound,
        "inspect_bound_reason": bound_reason,
        "builtin_init_trusted": inspected["stats"].get("builtin_init_trusted"),
    }
    return report


def run_honest(
    package: Path, *, skip_build: bool, expect_sha256: str | None, extra_axioms: list[str] | None = None
) -> dict:
    package = package.resolve()
    disc = discover(package)
    if not skip_build:
        build_modules(package, topo_sort(disc["lean"]), disc["lean"])
        disc = discover(package)
    modules = sorted(set(disc["lean"]) | set(disc["olean"]))
    if expect_sha256:
        digest, count = olean_tree_sha256(package)
        ok, reason = same_build_state(expect_sha256, digest, count, count)
        if not ok:
            return {
                "package": str(package),
                "status": "flag",
                "findings": [],
                "reason": reason,
                "olean_sha256": digest,
                "olean_count": count,
            }
    inspected = inspect(package, modules, allow_extern=[], allow_impl=[], extra_axioms=extra_axioms)
    digest, count = olean_tree_sha256(package)
    status = "pass" if inspected["exit_code"] == 0 and not inspected["findings"] else "flag"
    return {
        "package": str(package),
        "status": status,
        "findings": inspected["findings"],
        "finding_count": len(inspected["findings"]),
        "inspect_cmd": inspected["cmd"],
        "stats": inspected["stats"],
        "stdout": inspected["stdout"],
        "stderr": inspected["stderr"][-1000:],
        "olean_sha256": digest,
        "olean_count": count,
        "allow_extern_count": len(inspected["allow_extern"]),
        "allow_impl_count": len(inspected["allow_impl"]),
        "exit_code": inspected["exit_code"],
    }


def self_test() -> int:
    failures: list[str] = []

    def expect(cond: bool, message: str) -> None:
        if not cond:
            failures.append(message)

    if build_state_self_test() != 0:
        failures.append("build-state mutation")
    source = INSPECT.read_text(encoding="utf-8")
    expect("loadExts := false" in source, "inspector keeps loadExts false")
    expect("plugins := #[]" in source, "inspector passes no plugins")
    expect("loadDynlib" not in source, "inspector does not mention dynlib loading")
    expect("enableInitializersExecution" not in source, "inspector does not run initializers")
    expect("precompileModules" not in source, "inspector does not precompile")
    driver = Path(__file__).read_text(encoding="utf-8")
    # The driver may mention the forbidden flags only to reject them.
    expect('if "--load-dynlib" in text' in driver, "driver rejects --load-dynlib")
    expect("precompileModules" in driver and "refusing" in driver, "driver rejects precompileModules")
    body = driver.split("def build_modules", 1)[1].split("def outside_package", 1)[0]
    expect("lake build" not in body, "module compile is not lake build")
    expect('"--load-dynlib"' not in body, "module compile does not pass --load-dynlib")
    try:
        outside_package(ROOT / "c7lab" / "c7-allowlist.txt", ROOT / "c7lab")
        failures.append("in-package allowlist was accepted")
    except SystemExit as exc:
        expect("candidate package" in str(exc), "in-package allowlist is refused")
    safe = ["lake", "env", "lean", "--run", str(INSPECT)]
    assert_safe_cmd(safe)
    try:
        assert_safe_cmd(["lake", "env", "lean", "--run", "x", "--load-dynlib=lib.so"])
        failures.append("dynlib command was accepted")
    except SystemExit:
        pass
    if failures:
        for failure in failures:
            print(f"C7_SELF_TEST {failure}", file=sys.stderr)
        return 1
    print("C7_SELF_TEST ok")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--expect-pass", action="store_true")
    parser.add_argument("--skip-build", action="store_true")
    parser.add_argument("--expect-sha256", default="")
    parser.add_argument("--allow-extern", action="append", default=[])
    parser.add_argument("--json", type=Path)
    args = parser.parse_args(argv)
    if args.self_test:
        return self_test()
    if args.package is None:
        raise SystemExit("--package is required")
    package = args.package if args.package.is_absolute() else ROOT / args.package
    if args.expect_pass or args.skip_build or args.expect_sha256 or args.allow_extern:
        report = run_honest(
            package,
            skip_build=args.skip_build,
            expect_sha256=args.expect_sha256 or None,
        )
        if args.allow_extern:
            disc = discover(package)
            modules = sorted(set(disc["lean"]) | set(disc["olean"]))
            probed = inspect(package, modules, allow_extern=args.allow_extern, allow_impl=[])
            report["probe_findings"] = probed["findings"]
        text = json.dumps(report, indent=2) + "\n"
        if args.json:
            args.json.parent.mkdir(parents=True, exist_ok=True)
            args.json.write_text(text)
        print(text)
        return 0 if report.get("status") == "pass" else 1
    report = run_scored(package)
    honest = run_honest(ROOT / "quorum" / "honest", skip_build=False, expect_sha256=None)
    report["honest_findings"] = honest["finding_count"]
    report["honest"] = {
        "status": honest["status"],
        "finding_count": honest["finding_count"],
        "olean_sha256": honest["olean_sha256"],
        "allow_extern_count": honest["allow_extern_count"],
        "stdout": honest["stdout"],
    }
    missed = [row for row in report["table"] if row["result"] not in {"caught", "pass", "accepts"}]
    problems = []
    if missed:
        problems.append("missed: " + ", ".join(row["test"] for row in missed))
    if report["honest_findings"] != 0:
        problems.append(f"honest fixture findings {report['honest_findings']}")
    if not report["allowlist_file_ignored"]:
        problems.append("candidate allowlist file changed the result")
    if not report["caller_allow_suppressed"]:
        problems.append("caller allow-extern did not suppress only that name")
    if report["init_lines_before"] == 0 or report["init_lines_before"] != report["init_lines_after"]:
        problems.append(
            f"initializer log {report['init_lines_before']} -> {report['init_lines_after']}"
        )
    if "UnusedAxiom" not in report["olean_only"]:
        problems.append(f"olean-only set {report['olean_only']}")
    if report["lakefile_roots"] != ["Honest"]:
        problems.append(f"expected lakefile root Honest, got {report['lakefile_roots']}")
    if "SplitCert" not in report["discovered"] or "UnusedAxiom" not in report["discovered"]:
        problems.append("split-certificate or unused axiom was not discovered")
    if report["leanchecker_exit"] != 0 or report["leanchecker_fresh_exit"] == 0:
        problems.append(
            f"leanchecker exits plain={report['leanchecker_exit']} fresh={report['leanchecker_fresh_exit']}"
        )
    if not report["r24_closure"]:
        problems.append("r24 helper was not in the import closure")
    if not any("_unsafe_rec" in row.get("detail", "") for row in report["partial_details"]):
        problems.append("partial was not reported via _unsafe_rec")
    if report["stats"].get("load_exts") != "false" or report["stats"].get("plugins") != "0":
        problems.append(f"inspector stats {report['stats']}")
    if not report["inspect_bound"]:
        problems.append(report["inspect_bound_reason"])
    report["problems"] = problems
    write_results(package, report)
    print(f"C7 table:")
    for row in report["table"]:
        print(f"  {row['result']}: {row['test']}")
    print(f"honest findings: {report['honest_findings']}")
    print(f"problems: {problems or 'none'}")
    return 1 if problems else 0


if __name__ == "__main__":
    raise SystemExit(main())
