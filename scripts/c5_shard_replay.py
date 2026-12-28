#!/usr/bin/env python3
"""Run one shard through the unchanged lean_integrity.py C1-C5 pipeline."""
from __future__ import annotations

import argparse
import hashlib
import inspect
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import tomllib
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import c5_shard_merge as cm  # noqa: E402

PROBE = ROOT / "benchmarks" / "mathlib_c5_probe"
PROBE_FILES = ("lakefile.toml", "lean-toolchain", "MathlibProbe.lean", "lake-manifest.json")
CHECKER_FILES = (
    "scripts/lean_integrity.py",
    "scripts/sandbox_build.py",
    "scripts/lake_git_precheck.py",
    "scripts/c5_shard_replay.py",
    "scripts/c5_shard_merge.py",
)


def run(cmd: list[str], cwd: Path | None = None) -> str:
    proc = subprocess.run(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if proc.returncode != 0:
        raise cm.VerificationError(
            f"command failed ({proc.returncode}): {' '.join(cmd)}\n{proc.stdout}{proc.stderr}"
        )
    return proc.stdout.strip()


def resolve_mathlib(ref: str) -> str:
    ref = ref or cm.MATHLIB_COMMIT
    if ref == cm.MATHLIB_COMMIT:
        return ref
    cm.require(
        re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._/-]*", ref) is not None and ".." not in ref,
        f"invalid Mathlib ref: {ref!r}",
    )
    if re.fullmatch(r"[0-9a-f]{40}", ref):
        return ref
    # Resolve mutable tags/branches once, before any shard starts.
    url = "https://api.github.com/repos/leanprover-community/mathlib4/commits/" + urllib.parse.quote(ref, safe="")
    request = urllib.request.Request(url, headers={"Accept": "application/vnd.github+json", "User-Agent": "sorry-detect"})
    token = os.environ.get("GH_TOKEN")
    if token:
        request.add_header("Authorization", f"Bearer {token}")
    try:
        with urllib.request.urlopen(request, timeout=30) as response:
            commit = json.load(response)["sha"]
    except (urllib.error.URLError, KeyError, ValueError) as exc:
        raise cm.VerificationError(f"could not resolve Mathlib ref {ref!r}: {exc}") from exc
    cm.require(isinstance(commit, str) and re.fullmatch(r"[0-9a-f]{40}", commit) is not None, "invalid resolved commit")
    return commit


def prepare(destination: Path, commit: str) -> None:
    cm.require(re.fullmatch(r"[0-9a-f]{40}", commit) is not None, "Mathlib commit must be a full SHA")
    cm.require(not destination.exists(), f"destination already exists: {destination}")
    destination.mkdir(parents=True)
    for name in PROBE_FILES:
        shutil.copy2(PROBE / name, destination / name)
    if commit != cm.MATHLIB_COMMIT:
        lake = destination / "lakefile.toml"
        lake.write_text(lake.read_text().replace(cm.MATHLIB_COMMIT, commit))
        (destination / "lake-manifest.json").unlink()


def dependency_commits(package: Path, commit: str) -> dict[str, str]:
    manifest = cm.load_json(package / "lake-manifest.json")
    lakefile = tomllib.loads((package / "lakefile.toml").read_text())
    requirements = lakefile.get("require", [])
    cm.require(
        len(requirements) == 1 and requirements[0].get("name") == "mathlib"
        and requirements[0].get("rev") == commit,
        "lakefile does not require the planned Mathlib commit",
    )
    if commit == cm.MATHLIB_COMMIT:
        cm.require(
            manifest == cm.load_json(PROBE / "lake-manifest.json"),
            "dependency manifest differs from the committed lockfile",
        )
    cm.require((package / "lean-toolchain").read_text().strip() == cm.TOOLCHAIN, "unexpected probe toolchain")
    out = {}
    for dep in manifest["packages"]:
        name = dep["name"]
        folder = package / ".lake" / "packages" / name
        cm.require(folder.is_dir() and not folder.is_symlink(), f"missing dependency checkout: {name}")
        actual = run(["git", "-C", str(folder), "rev-parse", "HEAD"])
        cm.require(actual == dep["rev"], f"{name}: checked out {actual}, manifest requires {dep['rev']}")
        out[name] = actual
    cm.require(out.get("mathlib") == commit, "Mathlib checkout differs from planned commit")
    dep_toolchain = (package / ".lake" / "packages" / "mathlib" / "lean-toolchain").read_text().strip()
    cm.require(dep_toolchain == cm.TOOLCHAIN, f"Mathlib requires {dep_toolchain}, expected {cm.TOOLCHAIN}")
    return dict(sorted(out.items()))


def file_hash(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def dependency_digest(oleans: dict[str, Path]) -> str:
    """Bind all shards to the same compiled dependency modules."""
    digest = hashlib.sha256()
    for module in sorted(oleans):
        base = oleans[module]
        cm.require(base.is_file(), f"missing dependency object: {module}")
        for suffix in ("", ".private", ".server"):
            path = Path(str(base) + suffix)
            if suffix and not path.exists():
                continue
            digest.update(cm.canonical([module, suffix, file_hash(path)]))
    return digest.hexdigest()


def checker_files() -> dict[str, str]:
    return {name: cm.sha256((ROOT / name).read_bytes()) for name in CHECKER_FILES}


def make_verdicts(assigned: list[str], c5: dict, flags: list[dict]) -> list[dict]:
    replayed: dict[str, list] = {}
    for entry in c5.get("replayed", []):
        module = entry["module"]
        cm.require(module not in replayed, f"checker returned duplicate verdict for {module}")
        replayed[module] = entry["checker"]
    missing = {entry["module"] for entry in c5.get("not_reached", [])}
    flagged = {flag.get("module") for flag in flags}
    unexpected = (set(replayed) | missing) - set(assigned)
    # Discovery failures can name a missing import outside the discovered closure.
    # Preserve those as not_reached in the shard report; never add them as passes.
    cm.require(not (set(replayed) - set(assigned)), f"checker replayed unassigned modules: {sorted(unexpected)[:5]}")
    verdicts = []
    for module in assigned:
        if module in flagged:
            verdicts.append({"module": module, "verdict": "flag", "checker": replayed.get(module, [])})
        elif module in missing or module not in replayed:
            verdicts.append({"module": module, "verdict": "not_reached", "checker": []})
        else:
            verdicts.append({"module": module, "verdict": "pass", "checker": replayed[module]})
    return verdicts


def run_shard(
    package: Path,
    shard_spec: str,
    output: Path,
    *,
    mathlib_commit: str = cm.MATHLIB_COMMIT,
    root: str = "MathlibProbe",
    verify_dependencies: bool = True,
    checker=None,
) -> int:
    index, total = cm.parse_shard(shard_spec)
    if checker is None:
        import lean_integrity as checker

    li = checker
    package = package.resolve()
    output = output.resolve()
    output.parent.mkdir(parents=True, exist_ok=True)
    if output.exists():
        output.unlink()

    original_chunked = li.check_leanchecker_chunked
    original_single = li.check_leanchecker
    capture: dict = {}
    started = time.monotonic()
    dependencies = {}
    error = None
    code = 2
    result: dict = {}

    def execute(package_, dep_modules, replay_list, selected, options):
        cm.require(not capture, "C5 was invoked more than once")
        local = set(replay_list)
        deps = [m for m in dep_modules if m not in local]
        full = deps + list(replay_list)
        cm.module_list(full, "discovered closure")
        ordered = sorted(full)
        digest = cm.closure_hash(ordered)
        assigned = cm.partition(ordered, index, total)
        capture.update(closure=ordered, closure_sha256=digest, assigned_modules=assigned)
        if verify_dependencies and mathlib_commit == cm.MATHLIB_COMMIT:
            cm.require(
                digest == cm.BASELINE_CLOSURE and len(ordered) == cm.BASELINE_COUNT,
                f"discovered closure ({len(ordered)} modules, {digest}) differs from the pinned baseline",
            )
        cm.require(bool(assigned), f"shard {index}/{total} has no modules")
        oleans = options.get("dependency_oleans") or {}
        capture["dependency_oleans_sha256"] = dependency_digest(oleans) if verify_dependencies else ""
        chosen = set(assigned)
        # The original chunked checker calls the module-global single checker.
        # Restore it while delegating, then reinstall the adapters afterwards.
        single_adapter = li.check_leanchecker
        li.check_leanchecker = original_single
        try:
            c5 = original_chunked(
                package_,
                [m for m in deps if m in chosen],
                [m for m in replay_list if m in chosen],
                selected=[m for m in (selected if selected is not None else full) if m in chosen],
                **{
                    **options,
                    "dependency_oleans": {m: p for m, p in oleans.items() if m in chosen},
                },
            )
        finally:
            li.check_leanchecker = single_adapter
        capture["c5"] = c5
        if verify_dependencies:
            cm.require(
                dependency_digest(oleans) == capture["dependency_oleans_sha256"],
                "compiled dependency modules changed during replay",
            )
        return c5

    chunked_sig = inspect.signature(original_chunked)
    single_sig = inspect.signature(original_single)

    def chunked_adapter(*args, **kwargs):
        bound = chunked_sig.bind(*args, **kwargs)
        bound.apply_defaults()
        values = dict(bound.arguments)
        return execute(
            values.pop("package"),
            values.pop("dep_modules"),
            values.pop("replay_list"),
            values.pop("selected"),
            values,
        )

    def single_adapter(*args, **kwargs):
        bound = single_sig.bind(*args, **kwargs)
        bound.apply_defaults()
        values = dict(bound.arguments)
        package_ = values.pop("package")
        modules = values.pop("modules")
        selected = values.pop("selected")
        values.pop("_helper_source", None)
        values.pop("_progress", None)
        oleans = values.get("dependency_oleans") or {}
        deps = [m for m in modules if m in oleans]
        local = [m for m in modules if m not in oleans]
        return execute(package_, deps, local, selected, values)

    try:
        if verify_dependencies:
            dependencies = dependency_commits(package, mathlib_commit)
        with tempfile.TemporaryDirectory(prefix="c5-shard-") as tmp:
            raw = Path(tmp) / "result.json"
            li.check_leanchecker_chunked = chunked_adapter
            li.check_leanchecker = single_adapter
            try:
                code = li.main([
                    "--package", str(package),
                    "--roots", root,
                    "--c5", "leanchecker",
                    "--jobs", "1",
                    "--json", str(raw),
                ])
            finally:
                li.check_leanchecker_chunked = original_chunked
                li.check_leanchecker = original_single
                if raw.is_file():
                    result = cm.load_json(raw)
        if verify_dependencies:
            cm.require(dependency_commits(package, mathlib_commit) == dependencies, "dependencies changed during replay")
        cm.require(capture.get("c5") is not None, "C5 did not produce a result")
    except (Exception, SystemExit) as exc:
        error = f"{type(exc).__name__}: {exc}"
        code = 2

    c5 = capture.get("c5") or {}
    flags = list(result.get("flags") or [])
    not_reached = list(result.get("not_reached") or [])
    assigned = capture.get("assigned_modules", [])
    try:
        verdicts = make_verdicts(assigned, c5, flags)
    except cm.VerificationError as exc:
        error = error or str(exc)
        code = 2
        verdicts = []

    checkers = {
        name: value.get("status")
        for name, value in (result.get("checkers") or {}).items()
    }
    passed = (
        code == 0
        and error is None
        and result.get("status") == "pass"
        and not flags
        and not not_reached
        and result.get("gap_import_unchecked") is False
        and bool(assigned)
        and len(verdicts) == len(assigned)
        and all(v["verdict"] == "pass" and v["checker"] == ["leanchecker"] for v in verdicts)
    )
    if not passed and code == 0:
        code = 1
    if not isinstance(code, int):
        code = 2

    report = {
        "schema": cm.SCHEMA,
        "mode": "full",
        "shard_index": index,
        "shard_count": total,
        "toolchain": result.get("toolchain", ""),
        "lean_version": result.get("lean_version", ""),
        "closure_sha256": capture.get("closure_sha256", ""),
        "closure_count": len(capture.get("closure", [])),
        "closure": capture.get("closure", []),
        "assigned_modules": assigned,
        "verdicts": verdicts,
        "exit_code": code,
        "status": "pass" if passed else "fail",
        "flags": flags,
        "flags_count": len(flags),
        "not_reached": not_reached,
        "not_reached_count": len(not_reached),
        "gap_import_unchecked": result.get("gap_import_unchecked", True),
        "checkers": checkers,
        "mathlib_commit": mathlib_commit,
        "dependencies": dependencies,
        "dependency_oleans_sha256": capture.get("dependency_oleans_sha256", ""),
        "checker_files": checker_files(),
        "execution": cm.execution_context(),
        "elapsed": round(time.monotonic() - started, 3),
        **({"error": error} if error else {}),
    }
    output.write_bytes(cm.canonical(report))
    if error:
        print(f"C5 shard {shard_spec}: {error}", file=sys.stderr)
    return code


def synthetic_shard(modules: list[str], index: int, total: int) -> dict:
    ordered = sorted(modules)
    assigned = cm.partition(ordered, index, total)
    return {
        "schema": cm.SCHEMA,
        "mode": "dry-run",
        "shard_index": index,
        "shard_count": total,
        "toolchain": cm.TOOLCHAIN,
        "lean_version": cm.LEAN_VERSION,
        "closure_sha256": cm.closure_hash(ordered),
        "closure_count": len(ordered),
        "closure": ordered,
        "assigned_modules": assigned,
        "verdicts": [{"module": m, "verdict": "pass", "checker": ["leanchecker"]} for m in assigned],
        "exit_code": 0,
        "status": "pass",
        "flags": [],
        "flags_count": 0,
        "not_reached": [],
        "not_reached_count": 0,
        "gap_import_unchecked": False,
        "checkers": {name: "pass" for name in cm.CHECKERS},
        "mathlib_commit": cm.MATHLIB_COMMIT,
        "dependencies": {},
        "dependency_oleans_sha256": "",
        "checker_files": {},
        "execution": cm.execution_context(),
        "elapsed": 0.0,
    }


def dry_run(total: int, output: Path) -> None:
    modules = ["MathlibProbe"] + [f"Synthetic.M{i:03d}" for i in range(63)]
    shards_dir = output / "shards"
    for i in range(total):
        folder = shards_dir / f"c5-shard-{i}"
        folder.mkdir(parents=True, exist_ok=False)
        (folder / "shard.json").write_bytes(cm.canonical(synthetic_shard(modules, i, total)))
    shards, digests = cm.load_shards(shards_dir, total)
    result, summary = cm.merge(shards, total, mode="dry-run", shard_digests=digests)
    cm.write_merged(output / "merged", result, summary)
    print(f"Dry run passed with {len(modules)} synthetic modules in {total} shards. No Lean replay or attestation.")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)

    plan = sub.add_parser("plan", help="validate inputs and resolve the Mathlib commit")
    plan.add_argument("--shards", default="8")
    plan.add_argument("--mathlib-ref", default=cm.MATHLIB_COMMIT)

    prep = sub.add_parser("prepare", help="copy the probe into a fresh working directory")
    prep.add_argument("--destination", type=Path, required=True)
    prep.add_argument("--mathlib-commit", default=cm.MATHLIB_COMMIT)

    verify = sub.add_parser("verify-dependencies")
    verify.add_argument("--package", type=Path, required=True)
    verify.add_argument("--mathlib-commit", default=cm.MATHLIB_COMMIT)

    replay = sub.add_parser("run")
    replay.add_argument("--package", type=Path, required=True)
    replay.add_argument("--c5-shard", required=True)
    replay.add_argument("--output", type=Path, required=True)
    replay.add_argument("--mathlib-commit", default=cm.MATHLIB_COMMIT)

    dry = sub.add_parser("dry-run")
    dry.add_argument("--shards", default="8")
    dry.add_argument("--out-dir", type=Path, required=True)

    args = parser.parse_args(argv)
    try:
        if args.command == "plan":
            total = cm.parse_count(args.shards)
            commit = resolve_mathlib(args.mathlib_ref)
            values = {
                "shards": str(total),
                "matrix": json.dumps(list(range(total)), separators=(",", ":")),
                "mathlib_commit": commit,
            }
            if os.environ.get("GITHUB_OUTPUT"):
                with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as handle:
                    for key, value in values.items():
                        handle.write(f"{key}={value}\n")
            print(json.dumps(values))
            return 0
        if args.command == "prepare":
            prepare(args.destination, args.mathlib_commit)
            return 0
        if args.command == "verify-dependencies":
            print(json.dumps(dependency_commits(args.package, args.mathlib_commit), indent=2))
            return 0
        if args.command == "run":
            return run_shard(
                args.package, args.c5_shard, args.output, mathlib_commit=args.mathlib_commit
            )
        if args.command == "dry-run":
            dry_run(cm.parse_count(args.shards), args.out_dir)
            return 0
    except (cm.VerificationError, OSError, ValueError) as exc:
        print(f"C5 shard error: {exc}", file=sys.stderr)
        return 2
    return 2


if __name__ == "__main__":
    sys.exit(main())
