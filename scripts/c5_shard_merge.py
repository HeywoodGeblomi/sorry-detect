#!/usr/bin/env python3
"""Partition C5 closures and verify/merge shard reports before attestation."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sys
from collections import Counter
from pathlib import Path

SCHEMA = "sorry-detect-c5-shard-v1"
TOOLCHAIN = "leanprover/lean4:v4.36.0-rc2"
LEAN_VERSION = (
    "Lean (version 4.36.0-rc2, x86_64-unknown-linux-gnu, "
    "commit b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a, Release)"
)
MATHLIB_COMMIT = "527b85abc1b6f08038d22339005d98d5233dc7e8"
# SHA-256 of the compact, sorted JSON module list from the v0.1.1 replay.
BASELINE_CLOSURE = "1269300040a959dcccb0c28741d1f9e011f4af57bfe267477635ffcf4a21fa6e"
BASELINE_COUNT = 9112
MIN_MODULES = 4096
MAX_SHARDS = 32
RESULT = "c5-replay-attested-result.json"
SUMMARY = "c5-replay-attested-summary.json"
CHECKERS = ("C1 build", "C2 warnings as errors", "C3 sorry/admit", "C4 axioms", "C5 leanchecker")


class VerificationError(ValueError):
    pass


def require(condition: bool, message: str) -> None:
    if not condition:
        raise VerificationError(message)


def canonical(value) -> bytes:
    return (
        json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(",", ":"), allow_nan=False)
        + "\n"
    ).encode("utf-8")


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def is_int(value) -> bool:
    return type(value) is int


def parse_count(value) -> int:
    if isinstance(value, str):
        require(re.fullmatch(r"[1-9][0-9]*", value) is not None, f"invalid shard count: {value!r}")
        value = int(value)
    require(is_int(value) and 1 <= value <= MAX_SHARDS, f"shard count must be between 1 and {MAX_SHARDS}")
    return value


def parse_shard(value: str) -> tuple[int, int]:
    match = re.fullmatch(r"(0|[1-9][0-9]*)/([1-9][0-9]*)", value)
    require(match is not None, f"shard must be <index>/<total>, got {value!r}")
    index, total = int(match[1]), parse_count(match[2])
    require(index < total, f"shard index out of range: {value!r}")
    return index, total


def module_list(value, label: str) -> list[str]:
    require(isinstance(value, list), f"{label} is not a list")
    require(all(isinstance(m, str) and m for m in value), f"{label} contains an invalid module name")
    duplicates = [m for m, n in Counter(value).items() if n > 1]
    require(not duplicates, f"{label} contains duplicate modules: {duplicates[:5]}")
    return value


def closure_hash(modules: list[str]) -> str:
    ordered = sorted(module_list(modules, "closure"))
    return sha256(json.dumps(ordered, ensure_ascii=False, separators=(",", ":")).encode("utf-8"))


def partition(modules: list[str], index: int, total: int) -> list[str]:
    parse_count(total)
    require(is_int(index) and 0 <= index < total, "shard index out of range")
    ordered = sorted(module_list(modules, "closure"))
    return [module for position, module in enumerate(ordered) if position % total == index]


def execution_context() -> dict:
    """Identity shared by all jobs of one GitHub Actions run."""
    return {
        "repository": os.environ.get("GITHUB_REPOSITORY", ""),
        "commit": os.environ.get("GITHUB_SHA", ""),
        "workflow_ref": os.environ.get("GITHUB_WORKFLOW_REF", ""),
        "workflow_sha": os.environ.get("GITHUB_WORKFLOW_SHA", ""),
        "run_id": os.environ.get("GITHUB_RUN_ID", ""),
    }


def load_json(path: Path):
    def unique(pairs):
        out = {}
        for key, value in pairs:
            require(key not in out, f"{path}: duplicate JSON key {key!r}")
            out[key] = value
        return out

    def invalid(value):
        raise VerificationError(f"{path}: invalid JSON constant {value}")

    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique, parse_constant=invalid)


def load_shards(directory: Path, total: int) -> tuple[list[dict], dict[str, str]]:
    require(directory.is_dir(), f"missing shard directory: {directory}")
    expected = {f"c5-shard-{i}" for i in range(total)}
    entries = list(directory.iterdir())
    actual = {p.name for p in entries}
    require(
        actual == expected,
        f"shard artifacts differ: missing={sorted(expected - actual)}, unexpected={sorted(actual - expected)}",
    )
    shards, digests = [], {}
    for i in range(total):
        folder = directory / f"c5-shard-{i}"
        require(folder.is_dir() and not folder.is_symlink(), f"invalid shard directory: {folder}")
        files = list(folder.iterdir())
        path = folder / "shard.json"
        require(files == [path] and path.is_file() and not path.is_symlink(), f"unexpected files in {folder}")
        shard = load_json(path)
        require(isinstance(shard, dict), f"{path} is not an object")
        require(is_int(shard.get("shard_index")) and shard["shard_index"] == i, f"{path}: wrong shard index")
        shards.append(shard)
        digests[f"c5-shard-{i}/shard.json"] = sha256(path.read_bytes())
    return shards, digests


AGREEMENT = (
    "schema",
    "mode",
    "shard_count",
    "toolchain",
    "lean_version",
    "closure_sha256",
    "closure_count",
    "mathlib_commit",
    "dependencies",
    "dependency_oleans_sha256",
    "checker_files",
    "execution",
)


def merge(
    shards: list[dict],
    total: int,
    *,
    mode: str = "full",
    expected_closure: str | None = None,
    expected_count: int | None = None,
    expected_mathlib: str | None = None,
    expected_execution: dict | None = None,
    shard_digests: dict | None = None,
) -> tuple[dict, dict]:
    parse_count(total)
    require(mode in ("full", "dry-run"), f"unknown mode: {mode}")
    require(len(shards) == total, f"expected {total} shards, got {len(shards)}")
    by_index = {}
    for shard in shards:
        require(isinstance(shard, dict), "shard report is not an object")
        i = shard.get("shard_index")
        require(is_int(i) and 0 <= i < total, f"invalid shard index: {i!r}")
        require(i not in by_index, f"duplicate shard index: {i}")
        by_index[i] = shard
    require(set(by_index) == set(range(total)), "missing shard")
    ordered = [by_index[i] for i in range(total)]
    first = ordered[0]

    union: list[str] = []
    verdicts: list[dict] = []
    shard_summaries = []
    for i, shard in enumerate(ordered):
        label = f"shard {i}"
        for key in AGREEMENT:
            require(key in shard, f"{label}: missing {key}")
            require(
                canonical(shard[key]) == canonical(first[key]),
                f"{label}: {key} disagrees with shard 0",
            )
        require(shard["schema"] == SCHEMA, f"{label}: unknown schema")
        require(shard["mode"] == mode, f"{label}: mode is {shard['mode']!r}, expected {mode!r}")
        require(is_int(shard["shard_count"]) and shard["shard_count"] == total, f"{label}: wrong shard count")
        require(is_int(shard.get("exit_code")) and shard["exit_code"] == 0, f"{label}: nonzero or missing exit code")
        require(shard.get("status") == "pass", f"{label}: status is not pass")
        require(
            is_int(shard.get("flags_count")) and shard["flags_count"] == 0 and shard.get("flags") == [],
            f"{label}: flags are nonzero or missing",
        )
        require(
            is_int(shard.get("not_reached_count"))
            and shard["not_reached_count"] == 0
            and shard.get("not_reached") == [],
            f"{label}: not_reached is nonzero or missing",
        )
        require(shard.get("gap_import_unchecked") is False, f"{label}: gap_import_unchecked is not false")
        checkers = shard.get("checkers")
        require(isinstance(checkers, dict), f"{label}: missing checker results")
        for name in CHECKERS:
            require(checkers.get(name) == "pass", f"{label}: {name} did not pass")
        require(all(value == "pass" for value in checkers.values()), f"{label}: a checker did not pass")

        closure = module_list(shard.get("closure"), f"{label} closure")
        require(closure == sorted(closure), f"{label}: closure is not sorted")
        require(closure_hash(closure) == shard["closure_sha256"], f"{label}: closure hash does not match closure")
        require(
            is_int(shard["closure_count"]) and shard["closure_count"] == len(closure),
            f"{label}: closure count mismatch",
        )
        require(closure == first["closure"], f"{label}: closure differs from shard 0")

        assigned = module_list(shard.get("assigned_modules"), f"{label} assigned modules")
        require(assigned == partition(closure, i, total), f"{label}: assigned modules do not match deterministic partition")
        require(bool(assigned), f"{label}: empty shard")
        records = shard.get("verdicts")
        require(isinstance(records, list), f"{label}: missing verdicts")
        names = []
        for record in records:
            require(isinstance(record, dict), f"{label}: malformed verdict")
            require(
                set(record) == {"module", "verdict", "checker"},
                f"{label}: malformed verdict fields",
            )
            require(
                record["verdict"] == "pass" and record["checker"] == ["leanchecker"],
                f"{label}: module {record.get('module')!r} did not pass leanchecker",
            )
            names.append(record["module"])
        module_list(names, f"{label} verdicts")
        require(names == assigned, f"{label}: verdicts do not exactly cover assigned modules")
        union.extend(names)
        verdicts.extend(records)
        elapsed = shard.get("elapsed")
        require(
            type(elapsed) in (int, float) and elapsed >= 0 and elapsed < float("inf"),
            f"{label}: invalid elapsed time",
        )
        shard_summaries.append(
            {"shard_index": i, "modules": len(assigned), "elapsed": elapsed, "exit_code": shard["exit_code"]}
        )

    module_list(union, "merged replay")
    merged_modules = sorted(union)
    require(
        merged_modules == first["closure"],
        f"merged replay is incomplete: missing={sorted(set(first['closure']) - set(union))[:5]}",
    )
    digest = closure_hash(merged_modules)
    require(digest == first["closure_sha256"], "merged closure hash mismatch")
    if expected_closure is not None:
        require(digest == expected_closure, f"closure hash {digest} does not match expected {expected_closure}")
    if expected_count is not None:
        require(len(merged_modules) == expected_count, f"expected {expected_count} modules, got {len(merged_modules)}")

    if mode == "full":
        require(len(merged_modules) >= MIN_MODULES, f"only {len(merged_modules)} modules; need at least {MIN_MODULES}")
        require(first["toolchain"] == TOOLCHAIN, "unexpected toolchain")
        require(first["lean_version"] == LEAN_VERSION, "unexpected Lean version")
        require("MathlibProbe" in merged_modules, "MathlibProbe root was not replayed")
        for key in ("dependency_oleans_sha256",):
            require(
                isinstance(first[key], str) and re.fullmatch(r"[0-9a-f]{64}", first[key]) is not None,
                f"missing {key}",
            )
        require(isinstance(first["checker_files"], dict) and bool(first["checker_files"]), "missing checker digests")
        require(isinstance(first["dependencies"], dict) and bool(first["dependencies"]), "missing dependency commits")
        require(
            first["dependencies"].get("mathlib") == first["mathlib_commit"],
            "Mathlib dependency commit mismatch",
        )
        if first["mathlib_commit"] == MATHLIB_COMMIT:
            require(digest == BASELINE_CLOSURE, "closure differs from the pinned 9,112-module baseline")
            require(len(merged_modules) == BASELINE_COUNT, "module count differs from the pinned baseline")
    if expected_mathlib is not None:
        require(first["mathlib_commit"] == expected_mathlib, "Mathlib commit differs from the planned commit")
    if expected_execution is not None:
        require(first["execution"] == expected_execution, "shard reports belong to a different workflow run or commit")

    common = {
        "mode": mode,
        "status": "pass",
        "exit_code": 0,
        "scope": "C1-C5; C5 leanchecker replay",
        "toolchain": first["toolchain"],
        "lean_version": first["lean_version"],
        "mathlib_commit": first["mathlib_commit"],
        "dependencies": first["dependencies"],
        "dependency_oleans_sha256": first["dependency_oleans_sha256"],
        "checker_files": first["checker_files"],
        "execution": first["execution"],
        "partition": "sorted(modules)[position] -> position % shard_count",
        "shard_count": total,
        "closure_sha256": digest,
        "unique_c5_modules": len(merged_modules),
        "missing_count": 0,
        "duplicate_count": 0,
        "flags_count": 0,
        "not_reached_count": 0,
        "gap_import_unchecked": False,
        "shards": shard_summaries,
    }
    result = {
        "schema": "sorry-detect-c5-merged-v1",
        **common,
        "flags": [],
        "not_reached": [],
        "modules": merged_modules,
        "verdicts": sorted(verdicts, key=lambda record: record["module"]),
        "shard_sha256": shard_digests or {},
    }
    summary = {
        "schema": "sorry-detect-c5-merged-summary-v1",
        **common,
        "result_file": RESULT,
        "result_sha256": sha256(canonical(result)),
    }
    return result, summary


def write_merged(directory: Path, result: dict, summary: dict) -> None:
    directory.mkdir(parents=True, exist_ok=True)
    require(not any(directory.iterdir()), f"output directory is not empty: {directory}")
    (directory / RESULT).write_bytes(canonical(result))
    (directory / SUMMARY).write_bytes(canonical(summary))
    sums = "".join(f"{sha256((directory / name).read_bytes())}  {name}\n" for name in (RESULT, SUMMARY))
    (directory / "SHA256SUMS").write_text(sums, encoding="utf-8")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--shards-dir", type=Path, required=True)
    parser.add_argument("--shards", required=True)
    parser.add_argument("--out-dir", type=Path, required=True)
    parser.add_argument("--mode", choices=("full", "dry-run"), default="full")
    parser.add_argument("--mathlib-commit")
    parser.add_argument("--require-github-context", action="store_true")
    args = parser.parse_args(argv)
    try:
        total = parse_count(args.shards)
        shards, digests = load_shards(args.shards_dir, total)
        context = None
        if args.require_github_context:
            context = execution_context()
            require(all(context[k] for k in ("repository", "commit", "run_id")), "missing GitHub execution context")
        result, summary = merge(
            shards,
            total,
            mode=args.mode,
            expected_mathlib=args.mathlib_commit,
            expected_execution=context,
            shard_digests=digests,
        )
        write_merged(args.out_dir, result, summary)
    except (VerificationError, OSError, ValueError, TypeError, KeyError) as exc:
        print(f"C5 merge refused: {exc}", file=sys.stderr)
        return 1
    print(f"C5 merge passed: {summary['unique_c5_modules']} modules, {total} shards, mode={args.mode}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
