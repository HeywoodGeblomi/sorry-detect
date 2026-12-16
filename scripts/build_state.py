#!/usr/bin/env python3
"""Hash the package ``.olean`` tree that several checkers have to share.

``lake check --paranoid``, the ind-models export, and C7 all have to see the
same bytes. A mismatch is a failed bind, not a pass.
"""
from __future__ import annotations

import hashlib
import os
import tempfile
from pathlib import Path


def _skip_dir(rel_parts: tuple[str, ...]) -> bool:
    if not rel_parts:
        return False
    if rel_parts[0] in {".git"}:
        return True
    # Dependency checkouts are not the candidate's build products.
    if rel_parts[0] == ".lake" and len(rel_parts) > 1 and rel_parts[1] == "packages":
        return True
    return False


def iter_oleans(package: Path):
    package = package.resolve()
    for dirpath, dirnames, filenames in os.walk(package):
        rel = Path(dirpath).resolve().relative_to(package)
        parts = rel.parts
        if _skip_dir(parts):
            dirnames.clear()
            continue
        dirnames[:] = [name for name in dirnames if name != ".git"]
        if parts == (".lake",) and "packages" in dirnames:
            dirnames.remove("packages")
        for name in filenames:
            if ".olean" in name and not name.endswith(".hash"):
                yield Path(dirpath) / name


def olean_tree_sha256(package: Path) -> tuple[str, int]:
    """SHA-256 over sorted relative paths and file contents."""
    package = package.resolve()
    files = sorted(iter_oleans(package), key=lambda path: path.relative_to(package).as_posix())
    digest = hashlib.sha256()
    for path in files:
        rel = path.relative_to(package).as_posix()
        file_digest = hashlib.sha256(path.read_bytes()).hexdigest()
        digest.update(rel.encode())
        digest.update(b"\0")
        digest.update(file_digest.encode())
        digest.update(b"\n")
    return digest.hexdigest(), len(files)


def same_build_state(before: str, after: str, before_n: int, after_n: int) -> tuple[bool, str]:
    if before_n == 0 or after_n == 0:
        return False, "no oleans to bind the passes to one build"
    if before != after or before_n != after_n:
        return (
            False,
            f"olean tree changed ({before_n} files {before} -> {after_n} files {after})",
        )
    return True, ""


def self_test() -> int:
    failures: list[str] = []

    def expect(cond: bool, message: str) -> None:
        if not cond:
            failures.append(message)

    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        olean = root / ".lake" / "build" / "lib" / "lean" / "A.olean"
        olean.parent.mkdir(parents=True)
        olean.write_bytes(b"olean-v1")
        dep = root / ".lake" / "packages" / "dep" / "B.olean"
        dep.parent.mkdir(parents=True)
        dep.write_bytes(b"dependency")
        before, before_n = olean_tree_sha256(root)
        expect(before_n == 1, "dependency oleans are not part of the candidate tree")
        ok, _reason = same_build_state(before, before, before_n, before_n)
        expect(ok, "an unchanged tree matches")
        # Mutate one byte between passes. This is the bind failure.
        olean.write_bytes(b"olean-v2")
        after, after_n = olean_tree_sha256(root)
        expect(before != after, "mutating an olean changes the tree hash")
        ok, reason = same_build_state(before, after, before_n, after_n)
        expect(not ok and "changed" in reason, "a mutated olean is not the same build")
        empty, empty_n = olean_tree_sha256(root / "missing")
        # missing path: walk of a non-existent directory yields nothing
        ghost = root / "ghost"
        ghost.mkdir()
        empty, empty_n = olean_tree_sha256(ghost)
        ok, reason = same_build_state(empty, empty, empty_n, empty_n)
        expect(not ok and "no oleans" in reason, "an empty olean tree does not bind")

    if failures:
        for failure in failures:
            print(f"BUILD_STATE_SELF_TEST {failure}")
        return 1
    print("BUILD_STATE_SELF_TEST ok")
    return 0


if __name__ == "__main__":
    raise SystemExit(self_test())
