#!/usr/bin/env python3
"""Hash the oleans several checkers have to share.

The digest covers the candidate ``.lake/build`` tree and the ``.olean`` files
under ``.lake/packages``. ``lake check --paranoid``, the ind-models export,
and C7 all have to see the same bytes. A mismatch is a failed bind, not a pass.
The sandbox also mounts ``.lake/packages`` read-only so a later pass cannot
rewrite a dependency olean.
"""
from __future__ import annotations

import hashlib
import os
import tempfile
from pathlib import Path


def _skip_dir(rel_parts: tuple[str, ...]) -> bool:
    return bool(rel_parts) and rel_parts[0] == ".git"


def iter_oleans(package: Path):
    package = package.resolve()
    for dirpath, dirnames, filenames in os.walk(package):
        rel = Path(dirpath).resolve().relative_to(package)
        if _skip_dir(rel.parts):
            dirnames.clear()
            continue
        dirnames[:] = [name for name in dirnames if name != ".git"]
        for name in filenames:
            if ".olean" in name and not name.endswith(".hash"):
                yield Path(dirpath) / name


def olean_kind(package: Path, path: Path) -> str:
    rel = path.resolve().relative_to(package.resolve()).as_posix()
    if rel.startswith(".lake/packages/"):
        return "dependency"
    return "candidate"


def mutate_one_olean(package: Path, kind: str) -> Path:
    """Flip one byte of one olean. ``kind`` is ``candidate`` or ``dependency``."""
    package = package.resolve()
    files = [path for path in iter_oleans(package) if olean_kind(package, path) == kind]
    if not files:
        raise SystemExit(f"no {kind} olean to mutate under {package}")
    target = sorted(files, key=lambda path: path.relative_to(package).as_posix())[0]
    data = bytearray(target.read_bytes() or b"\x00")
    data[-1] ^= 0xFF
    target.write_bytes(bytes(data))
    return target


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
        expect(before_n == 2, "dependency oleans are in the digest")
        ok, _reason = same_build_state(before, before, before_n, before_n)
        expect(ok, "an unchanged tree matches")
        # Mutate one candidate byte between passes.
        olean.write_bytes(b"olean-v2")
        after, after_n = olean_tree_sha256(root)
        expect(before != after, "mutating an olean changes the tree hash")
        ok, reason = same_build_state(before, after, before_n, after_n)
        expect(not ok and "changed" in reason, "a mutated olean is not the same build")
        # Restore the candidate and mutate only the dependency.
        olean.write_bytes(b"olean-v1")
        restored, _ = olean_tree_sha256(root)
        expect(restored == before, "restoring the candidate restores the digest")
        mutate_one_olean(root, "dependency")
        dep_after, dep_n = olean_tree_sha256(root)
        expect(dep_after != before and dep_n == before_n, "mutating a dependency olean changes the digest")
        ok, reason = same_build_state(before, dep_after, before_n, dep_n)
        expect(not ok and "changed" in reason, "a mutated dependency olean is not the same build")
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
