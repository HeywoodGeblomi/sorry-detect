#!/usr/bin/env python3
"""C5 replays dependency closures above 4096 modules in bounded, fail-closed chunks.

The CLI pipeline runs with build and checker subprocesses replaced, so these
tests need no Lean toolchain.
"""
from __future__ import annotations

import contextlib
import io
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))

import lean_integrity as li  # noqa: E402

OK = {"exit_code": 0, "stdout": "", "stderr": ""}


class ChunkedDependencyReplayTests(unittest.TestCase):
    def setUp(self) -> None:
        self.stack = contextlib.ExitStack()
        self.addCleanup(self.stack.close)
        self.root = Path(self.stack.enter_context(tempfile.TemporaryDirectory(prefix="sorry-detect-chunked-")))
        self.pkg = self.root / "pkg"
        self.pkg.mkdir()
        (self.pkg / "lakefile.toml").write_text('name = "pkg"\n')
        (self.pkg / "Top.lean").write_text("def top := 1\n")
        self.top = li.module_olean(self.pkg, "Top")
        self.top.parent.mkdir(parents=True, exist_ok=True)
        self.top.write_bytes(b"olean")
        self.sysroot = self.root / "sysroot"
        self.sysroot.mkdir()
        self.dep_olean = self.pkg / ".lake" / "packages" / "dep" / "Dep.olean"
        self.dep_olean.parent.mkdir(parents=True, exist_ok=True)
        self.dep_olean.write_bytes(b"olean")
        self.deps: list[str] = []
        self.calls: list[str] = []
        self.chunks: list[list[str]] = []
        self.scans: list[list[str]] = []
        self.replay_hook = None
        self.chunk_hook = None
        self.scan_hook = None
        self.fallback_status = "accept"
        self.original_check = li.check_leanchecker

        def patch(obj, name, **kwargs):
            return self.stack.enter_context(mock.patch.object(obj, name, **kwargs))

        patch(li.shutil, "which", return_value="/usr/bin/true")
        patch(li, "sandbox_preflight")
        patch(li, "build_modules", return_value={"status": "pass", "failures": [], "elapsed": 0.0})
        patch(li, "check_warnings", return_value={"status": "pass", "flags": [], "elapsed": 0.0})
        patch(li, "check_axioms", return_value={
            "status": "pass", "flags": [], "elapsed": 0.0, "rows": [], "histogram": {},
        })
        patch(li, "lean_version", return_value="test")
        patch(li, "_lean_sysroot", return_value=self.sysroot)
        self.probe = patch(li, "c5_exact_replay_lean", return_value="-- helper")
        patch(li, "proc_rss_available", return_value=True)
        patch(li, "run_at", side_effect=self.fake_scan)
        patch(li, "run_replay", side_effect=self.fake_replay)
        patch(li, "fallback_export_check", side_effect=self.fake_fallback)
        patch(li, "check_leanchecker", side_effect=self.record_chunk)

    def fake_scan(self, cwd, cmd, timeout):
        roots = list(cmd[5:])
        self.scans.append(roots)
        if self.scan_hook is not None:
            result = self.scan_hook(roots)
            if result is not None:
                return result
        lines = []
        if "Top" in roots:
            lines.append(f"Top\t{self.top}\t{self.deps[-1] if self.deps else ''}")
            for i, module in enumerate(self.deps):
                imported = self.deps[i - 1] if i else ""
                lines.append(f"{module}\t{self.dep_olean}\t{imported}")
        return {"exit_code": 0, "stdout": "\n".join(lines), "stderr": "", "timeout": False}

    def fake_replay(self, cwd, cmd, timeout, mem_mb=0):
        self.assertEqual(len(cmd), 6)
        module = cmd[-1]
        self.calls.append(module)
        self.assertEqual(timeout, 17)
        self.assertEqual(mem_mb, 512)
        if self.replay_hook is not None:
            result = self.replay_hook(module)
            if result is not None:
                return result
        return dict(OK)

    def fake_fallback(self, package, module, timeout, mem_mb=0):
        return {
            "status": self.fallback_status,
            "kernels": {
                name: {"status": self.fallback_status}
                for name in li.C5_FALLBACK_KERNELS
            },
        }

    def record_chunk(self, package, modules, *args, **kwargs):
        self.chunks.append(list(modules))
        if self.chunk_hook is not None:
            return self.chunk_hook(package, modules, *args, **kwargs)
        return self.original_check(package, modules, *args, **kwargs)

    def run_cli(self, count=4100):
        self.deps = [f"Dep.M{i}" for i in range(count)]
        out = self.root / "result.json"
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            code = li.main([
                "--package", str(self.pkg), "--roots", "Top",
                "--replay-mem-mb", "512", "--replay-timeout", "17",
                "--json", str(out),
            ])
        return code, json.loads(out.read_text())

    def assert_gap(self, code, result, missing, reason=None):
        self.assertEqual(code, 2)
        self.assertEqual(result["status"], "gap-import-unchecked")
        self.assertEqual(result["checkers"]["C5 leanchecker"]["status"], "gap-import-unchecked")
        self.assertTrue(result["gap_import_unchecked"])
        actual = [item["module"] for item in result["not_reached"]]
        self.assertEqual(actual, list(missing))
        replayed = [entry["module"] for entry in result["c5_replay"]["replayed"]]
        self.assertEqual(replayed, [m for m in self.deps + ["Top"] if m not in set(missing)])
        if reason is not None:
            self.assertEqual({item["reason"] for item in result["not_reached"]}, {reason})

    def test_more_than_4096_dependencies_are_all_replayed_in_bounded_chunks(self):
        capped = {"exit_code": -9, "stdout": "", "stderr": "", "memory_limit_exceeded": True}
        self.replay_hook = lambda m: dict(capped) if m == "Dep.M4096" else None
        code, result = self.run_cli(5000)
        expected = self.deps + ["Top"]
        self.assertEqual(code, 0)
        self.assertEqual(result["status"], "pass")
        self.assertEqual(result["not_reached"], [])
        self.assertFalse(result["gap_import_unchecked"])
        self.assertEqual(self.calls, expected)
        self.assertEqual(result["c5_replay"]["modules"], expected)
        self.assertEqual([m for chunk in self.chunks for m in chunk], expected)
        self.assertGreater(len(self.chunks), 1)
        for chunk in self.chunks:
            self.assertLessEqual(len(chunk), li.C5_DEPENDENCY_CHUNK_SIZE)
            self.assertLessEqual(len(chunk), 4096)
            self.assertLessEqual(sum(li.c5_arg_size(m) for m in chunk), li.C5_CHUNK_ARG_BYTES)
        self.assertEqual(
            result["c5_replay"]["replayed"],
            [
                {"module": m, "checker": ["con-leche", "con-ron"] if m == "Dep.M4096" else ["leanchecker"]}
                for m in expected
            ],
        )
        self.assertEqual(set(result["c5_replay"]), {"modules", "replayed", "fallback", "limits"})
        self.assertEqual([f["module"] for f in result["c5_replay"]["fallback"]], ["Dep.M4096"])
        self.assertEqual(self.probe.call_count, 1)

    def test_4096_dependencies_keep_the_existing_single_pass(self):
        code, result = self.run_cli(4096)
        self.assertEqual(code, 0)
        self.assertEqual(result["status"], "pass")
        self.assertEqual(self.chunks, [self.deps + ["Top"]])
        self.assertEqual(set(result["c5_replay"]), {"modules", "replayed", "limits"})

    def test_4097_dependencies_use_chunked_replay(self):
        code, result = self.run_cli(4097)
        self.assertEqual(code, 0)
        self.assertEqual(len(result["c5_replay"]["replayed"]), 4098)
        self.assertGreater(len(self.chunks), 1)

    def test_module_timeout_and_load_failure_fail_closed(self):
        def hook(module):
            if module == "Dep.M256":
                return {"exit_code": None, "stdout": "", "stderr": "TIMEOUT", "timeout": True}
            if module == "Dep.M4099":
                return {"exit_code": None, "stdout": "", "stderr": "cannot start", "start_error": True}
            return None

        self.replay_hook = hook
        code, result = self.run_cli()
        self.assert_gap(code, result, ["Dep.M256", "Dep.M4099"])
        self.assertEqual(
            [item["reason"] for item in result["not_reached"]],
            ["timeout", "start_error"],
        )
        self.assertTrue(all(item["dependency"] for item in result["not_reached"]))
        # Later modules are still checked, as in the existing replay path.
        self.assertEqual(self.calls, self.deps + ["Top"])

    def test_inconclusive_fallback_fails_closed(self):
        self.fallback_status = "inconclusive"
        self.replay_hook = lambda m: (
            {"exit_code": -9, "stdout": "", "stderr": "", "memory_limit_exceeded": True}
            if m == "Dep.M4096" else None
        )
        code, result = self.run_cli()
        self.assert_gap(code, result, ["Dep.M4096"], "memory_limit")

    def test_chunk_exception_preserves_partial_progress_and_fails_closed(self):
        def hook(module):
            if module == "Dep.M300":
                raise OSError("chunk crashed")
            return None

        self.replay_hook = hook
        code, result = self.run_cli()
        # Chunk 1 is Dep.M256 through Dep.M511.
        self.assert_gap(code, result, self.deps[300:512], "dependency_replay_error")
        self.assertIn("Dep.M512", self.calls)

    def test_chunk_timeout_exception_fails_closed(self):
        def hook(package, modules, *args, **kwargs):
            if modules[0] == "Dep.M4096":
                raise subprocess.TimeoutExpired(["leanchecker"], 17)
            return self.original_check(package, modules, *args, **kwargs)

        self.chunk_hook = hook
        code, result = self.run_cli()
        self.assert_gap(code, result, self.deps[4096:], "timeout")

    def test_silently_omitted_module_fails_closed(self):
        def hook(package, modules, *args, **kwargs):
            result = self.original_check(package, modules, *args, **kwargs)
            result["replayed"] = [e for e in result["replayed"] if e["module"] != "Dep.M700"]
            return result

        self.chunk_hook = hook
        code, result = self.run_cli()
        self.assert_gap(code, result, ["Dep.M700"], "dependency_replay_incomplete")

    def test_stopped_chunk_iteration_fails_closed(self):
        original = li.c5_module_chunks

        def truncated(modules):
            iterator = iter(original(modules))
            first = next(iterator, None)
            if first is not None:
                yield first

        with mock.patch.object(li, "c5_module_chunks", side_effect=truncated):
            code, result = self.run_cli()
        self.assert_gap(code, result, self.deps[256:], "dependency_replay_incomplete")

    def test_chunk_iteration_error_fails_closed(self):
        original = li.c5_module_chunks

        def broken(modules):
            for i, chunk in enumerate(original(modules)):
                if i == 1:
                    raise RuntimeError("iteration failed")
                yield chunk

        with mock.patch.object(li, "c5_module_chunks", side_effect=broken):
            code, result = self.run_cli()
        self.assert_gap(code, result, self.deps[256:] + ["Top"], "dependency_replay_error")

    def test_invalid_checker_provenance_fails_closed(self):
        def hook(package, modules, *args, **kwargs):
            result = self.original_check(package, modules, *args, **kwargs)
            for entry in result["replayed"]:
                if entry["module"] == "Dep.M10":
                    entry["checker"] = []
                elif entry["module"] == "Dep.M4096":
                    entry["checker"] = ["unknown"]
            return result

        self.chunk_hook = hook
        code, result = self.run_cli()
        self.assert_gap(code, result, ["Dep.M10", "Dep.M4096"], "dependency_replay_incomplete")

    def test_malformed_chunk_result_fails_closed(self):
        def hook(package, modules, *args, **kwargs):
            if modules[0] == "Dep.M0":
                return None
            return self.original_check(package, modules, *args, **kwargs)

        self.chunk_hook = hook
        code, result = self.run_cli()
        self.assert_gap(code, result, self.deps[:256], "dependency_replay_error")

    def test_inconsistent_chunk_status_fails_closed(self):
        def hook(package, modules, *args, **kwargs):
            result = self.original_check(package, modules, *args, **kwargs)
            if modules[0] == "Dep.M0":
                result["status"] = "infra_error"
            return result

        self.chunk_hook = hook
        code, result = self.run_cli()
        self.assert_gap(code, result, self.deps[:256], "dependency_replay_error")

    def test_helper_initialization_failure_fails_closed(self):
        self.probe.side_effect = OSError("probe failed")
        code, result = self.run_cli()
        self.assert_gap(code, result, self.deps + ["Top"], "dependency_replay_error")
        self.assertEqual(self.calls, [])

    def test_missing_dependency_olean_fails_closed(self):
        self.dep_olean.unlink()
        code, result = self.run_cli(4097)
        self.assert_gap(code, result, self.deps, "missing_olean")

    def test_kernel_rejection_in_later_chunk_remains_a_flag(self):
        self.replay_hook = lambda m: (
            {"exit_code": 1, "stdout": "", "stderr": "(kernel) declaration type mismatch 'x'"}
            if m == "Dep.M4099" else None
        )
        code, result = self.run_cli()
        self.assertEqual(code, 1)
        self.assertEqual(result["status"], "flag")
        self.assertEqual([f["module"] for f in result["flags"]], ["Dep.M4099"])
        self.assertIn(
            {"module": "Dep.M4099", "checker": ["leanchecker"]},
            result["c5_replay"]["replayed"],
        )

    def test_chunk_byte_limit_splits_long_module_names(self):
        names = [f"Dep.M{i}" + "x" * 1000 for i in range(300)]
        chunks = list(li.c5_module_chunks(names))
        self.assertEqual([m for chunk in chunks for m in chunk], names)
        self.assertGreater(len(chunks), 2)
        for chunk in chunks:
            self.assertLessEqual(len(chunk), li.C5_DEPENDENCY_CHUNK_SIZE)
            self.assertLessEqual(sum(li.c5_arg_size(m) for m in chunk), li.C5_CHUNK_ARG_BYTES)

    def test_oversized_module_name_fails_closed(self):
        huge = "Dep." + "x" * li.C5_CHUNK_ARG_BYTES
        with contextlib.redirect_stderr(io.StringIO()):
            result = li.check_leanchecker_chunked(
                self.pkg, [huge], ["Top"], selected=["Top"],
                mem_mb=512, timeout=17,
                dependency_oleans={huge: self.dep_olean},
            )
        self.assertEqual(result["status"], "gap-import-unchecked")
        self.assertEqual(result["replayed"], [{"module": "Top", "checker": ["leanchecker"]}])
        self.assertEqual(
            [(e["module"], e["reason"]) for e in result["not_reached"]],
            [(huge, "dependency_replay_limit")],
        )
        self.assertNotIn(huge, self.calls)

    def graph_for_roots(self, roots):
        lines = []
        for root in roots:
            dep = "Dep." + root
            lines.append(f"{root}\t{self.top}\t{dep}")
            lines.append(f"{dep}\t{self.dep_olean}\t")
        return {"exit_code": 0, "stdout": "\n".join(lines), "stderr": "", "timeout": False}

    def test_large_import_graph_scan_is_split_by_count_and_bytes(self):
        roots = [f"Local.M{i}" for i in range(4200)]
        self.scan_hook = self.graph_for_roots
        deps, paths, problems = li.c5_dependency_modules(self.pkg, roots)
        self.assertEqual(problems, [])
        self.assertEqual(deps, ["Dep." + root for root in roots])
        self.assertEqual(set(paths), set(deps))
        self.assertGreater(len(self.scans), 1)
        self.assertEqual([m for scan in self.scans for m in scan], roots)
        for scan in self.scans:
            self.assertLessEqual(len(scan), li.C5_DEPENDENCY_CHUNK_SIZE)
            self.assertLessEqual(sum(li.c5_arg_size(m) for m in scan), li.C5_CHUNK_ARG_BYTES)

    def test_failed_import_graph_chunk_fails_closed(self):
        roots = [f"Local.M{i}" for i in range(4200)]

        def scan(chunk):
            if chunk[0] == "Local.M256":
                return {"exit_code": None, "stdout": "", "stderr": "TIMEOUT", "timeout": True}
            return self.graph_for_roots(chunk)

        self.scan_hook = scan
        deps, paths, problems = li.c5_dependency_modules(self.pkg, roots)
        self.assertEqual(
            [(p["module"], p["reason"]) for p in problems],
            [("Local.M256", "dependency_scan_failed")],
        )
        self.assertIn("Dep.Local.M0", deps)
        self.assertIn("Dep.Local.M512", deps)
        self.assertNotIn("Dep.Local.M256", deps)
        with contextlib.redirect_stderr(io.StringIO()):
            result = li.check_leanchecker_chunked(
                self.pkg, deps, ["Top"], selected=["Top"],
                mem_mb=512, timeout=17, dependency_oleans=paths, unchecked=problems,
            )
        self.assertEqual(result["status"], "gap-import-unchecked")
        self.assertEqual([e["module"] for e in result["not_reached"]], ["Local.M256"])

    def test_conflicting_import_graph_chunks_fail_closed(self):
        roots = [f"Local.M{i}" for i in range(4200)]

        def scan(chunk):
            result = self.graph_for_roots(chunk)
            path = self.dep_olean if chunk[0] == roots[0] else self.top
            result["stdout"] += f"\nShared\t{path}\t"
            return result

        self.scan_hook = scan
        _, _, problems = li.c5_dependency_modules(self.pkg, roots)
        self.assertTrue(problems)
        self.assertEqual({p["reason"] for p in problems}, {"dependency_scan_failed"})
        self.assertEqual({p["module"] for p in problems}, {"Shared"})


if __name__ == "__main__":
    unittest.main()
