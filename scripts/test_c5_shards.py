#!/usr/bin/env python3
"""Lightweight tests for sharded C5 replay and verified merging."""
from __future__ import annotations

import contextlib
import copy
import io
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import c5_shard_merge as cm  # noqa: E402
import c5_shard_replay as cr  # noqa: E402
import lean_integrity as li  # noqa: E402
import test_chunked_dependency_replay as fixture  # noqa: E402


def full_shards(total=8, count=4100):
    modules = ["MathlibProbe"] + [f"Mathlib.M{i:04d}" for i in range(count - 1)]
    shards = []
    for i in range(total):
        shard = cr.synthetic_shard(modules, i, total)
        shard.update(
            mode="full",
            mathlib_commit="a" * 40,
            dependencies={"mathlib": "a" * 40},
            dependency_oleans_sha256="b" * 64,
            checker_files={"scripts/lean_integrity.py": "c" * 64},
        )
        shards.append(shard)
    return shards


class PartitionTests(unittest.TestCase):
    def test_partition_is_deterministic_complete_and_disjoint(self):
        modules = [f"M{i:03d}" for i in range(101)]
        for total in (1, 2, 3, 8, 32):
            parts = [cm.partition(list(reversed(modules)), i, total) for i in range(total)]
            self.assertEqual(parts, [cm.partition(modules, i, total) for i in range(total)])
            flat = [m for part in parts for m in part]
            self.assertEqual(sorted(flat), sorted(modules))
            self.assertEqual(len(flat), len(set(flat)))
            self.assertLessEqual(max(map(len, parts)) - min(map(len, parts)), 1)

    def test_invalid_shard_specs(self):
        for spec in ("", "8/8", "-1/8", "0/0", "0/33", "1", "01/8", "a/8", "0/8/9"):
            with self.subTest(spec=spec), self.assertRaises(cm.VerificationError):
                cm.parse_shard(spec)
        self.assertEqual(cm.parse_shard("7/8"), (7, 8))

    def test_duplicate_closure_rejected(self):
        with self.assertRaises(cm.VerificationError):
            cm.partition(["A", "A"], 0, 1)


class MergeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.base = full_shards()

    def setUp(self):
        self.shards = copy.deepcopy(self.base)
        self.tmp = tempfile.TemporaryDirectory(prefix="c5-merge-test-")
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)

    def assert_refused(self, pattern=None, **kwargs):
        with self.assertRaisesRegex(cm.VerificationError, pattern or ".*"):
            cm.merge(self.shards, 8, **kwargs)

    def save(self):
        directory = self.root / "shards"
        for i, shard in enumerate(self.shards):
            folder = directory / f"c5-shard-{i}"
            folder.mkdir(parents=True, exist_ok=True)
            (folder / "shard.json").write_bytes(cm.canonical(shard))
        return directory

    def test_valid_eight_shard_merge_is_canonical(self):
        result, summary = cm.merge(self.shards, 8)
        reverse, reverse_summary = cm.merge(list(reversed(self.shards)), 8)
        self.assertEqual(cm.canonical(result), cm.canonical(reverse))
        self.assertEqual(summary, reverse_summary)
        self.assertEqual(summary["unique_c5_modules"], 4100)
        self.assertEqual(result["modules"], sorted(set(result["modules"])))
        self.assertEqual(summary["flags_count"], 0)
        self.assertEqual(summary["not_reached_count"], 0)
        self.assertIs(summary["gap_import_unchecked"], False)

        directory = self.save()
        out = self.root / "out"
        code = cm.main(["--shards-dir", str(directory), "--shards", "8", "--out-dir", str(out)])
        self.assertEqual(code, 0)
        self.assertEqual({p.name for p in out.iterdir()}, {cm.RESULT, cm.SUMMARY, "SHA256SUMS"})
        check = subprocess.run(["sha256sum", "--check", "SHA256SUMS"], cwd=out, capture_output=True, text=True)
        self.assertEqual(check.returncode, 0, check.stdout + check.stderr)
        self.assertEqual(cm.load_json(out / cm.SUMMARY)["result_sha256"], cm.sha256((out / cm.RESULT).read_bytes()))

    def test_missing_shard(self):
        directory = self.save()
        (directory / "c5-shard-3" / "shard.json").unlink()
        (directory / "c5-shard-3").rmdir()
        with self.assertRaisesRegex(cm.VerificationError, "missing"):
            cm.load_shards(directory, 8)
        self.shards.pop(3)
        self.assert_refused("expected 8 shards")

    def test_duplicate_shard(self):
        self.shards[3] = copy.deepcopy(self.shards[2])
        self.assert_refused("duplicate shard")

    def test_duplicate_module(self):
        self.shards[1]["verdicts"].append(copy.deepcopy(self.shards[1]["verdicts"][0]))
        self.assert_refused("duplicate")

    def test_missing_module(self):
        self.shards[2]["verdicts"].pop()
        self.assert_refused("do not exactly cover")

    def test_reassigned_module(self):
        self.shards[0]["assigned_modules"][0] = self.shards[1]["assigned_modules"][0]
        self.assert_refused()

    def test_mismatched_closure_hash(self):
        self.shards[4]["closure_sha256"] = "0" * 64
        self.assert_refused("closure_sha256 disagrees")

    def test_consistently_wrong_closure_hash(self):
        for shard in self.shards:
            shard["closure_sha256"] = "0" * 64
        self.assert_refused("closure hash does not match")

    def test_expected_closure_hash(self):
        self.assert_refused("does not match expected", expected_closure="1" * 64)

    def test_nonzero_flags(self):
        self.shards[0]["flags_count"] = 1
        self.assert_refused("flags")
        self.shards[0]["flags_count"] = 0
        self.shards[0]["flags"] = [{"checker": "C5", "detail": "rejected"}]
        self.assert_refused("flags")

    def test_unchecked_modules(self):
        for key, value in (
            ("not_reached_count", 1),
            ("not_reached", [{"module": "Mathlib.M0000"}]),
            ("gap_import_unchecked", True),
            ("gap_import_unchecked", None),
        ):
            with self.subTest(key=key, value=value):
                self.shards = copy.deepcopy(self.base)
                self.shards[0][key] = value
                self.assert_refused()

    def test_failed_exit_and_verdict(self):
        for value in (1, 2, False, None):
            with self.subTest(exit_code=value):
                self.shards = copy.deepcopy(self.base)
                self.shards[0]["exit_code"] = value
                self.assert_refused("exit code")
        self.shards = copy.deepcopy(self.base)
        self.shards[0]["verdicts"][0]["verdict"] = "flag"
        self.assert_refused("did not pass leanchecker")
        self.shards = copy.deepcopy(self.base)
        self.shards[0]["verdicts"][0]["checker"] = ["con-leche", "con-ron"]
        self.assert_refused("did not pass leanchecker")

    def test_inconsistent_environment(self):
        for key in (
            "toolchain", "lean_version", "mathlib_commit", "dependencies",
            "dependency_oleans_sha256", "checker_files", "execution", "shard_count",
        ):
            with self.subTest(key=key):
                self.shards = copy.deepcopy(self.base)
                self.shards[5][key] = "different"
                self.assert_refused(key)

    def test_wrong_toolchain_on_every_shard(self):
        for shard in self.shards:
            shard["toolchain"] = "leanprover/lean4:v4.37.0"
        self.assert_refused("unexpected toolchain")

    def test_wrong_execution_context(self):
        self.assert_refused("different workflow run", expected_execution={"run_id": "other"})

    def test_too_small_full_closure(self):
        self.shards = full_shards(count=100)
        self.assert_refused("need at least")

    def test_pinned_baseline_is_enforced(self):
        for shard in self.shards:
            shard["mathlib_commit"] = cm.MATHLIB_COMMIT
            shard["dependencies"] = {"mathlib": cm.MATHLIB_COMMIT}
        self.assert_refused("pinned 9,112-module baseline")

    def test_dry_run_cannot_be_merged_as_full(self):
        shards = [cr.synthetic_shard([f"M{i}" for i in range(16)], i, 8) for i in range(8)]
        with self.assertRaises(cm.VerificationError):
            cm.merge(shards, 8)
        result, _ = cm.merge(shards, 8, mode="dry-run")
        self.assertEqual(result["mode"], "dry-run")

    def test_failed_cli_writes_no_output(self):
        self.shards[0]["flags_count"] = 2
        directory = self.save()
        out = self.root / "out"
        with contextlib.redirect_stderr(io.StringIO()):
            code = cm.main(["--shards-dir", str(directory), "--shards", "8", "--out-dir", str(out)])
        self.assertEqual(code, 1)
        self.assertFalse(out.exists())

    def test_duplicate_json_keys_rejected(self):
        path = self.root / "bad.json"
        path.write_text('{"exit_code": 1, "exit_code": 0}')
        with self.assertRaisesRegex(cm.VerificationError, "duplicate JSON key"):
            cm.load_json(path)


class WrapperTests(unittest.TestCase):
    def setUp(self):
        self.fx = fixture.ChunkedDependencyReplayTests(methodName="runTest")
        self.fx.setUp()
        self.addCleanup(self.fx.doCleanups)
        (self.fx.pkg / "lean-toolchain").write_text(cm.TOOLCHAIN + "\n")
        self.fx.replay_hook = None

        def replay(cwd, cmd, timeout, mem_mb=0):
            module = cmd[-1]
            self.fx.calls.append(module)
            if self.fx.replay_hook is not None:
                result = self.fx.replay_hook(module)
                if result is not None:
                    return result
            return dict(fixture.OK)

        patcher = mock.patch.object(li, "run_replay", side_effect=replay)
        patcher.start()
        self.addCleanup(patcher.stop)
        # Use the real function signatures, as the production workflow does.
        original = mock.patch.object(li, "check_leanchecker", self.fx.original_check)
        original.start()
        self.addCleanup(original.stop)

    def run_shard(self, index, total):
        output = self.fx.root / f"shard-{index}.json"
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            code = cr.run_shard(
                self.fx.pkg, f"{index}/{total}", output,
                root="Top", verify_dependencies=False, checker=li,
            )
        return code, cm.load_json(output)

    def exercise(self, count):
        self.fx.deps = [f"Dep.M{i}" for i in range(count)]
        original_chunked, original_single = li.check_leanchecker_chunked, li.check_leanchecker
        reports = []
        for i in range(2):
            code, report = self.run_shard(i, 2)
            self.assertEqual(code, 0, report.get("error") or report.get("flags"))
            reports.append(report)
        expected = sorted(self.fx.deps + ["Top"])
        self.assertEqual(sorted(self.fx.calls), expected)
        self.assertEqual(len(self.fx.calls), len(set(self.fx.calls)))
        for i, report in enumerate(reports):
            self.assertEqual(report["assigned_modules"], cm.partition(expected, i, 2))
            self.assertEqual(report["closure_sha256"], cm.closure_hash(expected))
            report["mode"] = "dry-run"
        result, _ = cm.merge(reports, 2, mode="dry-run")
        self.assertEqual(result["modules"], expected)
        self.assertIs(li.check_leanchecker_chunked, original_chunked)
        self.assertIs(li.check_leanchecker, original_single)

    def test_large_closure_through_existing_pipeline(self):
        self.exercise(4100)

    def test_small_closure_through_existing_pipeline(self):
        self.exercise(5)

    def test_rejection_and_timeout_fail_shard(self):
        self.fx.deps = [f"Dep.M{i}" for i in range(5)]
        self.fx.replay_hook = lambda module: (
            {"exit_code": 1, "stdout": "", "stderr": "(kernel) declaration type mismatch"}
            if module == "Dep.M0" else None
        )
        index = sorted(self.fx.deps + ["Top"]).index("Dep.M0") % 2
        code, report = self.run_shard(index, 2)
        self.assertNotEqual(code, 0)
        self.assertEqual(report["status"], "fail")
        self.assertGreater(report["flags_count"], 0)

        self.fx.replay_hook = lambda module: (
            {"exit_code": -9, "stdout": "", "stderr": "", "timeout": True}
            if module == "Dep.M0" else None
        )
        code, report = self.run_shard(index, 2)
        self.assertNotEqual(code, 0)
        self.assertGreater(report["not_reached_count"], 0)
        self.assertTrue(report["gap_import_unchecked"])

    def test_dependency_scan_failure_fails_every_shard(self):
        self.fx.deps = ["Dep.M0", "Dep.M1"]
        self.fx.scan_hook = lambda roots: {"exit_code": 1, "stdout": "", "stderr": "scan failed", "timeout": False}
        for i in range(2):
            code, report = self.run_shard(i, 2)
            self.assertNotEqual(code, 0)
            self.assertEqual(report["status"], "fail")

    def test_baseline_mismatch_stops_before_replay(self):
        self.fx.deps = ["Dep.M0", "Dep.M1"]
        output = self.fx.root / "mismatch.json"
        with mock.patch.object(cr, "dependency_commits", return_value={"mathlib": cm.MATHLIB_COMMIT}):
            with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
                code = cr.run_shard(self.fx.pkg, "0/1", output, root="Top", checker=li)
        self.assertNotEqual(code, 0)
        self.assertEqual(self.fx.calls, [])
        self.assertIn("differs from the pinned baseline", cm.load_json(output)["error"])


class ConfigurationTests(unittest.TestCase):
    def test_probe_is_pinned(self):
        import tomllib

        lake = tomllib.loads((cr.PROBE / "lakefile.toml").read_text())
        manifest = json.loads((cr.PROBE / "lake-manifest.json").read_text())
        self.assertEqual(lake["require"][0]["rev"], cm.MATHLIB_COMMIT)
        self.assertEqual(manifest["packages"][0]["rev"], cm.MATHLIB_COMMIT)
        self.assertEqual((cr.PROBE / "lean-toolchain").read_text().strip(), cm.TOOLCHAIN)
        self.assertEqual(cr.resolve_mathlib(""), cm.MATHLIB_COMMIT)
        with self.assertRaises(cm.VerificationError):
            cr.resolve_mathlib("--upload-pack=bad")

    def test_prepare_alternate_commit(self):
        with tempfile.TemporaryDirectory() as tmp:
            default = Path(tmp) / "default"
            alternate = Path(tmp) / "alternate"
            cr.prepare(default, cm.MATHLIB_COMMIT)
            cr.prepare(alternate, "a" * 40)
            self.assertTrue((default / "lake-manifest.json").is_file())
            self.assertFalse((alternate / "lake-manifest.json").exists())
            self.assertIn("a" * 40, (alternate / "lakefile.toml").read_text())

    def test_dependency_digest_detects_changes(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "A.olean"
            path.write_bytes(b"one")
            before = cr.dependency_digest({"A": path})
            path.write_bytes(b"two")
            self.assertNotEqual(before, cr.dependency_digest({"A": path}))

    def test_workflow(self):
        try:
            import yaml
        except ImportError:
            self.skipTest("PyYAML is not installed")
        import integrity_gate

        path = ROOT / ".github" / "workflows" / "c5-scale-attested.yml"
        doc = yaml.load(path.read_text(), Loader=integrity_gate.UniqueKeyLoader)
        triggers = doc.get("on", doc.get(True))
        inputs = triggers["workflow_dispatch"]["inputs"]
        self.assertNotIn("shards", inputs)
        self.assertEqual(doc["jobs"]["replay"]["strategy"]["matrix"], {"shard": [0, 1, 2, 3, 4, 5, 6, 7]})
        self.assertEqual(doc["jobs"]["replay"]["env"]["SHARDS"], "8")
        self.assertEqual(integrity_gate.scan_workflow_bytes(".github/workflows/c5-scale-attested.yml", path.read_bytes()), [])
        self.assertEqual(inputs["mathlib_ref"]["default"], cm.MATHLIB_COMMIT)
        self.assertIs(inputs["dry_run"]["default"], False)
        self.assertEqual(doc["permissions"], {"contents": "read"})
        jobs = doc["jobs"]
        for name in ("prepare", "replay"):
            self.assertEqual(jobs[name]["permissions"], {"contents": "read"})
        merge = jobs["merge-and-attest"]
        self.assertEqual(
            merge["permissions"],
            {"id-token": "write", "attestations": "write", "contents": "read"},
        )
        self.assertEqual(merge["needs"], ["prepare", "replay"])
        self.assertIn("success()", merge["if"])
        self.assertIn("!inputs.dry_run", merge["if"])
        self.assertIn("!inputs.dry_run", jobs["replay"]["if"])
        self.assertTrue(any(
            step.get("uses", "").startswith("actions/attest-build-provenance@")
            for step in merge["steps"]
        ))
        for name, job in jobs.items():
            permissions = job.get("permissions", {})
            if name != "merge-and-attest":
                self.assertNotIn("id-token", permissions)
                self.assertNotIn("attestations", permissions)
            for step in job["steps"]:
                self.assertFalse(step.get("uses", "").startswith("actions/cache"))
        downloads = [
            step for step in merge["steps"]
            if step.get("uses", "").startswith("actions/download-artifact@")
        ]
        self.assertEqual(len(downloads), 1)
        self.assertEqual(
            downloads[0]["with"],
            {
                "pattern": "c5-shard-*",
                "path": "$" + "{{ runner.temp }}" + "/c5-shards",
                "merge-multiple": False,
            },
        )
        for job in jobs.values():
            for step in job["steps"]:
                if "run" in step:
                    self.assertNotIn("$" + "{{", step["run"])
                    check = subprocess.run(["bash", "-n"], input=step["run"], text=True, capture_output=True)
                    self.assertEqual(check.returncode, 0, check.stderr)


if __name__ == "__main__":
    unittest.main()
