#!/usr/bin/env python3
"""Each c5_replay.replayed entry names the checker that reached its verdict.

Runs check_leanchecker with the replay subprocess replaced, so it needs no
Lean toolchain: leanchecker accepts or rejects, or stops at the memory cap
and the con-leche/con-ron fallback decides.
"""
from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))

import lean_integrity as li  # noqa: E402

MODULES = ["P.Base", "P.Mid", "Top"]


def kernel(status: str) -> dict:
    return {"status": status, "exit_code": 0 if status == "accept" else 1, "peak_rss_mb": None, "detail": ""}


class ReplayedCheckerLabelTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory(prefix="sorry-detect-replayed-label-")
        self.pkg = Path(self.tmp.name)
        for module in MODULES:
            olean = li.module_olean(self.pkg, module)
            olean.parent.mkdir(parents=True, exist_ok=True)
            olean.write_bytes(b"olean")
        patcher = mock.patch.object(li, "c5_exact_replay_lean", return_value="-- helper")
        patcher.start()
        self.addCleanup(patcher.stop)
        self.addCleanup(self.tmp.cleanup)

    def run_c5(self, lean_rec, fallback=None, mem_mb=0):
        def fake_run_replay(cwd, cmd, timeout, mem_mb=0):
            return dict(lean_rec(cmd[-1]))

        def fake_fallback(package, module, timeout, mem_mb=0):
            return dict(fallback(module))

        with mock.patch.object(li, "run_replay", side_effect=fake_run_replay), mock.patch.object(
            li, "fallback_export_check", side_effect=fake_fallback
        ):
            return li.check_leanchecker(self.pkg, MODULES, selected=["Top"], mem_mb=mem_mb)

    def test_leanchecker_accepts_are_labeled_leanchecker(self) -> None:
        res = self.run_c5(lambda m: {"exit_code": 0, "stdout": "", "stderr": ""})
        self.assertEqual(res["status"], "pass")
        self.assertEqual(
            res["replayed"],
            [{"module": m, "checker": ["leanchecker"]} for m in MODULES],
        )
        self.assertNotIn("fallback", res)

    def test_leanchecker_rejection_is_labeled_leanchecker(self) -> None:
        res = self.run_c5(
            lambda m: {"exit_code": 1, "stdout": "", "stderr": "(kernel) declaration type mismatch 'x'"}
            if m == "P.Mid"
            else {"exit_code": 0, "stdout": "", "stderr": ""}
        )
        self.assertEqual(res["status"], "flag")
        self.assertIn({"module": "P.Mid", "checker": ["leanchecker"]}, res["replayed"])
        self.assertTrue(all(e["checker"] == ["leanchecker"] for e in res["replayed"]))

    def test_fallback_accept_is_labeled_with_both_fallback_kernels(self) -> None:
        capped = {"exit_code": -9, "stdout": "", "stderr": "", "memory_limit_exceeded": True}
        res = self.run_c5(
            lambda m: capped,
            fallback=lambda m: {
                "status": "accept",
                "kernels": {"con-leche": kernel("accept"), "con-ron": kernel("accept")},
            },
            mem_mb=512,
        )
        self.assertEqual(res["status"], "pass")
        self.assertEqual(
            res["replayed"],
            [{"module": m, "checker": ["con-leche", "con-ron"]} for m in MODULES],
        )
        # The fallback array is kept, one record per capped module.
        self.assertEqual([f["module"] for f in res["fallback"]], MODULES)
        self.assertTrue(all(f["leanchecker_reason"] == "memory_limit" for f in res["fallback"]))
        self.assertEqual(res["not_reached"], [])

    def test_fallback_rejection_is_labeled_with_the_rejecting_kernel(self) -> None:
        ok = {"exit_code": 0, "stdout": "", "stderr": ""}
        capped = {"exit_code": -9, "stdout": "", "stderr": "", "memory_limit_exceeded": True}
        res = self.run_c5(
            lambda m: capped if m == "Top" else ok,
            fallback=lambda m: {
                "status": "reject",
                "rejected_by": "con-ron",
                "kernels": {"con-leche": kernel("accept"), "con-ron": kernel("reject")},
                "detail": "rejected",
            },
            mem_mb=512,
        )
        self.assertEqual(res["status"], "flag")
        self.assertEqual(
            res["replayed"],
            [
                {"module": "P.Base", "checker": ["leanchecker"]},
                {"module": "P.Mid", "checker": ["leanchecker"]},
                {"module": "Top", "checker": ["con-ron"]},
            ],
        )
        self.assertEqual([f["module"] for f in res["fallback"]], ["Top"])

    def test_fallback_inconclusive_is_not_replayed(self) -> None:
        capped = {"exit_code": -9, "stdout": "", "stderr": "", "memory_limit_exceeded": True}
        res = self.run_c5(
            lambda m: capped,
            fallback=lambda m: {"status": "inconclusive", "kernels": {}, "detail": "missing"},
            mem_mb=512,
        )
        self.assertEqual(res["status"], "gap-import-unchecked")
        self.assertEqual(res["replayed"], [])
        self.assertEqual(len(res["fallback"]), len(MODULES))

    def test_checker_names_match_the_fallback_kernel_names(self) -> None:
        self.assertEqual(li.C5_FALLBACK_KERNELS, ("con-leche", "con-ron"))


if __name__ == "__main__":
    unittest.main()
