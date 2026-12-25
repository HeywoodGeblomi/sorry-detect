#!/usr/bin/env python3
"""Tests for the leanprover/lean4#17482 Lake git argument pre-check stopgap."""
from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS))

import lake_git_precheck  # noqa: E402
import sandbox_build  # noqa: E402

LEAN = SCRIPTS / "lean_integrity.py"
TOOLCHAIN = "leanprover/lean4:v4.35.0"


def write_pkg(root: Path, lakefile: str | None, manifest: object | None = None, lean: bool = True) -> Path:
    root.mkdir(parents=True, exist_ok=True)
    if lakefile is not None:
        (root / "lakefile.toml").write_text(lakefile, encoding="utf-8")
    if manifest is not None:
        text = manifest if isinstance(manifest, str) else json.dumps(manifest)
        (root / "lake-manifest.json").write_text(text, encoding="utf-8")
    if lean:
        (root / "lean-toolchain").write_text(TOOLCHAIN + "\n", encoding="utf-8")
        (root / "Demo.lean").write_text("theorem demo : True := trivial\n", encoding="utf-8")
    return root


def require(body: str) -> str:
    return 'name = "demo"\ndefaultTargets = ["Demo"]\n\n[[require]]\nname = "dep"\n' + body + "\n\n[[lean_lib]]\nname = \"Demo\"\n"


def manifest(*packages: dict) -> dict:
    return {"version": "1.2.0", "packagesDir": ".lake/packages", "packages": list(packages), "name": "demo"}


class PrecheckTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory(prefix="lake-git-precheck-")
        self.root = Path(self.tmp.name)

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def problems(self, name: str, lakefile: str | None, manifest_obj: object | None = None) -> list[dict]:
        return lake_git_precheck.find_problems(write_pkg(self.root / name, lakefile, manifest_obj, lean=False))

    def assertBlocked(self, problems: list[dict], field: str) -> None:
        self.assertTrue(problems, f"expected a refusal naming {field}")
        self.assertIn(field, [p["field"] for p in problems], problems)

    def test_lakefile_rev_help(self) -> None:
        self.assertBlocked(self.problems("a", require('git = "."\nrev = "--help"')), "require[0].rev")

    def test_lakefile_rev_upload_pack(self) -> None:
        self.assertBlocked(
            self.problems("b", require('git = "."\nrev = "--upload-pack=/bin/sh"')), "require[0].rev"
        )

    def test_lakefile_git_option(self) -> None:
        self.assertBlocked(self.problems("c", require('git = "--option"')), "require[0].git")

    def test_lakefile_url_dash(self) -> None:
        body = 'source = { type = "git", url = "-x" }'
        self.assertBlocked(self.problems("d", require(body)), "require[0].source.url")

    def test_lakefile_git_table_url(self) -> None:
        self.assertBlocked(self.problems("e", require('git = { url = "--upload-pack=x" }')), "require[0].git.url")

    def test_lakefile_inline_require_array(self) -> None:
        text = 'name = "demo"\nrequire = [{ name = "dep", git = ".", rev = "--help" }]\n'
        self.assertBlocked(self.problems("f", text), "require[0].rev")

    def test_control_characters(self) -> None:
        self.assertBlocked(self.problems("g", require('git = "."\nrev = "main\\n--help"')), "require[0].rev")
        self.assertBlocked(self.problems("h", require('git = "."\nrev = "main\\u0000"')), "require[0].rev")
        self.assertBlocked(self.problems("i", require('git = "."\nrev = "main\\t"')), "require[0].rev")

    def test_manifest_fields(self) -> None:
        base = {"type": "git", "name": "dep", "url": ".", "rev": "abc", "inputRev": "main"}
        self.assertBlocked(
            self.problems("m1", 'name = "demo"\n', manifest({**base, "rev": "--help"})), "packages[0].rev"
        )
        self.assertBlocked(
            self.problems("m2", 'name = "demo"\n', manifest({**base, "url": "--upload-pack=/bin/sh"})),
            "packages[0].url",
        )
        self.assertBlocked(
            self.problems("m3", 'name = "demo"\n', manifest({**base, "inputRev": "--help"})),
            "packages[0].inputRev",
        )

    def test_vendored_dependency(self) -> None:
        pkg = write_pkg(self.root / "v", 'name = "demo"\n', manifest(), lean=False)
        write_pkg(pkg / ".lake" / "packages" / "sub", require('git = "."\nrev = "--help"'), lean=False)
        problems = lake_git_precheck.find_problems(pkg)
        self.assertBlocked(problems, "require[0].rev")
        self.assertEqual(problems[0]["file"], ".lake/packages/sub/lakefile.toml")

    def test_vendored_manifest(self) -> None:
        pkg = write_pkg(self.root / "v2", 'name = "demo"\n', lean=False)
        write_pkg(
            pkg / ".lake" / "packages" / "sub",
            None,
            manifest({"type": "git", "name": "x", "url": ".", "rev": "--help"}),
            lean=False,
        )
        self.assertBlocked(lake_git_precheck.find_problems(pkg), "packages[0].rev")

    def test_clean_passes(self) -> None:
        clean = require('git = "https://github.com/leanprover-community/mathlib4"\nrev = "v4.35.0"')
        self.assertEqual(self.problems("c1", clean), [])
        self.assertEqual(self.problems("c2", require('git = "."\nrev = "main"')), [])
        self.assertEqual(
            self.problems("c3", require('path = "../local"')),
            [],
        )
        self.assertEqual(
            self.problems(
                "c4",
                'name = "demo"\n',
                manifest(
                    {
                        "type": "git",
                        "name": "mathlib",
                        "url": "https://github.com/leanprover-community/mathlib4",
                        "rev": "56a005855ea17e0b0958f73ec801ae140b0a1679",
                        "inputRev": "v4.35.0",
                        "subDir": None,
                    },
                    {"type": "path", "name": "local", "dir": "../local"},
                ),
            ),
            [],
        )
        self.assertEqual(self.problems("c5", 'name = "demo"\n'), [])

    def test_leading_space_is_not_an_option(self) -> None:
        # git only treats an argument as an option when the dash is first.
        self.assertEqual(self.problems("s", require('git = "."\nrev = " --help"')), [])

    def test_malformed_fails_closed(self) -> None:
        bad_toml = self.problems("bad1", 'name = "demo"\n[[require]\nrev = "--help"\n')
        self.assertTrue(bad_toml and "malformed TOML" in bad_toml[0]["reason"], bad_toml)
        bad_json = self.problems("bad2", 'name = "demo"\n', '{"packages": [')
        self.assertTrue(bad_json and "malformed JSON" in bad_json[0]["reason"], bad_json)

    def test_symlink_escaping_package_is_refused(self) -> None:
        outside = self.root / "outside"
        write_pkg(outside, require('git = "."\nrev = "main"'), lean=False)
        pkg = write_pkg(self.root / "sym", 'name = "demo"\n', lean=False)
        (pkg / ".lake" / "packages").mkdir(parents=True)
        (pkg / ".lake" / "packages" / "dep").symlink_to(outside)
        problems = lake_git_precheck.find_problems(pkg)
        self.assertTrue(problems and "outside the package" in problems[0]["reason"], problems)

    def test_refusal_is_repr_sanitized(self) -> None:
        pkg = write_pkg(self.root / "r", require('git = "."\nrev = "--help\\u001b[31m"'), lean=False)
        text = lake_git_precheck.refusal(pkg)
        self.assertIsNotNone(text)
        self.assertNotIn("\x1b", text)
        self.assertIn("'--help\\x1b[31m'", text)


class BuildPathTests(unittest.TestCase):
    """lean_integrity.py refuses a bad package before Lake runs.

    A recording fake lake (and a fake lean, so the checker gets past its
    "missing lean or lake" exit) live in a private ELAN_HOME under /var/tmp,
    and HOME points at a directory with no .elan. lean_integrity.build_env()
    inserts ELAN_HOME/bin first and then inserts ~/.elan/bin first only when
    that directory exists and is not already on PATH, so this keeps the fake
    lake first whether or not Lean is installed. The fake lake appends its
    arguments to <package>/.lake/build/lake-was-called: the packages live in
    /var/tmp because bwrap replaces /tmp with a tmpfs, and .lake/build is the
    bind bwrap mounts writable while / is read-only. These tests therefore do
    not depend on Lake, Lean, or bwrap being installed.
    """

    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory(prefix="lake-git-precheck-run-", dir="/var/tmp")
        self.root = Path(self.tmp.name)
        self.home = self.root / "home"
        self.home.mkdir()
        bindir = self.root / "elan" / "bin"
        bindir.mkdir(parents=True)
        lake = bindir / "lake"
        lake.write_text(
            '#!/bin/sh\nmkdir -p .lake/build && printf \'%s\\n\' "$*" >> .lake/build/lake-was-called\nexit 1\n',
            encoding="utf-8",
        )
        lake.chmod(0o755)
        lean = bindir / "lean"
        lean.write_text("#!/bin/sh\nexit 1\n", encoding="utf-8")
        lean.chmod(0o755)

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def run_checker(self, pkg: Path, *extra: str) -> subprocess.CompletedProcess:
        env = {**os.environ, "HOME": str(self.home), "ELAN_HOME": str(self.root / "elan")}
        return subprocess.run(
            [sys.executable, str(LEAN), "--package", str(pkg), *extra],
            capture_output=True,
            text=True,
            env=env,
            timeout=300,
        )

    def lake_calls(self, pkg: Path) -> list[str]:
        marker = pkg / ".lake" / "build" / "lake-was-called"
        return marker.read_text(encoding="utf-8").splitlines() if marker.exists() else []

    def test_malicious_refused_before_lake(self) -> None:
        cases = {
            "rev-help": (require('git = "."\nrev = "--help"'), None),
            "rev-upload": (require('git = "."\nrev = "--upload-pack=/bin/sh"'), None),
            "manifest": (
                'name = "demo"\ndefaultTargets = ["Demo"]\n',
                manifest({"type": "git", "name": "dep", "url": ".", "rev": "--help", "inputRev": "--help"}),
            ),
        }
        for name, (lakefile, manifest_obj) in cases.items():
            with self.subTest(name):
                pkg = write_pkg(self.root / name, lakefile, manifest_obj)
                out = self.root / f"{name}.json"
                proc = self.run_checker(pkg, "--fetch-cache", "--json", str(out))
                blob = proc.stdout + proc.stderr
                self.assertEqual(proc.returncode, 2, blob[-800:])
                self.assertIn("pre-check refused", blob)
                self.assertIn("result: **infra_error**", proc.stdout)
                self.assertNotIn("usage: git fetch", blob)
                self.assertNotIn("materializing", blob)
                self.assertFalse((pkg / ".lake").exists(), "Lake wrote .lake")
                self.assertFalse((pkg / "lake-manifest.json").exists() and manifest_obj is None, "Lake wrote a manifest")
                self.assertEqual(self.lake_calls(pkg), [], "Lake was invoked")
                self.assertEqual(json.loads(out.read_text())["status"], "infra_error")

    def test_vendored_refused_before_lake(self) -> None:
        pkg = write_pkg(self.root / "vend", 'name = "demo"\ndefaultTargets = ["Demo"]\n')
        write_pkg(pkg / ".lake" / "packages" / "sub", require('git = "."\nrev = "--help"'), lean=False)
        proc = self.run_checker(pkg)
        self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
        self.assertIn(".lake/packages/sub/lakefile.toml", proc.stderr)
        self.assertEqual(self.lake_calls(pkg), [], "Lake was invoked")

    def test_clean_package_still_reaches_lake(self) -> None:
        pkg = write_pkg(self.root / "clean", require('git = "."\nrev = "main"'))
        proc = self.run_checker(pkg)
        self.assertNotIn("pre-check refused", proc.stdout + proc.stderr)
        self.assertTrue(self.lake_calls(pkg), "clean package did not reach Lake")

    def test_sandbox_command_refuses_lake(self) -> None:
        pkg = write_pkg(self.root / "sbx", require('git = "."\nrev = "--help"'))
        with self.assertRaises(SystemExit) as caught:
            sandbox_build.bwrap_command(pkg, ["lake", "build"])
        self.assertIn("pre-check refused", str(caught.exception))
        # Non-Lake sandbox commands (lean -o) are not Lake invocations.
        sandbox_build.bwrap_command(pkg, ["lean", "-o", "x.olean", "x.lean"])
        sandbox_build.finish_packages_guard()


@unittest.skipUnless(shutil.which("lake") and shutil.which("bwrap"), "lake and bwrap required")
class RealLakeTests(unittest.TestCase):
    """Benign rev = "--help" fixture on the installed Lean toolchain."""

    def test_real_lake_fixture_refused_without_git_fetch_usage(self) -> None:
        with tempfile.TemporaryDirectory(prefix="lake-git-precheck-real-") as tmp:
            pkg = write_pkg(Path(tmp) / "repo", require('git = "."\nrev = "--help"'))
            proc = subprocess.run(
                [sys.executable, str(LEAN), "--package", str(pkg)],
                capture_output=True,
                text=True,
                timeout=600,
            )
            blob = proc.stdout + proc.stderr
            self.assertEqual(proc.returncode, 2, blob[-800:])
            self.assertIn("require[0].rev = '--help'", blob)
            self.assertNotIn("usage: git fetch", blob)
            self.assertNotIn("materializing", blob)


if __name__ == "__main__":
    unittest.main()
