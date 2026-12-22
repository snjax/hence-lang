"""Fail-closed benchmark checks. bench/rebuild.py also runs live negative controls."""
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import rebuild


class Rebuild(unittest.TestCase):
    def test_missing_duplicate_failed_replay(self):
        compiled = [{"phase": "compile", "module": name, "exit": 0} for name in rebuild.MODULES]
        checked = [{"phase": "replay", "modules": ["Expected", "Certificate"], "exit": 0},
                   {"phase": "replay", "modules": ["Request"], "exit": 0}]
        rebuild.require_replay(compiled + checked)
        for events in [compiled, checked, compiled + checked[:1], compiled + checked * 2,
                       compiled + [checked[0], {**checked[1], "exit": 1}]]:
            with self.assertRaisesRegex(ValueError, "Incomplete replay"):
                rebuild.require_replay(events)

    def test_wrong_failure_is_not_rejection(self):
        for code, stdout in [(0, "hence: source mismatch"), (1, "hence: missing tool"),
                             (1, "hence: source mismatchX"), (2, "hence: source mismatch")]:
            with patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], code, stdout)):
                with self.assertRaisesRegex(ValueError, "Expected rejection"):
                    rebuild.reject("src", "pkg", ("source mismatch",))

    def test_rehashed_manifest_for_stale_proof(self):
        with TemporaryDirectory() as folder, patch.object(rebuild, "reject") as reject:
            base = Path(folder)
            first = {"abi.json": b"[]", "creation.hex": b"01", "runtime.hex": b"02", "AutoProof.lean": b"old"}
            edited = {**first, "creation.hex": b"03", "runtime.hex": b"04", "AutoProof.lean": b"new",
                      "manifest.json": b"{}"}
            rebuild.controls(base / "Example.hence", base / "edit", first, edited)
            self.assertEqual(reject.call_count, 2)
            mixed = rebuild.snapshot(base / "mixed")
            self.assertEqual(mixed["runtime.hex"], edited["runtime.hex"])
            self.assertEqual(mixed["AutoProof.lean"], b"old")
            self.assertEqual(json.loads(mixed["manifest.json"])["AutoProof.lean"],
                             hashlib.sha256(b"old").hexdigest())

    def test_only_abi_preserving_edits_with_distinct_images(self):
        first = {"abi.json": b"[]", "creation.hex": b"01", "runtime.hex": b"02"}
        for changed, why in [({"abi.json": b"[1]"}, "ABI"), ({}, "creation.hex"),
                             ({"creation.hex": b"03", "runtime.hex": b"0x02\n"}, "runtime.hex")]:
            with self.assertRaisesRegex(ValueError, why):
                rebuild.controls(None, None, first, {**first, **changed})

    def test_alias_package(self):
        with TemporaryDirectory() as folder:
            pkg = Path(folder)
            (pkg / "input").write_text("external")
            (pkg / "source.hence").symlink_to("input")
            with self.assertRaisesRegex(ValueError, "regular files"):
                rebuild.snapshot(pkg)


if __name__ == "__main__":
    unittest.main()
