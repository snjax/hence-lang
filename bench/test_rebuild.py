"""Fail-closed benchmark checks. bench/rebuild.py also runs live negative controls."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import rebuild


class Rebuild(unittest.TestCase):
    def test_local_dependencies(self):
        # Neither the final theorem nor its proof term changes. Only the
        # transitive reference across all three modules exposes the fee edit.
        with TemporaryDirectory() as folder:
            root = Path(folder)
            snapshots = []
            for fee, label in [(100, "previous"), (200, "replacement")]:
                src = {
                    "Expected": f"def fee : Nat := {fee}\ndef price := fee + 1\n",
                    "Certificate": f"""import Expected
theorem viaFee : 0 ≤ price := Nat.zero_le _
theorem direct : 0 ≤ {fee} := Nat.zero_le _
theorem stable : True := True.intro
private theorem {label} : True := True.intro
""",
                    "Request": """import Certificate
theorem Hence.Request.delivered : 0 ≤ price := viaFee
""",
                }
                images = root / label
                images.mkdir()
                env = dict(os.environ, LEAN_PATH=str(images))
                for name, code in src.items():
                    path = images / (name + ".lean")
                    path.write_text(code)
                    subprocess.run(["lean", "--trust=0", f"--root={images}", "-o",
                                    path.with_suffix(".olean"), path], cwd=rebuild.ROOT, env=env, check=True)
                subprocess.run(["leanchecker", "-v", *src], cwd=rebuild.ROOT, env=env, check=True,
                               stdout=subprocess.PIPE)
                target = root / str(fee)
                target.mkdir()
                rebuild.save_inputs(target, env, src)
                snapshots.append(target)
            first, edit = rebuild.theorem_inputs(snapshots)
            self.assertEqual(first["Certificate"]["local_unchanged"], 4)
            self.assertEqual(edit["Certificate"], dict(total=4, changed=1, dependency_changed=1,
                                                       local_unchanged=1, added=1, removed=1))
            self.assertEqual(edit["Request"]["dependency_changed"], 1)
            self.assertEqual(edit["Expected"]["total"], 0)

    def test_missing_snapshots(self):
        with TemporaryDirectory() as folder:
            with self.assertRaises(FileNotFoundError):
                rebuild.save_inputs(Path(folder), {"LEAN_PATH": folder}, ["Expected"])
            with self.assertRaisesRegex(ValueError, "Unexpected replay input"):
                rebuild.save_inputs(Path(folder), {"LEAN_PATH": folder}, ["Other"])
        with patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 0, "")):
            with self.assertRaisesRegex(ValueError, "Incomplete replay input comparison"):
                rebuild.theorem_inputs(["first"])
        with patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 1, "missing theorem")):
            with self.assertRaisesRegex(RuntimeError, "missing theorem"):
                rebuild.theorem_inputs(["first"])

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
