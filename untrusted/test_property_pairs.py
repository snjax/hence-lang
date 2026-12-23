"""Fast regression checks for the installed property replay harness."""
import shutil
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
from pathlib import Path

import property_pairs as pairs


class PropertyPairs(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.packages = self.root / "a", self.root / "b"
        for index, path in enumerate(self.packages):
            path.mkdir()
            for prefix in ("", "stable.", "token.", "six."):
                suffix = str(index if prefix in ("", "stable.") else 0)
                (path / (prefix + "creation.hex")).write_text("0xa" + suffix)
                (path / (prefix + "runtime.hex")).write_text("b" + suffix + "\n")
                (path / (prefix + "abi.json")).write_text("[]\n")

    def test_distinct_decoded_images_required(self):
        a, b = self.packages
        images = pairs.pair(self.packages, "")
        self.assertEqual(images[0]["creation"]["sha256"], pairs.sha(bytes.fromhex("a0")))
        for name, value in (("creation.hex", "A0\n"), ("runtime.hex", "0xB0"), ("abi.json", "[{}]")):
            path = b / name
            original = path.read_bytes()
            path.write_text(value)
            with self.assertRaises(ValueError):
                pairs.pair((a, b), "")
            path.write_bytes(original)

    def test_stable_pins_tokens(self):
        pairs.pair(self.packages, "stable.")
        (self.packages[1] / "six.runtime.hex").write_text("bc")
        with self.assertRaisesRegex(ValueError, "different linked"):
            pairs.pair(self.packages, "stable.")

    def test_negative_control_must_reach_expected_error(self):
        for i, (code, msg) in enumerate(((1, "missing dependencies"), (0, "declined"), (2, "declined"))):
            with self.assertRaisesRegex(ValueError, "unexpected exit"):
                pairs.run(self.root, str(i), sys.executable, "-c",
                          f"print({msg!r}); exit({code})", reject="declined")

    def test_every_profile_replays_read_only_and_rechecks_edits(self):
        for name, case in pairs.CASES.items():
            source = self.root / case.source
            source.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(pairs.ROOT / case.source, source)
            calls = []

            def simulate(cwd, label, cli, *args, markers=(), reject=None):
                calls.append(label)
                if label.startswith("build-"):
                    self.assertEqual(args[0], "build")
                    base, alternate = self.packages
                    options = case.alternative if label == "build-alternate" else ()
                    self.assertEqual(args[3:], (*case.common, *case.trust, *options))
                    shutil.copytree(alternate if options else base, args[2])
                    return
                raw = args[1].read_bytes()
                self.assertEqual(args[2:args.index("--out")], case.claim)
                proof = args[args.index("--out") + 1]
                if label in ("model", "changed"):
                    self.assertNotIn("--package", args)
                    proof.write_text(f"import Hence.DSL.Property\ndef raw : List Nat := {list(raw)}\n")
                else:
                    self.assertIn("--check", args)
                    if label in ("link-baseline", "link-alternate"):
                        self.assertEqual(proof, cwd / "Model.lean")
                        self.assertEqual(args[args.index("--package") + 1], cwd / label.removeprefix("link-"))
                        self.assertTrue(any("strict replay" in marker for marker in markers))
                    else:
                        self.assertIsNotNone(reject)
                    if label == "wrong-runtime":
                        mutated = pairs.image(args[args.index("--package") + 1], case.prefix)
                        base = pairs.image(self.packages[0], case.prefix)
                        self.assertEqual(mutated["creation"], base["creation"])
                        self.assertNotEqual(mutated["runtime"], base["runtime"])

            with patch.object(pairs, "run", simulate):
                pairs.check_case(self.root, None, name, case, (None, None))
            self.assertEqual(calls, ["model", "changed", "stale-model", "build-baseline", "link-baseline",
                                     "build-alternate", "link-alternate", "wrong-source", "mixed-image",
                                     "wrong-runtime"])

    def test_replay_must_not_rewrite_model(self):
        case = pairs.CASES["stable"]
        source = self.root / case.source
        source.parent.mkdir(parents=True)
        shutil.copyfile(pairs.ROOT / case.source, source)

        def simulate(cwd, label, cli, *args, **kwargs):
            proof = args[args.index("--out") + 1]
            if label in ("model", "changed"):
                raw = args[1].read_bytes()
                proof.write_text(f"import Hence.DSL.Property\ndef raw : List Nat := {list(raw)}\n")
            elif label == "link-alternate":
                proof.write_text("modified")

        with patch.object(pairs, "run", simulate), self.assertRaisesRegex(ValueError, "proof changed"):
            pairs.check_case(self.root, None, "stable", case, self.packages)

    def test_model_requires_source_literal_and_dsl_imports(self):
        path = self.root / "Model.lean"
        for module, source in (("Hence.IR.Auto", 0), ("Hence.DSL.Property", 1)):
            path.write_text(f"import {module}\ndef raw : List Nat := [{source}]\n")
            with self.assertRaises(ValueError):
                pairs.check_model(path, b"\0")

    def test_different_archive_source_fails_before_proof(self):
        for name, case in pairs.CASES.items():
            source = self.root / case.source
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_bytes(b"")
            with self.assertRaisesRegex(ValueError, "archive has different"):
                pairs.check_case(self.root, None, name, case, self.packages)


if __name__ == "__main__":
    unittest.main()
