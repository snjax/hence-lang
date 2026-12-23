"""Fast controls for external Auto inputs. The only examples are already public."""
import json
import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import pair_round as pair


class PairRound(unittest.TestCase):
    def setUp(self):
        work = TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.tmp = Path(work.name)
        known = pair.ROOT / "tests/auto/holdout-3"
        self.dirs = {role: Path(shutil.copytree(known / name, self.tmp / role))
                     for role, name in (("vault", "GrainReserve"), ("market", "BondDesk"))}
        self.arc = self.tmp / "candidate.tgz"
        self.arc.write_bytes(b"first archive")
        self.digest = pair.sha(self.arc.read_bytes())
        self.fields = {"vault": ["sacks", "slips"], "market": ["floatCash", "principal"]}

    def test_bind_pair_before_install(self):
        manifest, _ = pair.seal(self.dirs, "a" * 40, self.digest, self.fields)
        self.assertEqual(pair.review(manifest), "known-regression")
        proof = self.tmp / "pair.json"
        proof.write_bytes(pair.encode(manifest))
        pinned = pair.sha(proof.read_bytes())

        def check():
            return pair.validate(self.dirs, proof, pinned, self.arc, self.digest, "a" * 40)

        check()
        for path in [self.arc, proof, *(p for d in self.dirs.values() for p in d.iterdir())]:
            with self.subTest(file=path):
                raw = path.read_bytes()
                path.write_bytes(raw + b" ")
                with self.assertRaises(ValueError):
                    check()
                path.write_bytes(raw)
        with self.assertRaises(ValueError):
            pair.validate(self.dirs, proof, pinned, self.arc, self.digest, "b" * 40)
        with self.assertRaises(ValueError):
            pair.validate(self.dirs, proof, pinned, self.arc, "0" * 64, "a" * 40)
        self.dirs["vault"], self.dirs["market"] = self.dirs["market"], self.dirs["vault"]
        with self.assertRaises(ValueError):
            check()

    def test_payload_signatures_and_integer_bounds(self):
        signature = pair.scenarios.payload_signature
        self.assertEqual(signature(("OwnerOnly(address)", 65537)), "OwnerOnly(address)")
        self.assertEqual(signature(("Posted(address,uint256)", 3, 10)), "Posted(address,uint256)")
        for payload in [("Denied(address)", 1 << 160), ("Wrong(bytes)", 1), ("X()", 0),
                        ("Changed", -1), ("Changed", True), ("Changed", 1 << 256), ("Bad label",)]:
            with self.subTest(payload=payload), self.assertRaises(AssertionError):
                signature(payload)

    def test_method_arguments_in_scenarios_and_entry_paths(self):
        case = json.loads((self.dirs["vault"] / "scenarios.json").read_bytes())
        paths = json.loads((self.dirs["vault"] / "paths.json").read_bytes())
        sig = "subscribe(uint256,address)"
        for rows in case["histories"].values():
            for row in rows:
                if row["method"] == "subscribe":
                    row["method"] = sig
        parse = pair.scenarios.parse_histories
        self.assertIn(sig, parse(case, paths)[2])
        for args in (paths["paths"]["subscribe"][0][2],
                     case["histories"]["roundingAndClosure"][2]["args"]):
            saved, args[1] = args[1], 1 << 160
            with self.assertRaisesRegex(AssertionError, "160-bit"):
                parse(case, paths)
            args[1] = saved

    def test_paths_and_scenarios_are_data(self):
        for name, field, value in [
                ("paths", "creator", True), ("paths", "paths", {}),
                ("scenarios", "initial", [119, 70.0]), ("scenarios", "histories", {}),
                ("scenarios", "views", ["reused", "reused"]), ("scenarios", "command", "echo x")]:
            path = self.dirs["vault"] / (name + ".json")
            original = path.read_bytes()
            path.write_text(json.dumps(dict(json.loads(original), **{field: value})))
            with self.subTest(field=field), self.assertRaises((AssertionError, ValueError)):
                pair.submission(self.dirs["vault"])
            path.write_bytes(original)
        path.write_bytes(b'{"creator":1,' + original[1:])
        with self.assertRaisesRegex(ValueError, "duplicate"):
            pair.submission(self.dirs["vault"])

    def test_no_incoming_scripts_or_nested_paths(self):
        folder = self.dirs["market"]
        extra = folder / "run.py"
        extra.touch()
        with self.assertRaises(ValueError):
            pair.submission(folder)
        extra.unlink()
        paths = folder / "paths.json"
        moved = self.tmp / "paths.json"
        paths.rename(moved)
        paths.symlink_to(moved)
        with self.assertRaises(OSError):
            pair.submission(folder)
        paths.unlink()
        os.link(moved, paths)
        with self.assertRaises(ValueError):
            pair.submission(folder)
        paths.unlink()
        os.mkfifo(paths)
        with self.assertRaises((OSError, ValueError)):
            pair.submission(folder)

    def test_fields_and_roles_are_explicit(self):
        for fields in [dict(self.fields, vault=["sacks", "sacks"]), dict(self.fields, market=["a", "--trust"]),
                       dict(self.fields, market=["x", "../../bad"]), dict(self.fields, market=["x"])]:
            with self.assertRaises(ValueError):
                pair.seal(self.dirs, "a" * 40, self.digest, fields)
        with self.assertRaises(ValueError):
            pair.seal(dict.fromkeys(self.dirs, self.dirs["market"]), "a" * 40, self.digest, self.fields)

    def test_different_source_never_self_certifies_as_unseen(self):
        for folder in self.dirs.values():
            source, = folder.glob("*.hence")
            source.write_bytes(source.read_bytes() + b" ")
        manifest, _ = pair.seal(self.dirs, "a" * 40, self.digest, self.fields)
        self.assertEqual(pair.review(manifest), "external-review-required")

    def test_bad_node_rejected_before_install(self):
        work = self.tmp / "work"
        work.mkdir()
        with patch.object(pair, "run") as run, self.assertRaisesRegex(RuntimeError, "incorrect SHA256"):
            with pair.installed(work, self.tmp, self.arc.read_bytes(), self.arc):
                self.fail("expected rejection")
        run.assert_not_called()

    def test_installed_sequence_and_report(self):
        manifest, inputs = pair.seal(self.dirs, "a" * 40, self.digest, self.fields)
        labels = []
        errors = [False, True]

        def stage(folder, label, cli, *args, markers=()):
            labels.append((folder.name, label))
            self.assertEqual(cli, "installed")
            path = folder / "Model.lean"
            raw = args[1].read_bytes()
            claim = ("--nondecreasing-ratio", "sacks", "slips") if folder.name == "vault" else (
                "--constant", "floatCash + principal")
            if label == "explain":
                (folder / "explain.log").write_text(f"Contract  {args[1].stem}\n")
            if label in ("model", "claim"):
                expected = ("prove", args[1], *claim, "--out", path)
                if label == "model":
                    path.write_text(f"import Hence.DSL.Property\ndef source : List Nat := {list(raw)}\n")
                else:
                    expected += ("--check", "--package", folder / "relocated")
                    self.assertTrue(any("strict replay" in m for m in markers))
                    if folder.name == "market" and errors.pop(0):
                        path.write_text("changed during replay")
                self.assertEqual(args, expected)
            if label in ("build", "verify"):
                self.assertEqual(args[3:], ("--engine", "auto", "--qualify", "--paths", folder / "paths.json"))
                if label == "build":
                    args[2].mkdir()
                else:
                    self.assertTrue(args[2].is_dir())
                    self.assertFalse((folder / "built").exists())

        images = dict(runtimeSHA256="runtime", creationSHA256="creation", traces=[], getterChecks=0)
        claim_report = dict(runtimeSha256="runtime", creationSha256="creation", sourceSha256="source")
        with (patch.object(pair, "installed") as installed, patch.object(pair, "run", stage),
              patch.object(pair, "qualified", return_value=claim_report),
              patch.object(pair.scenarios.chain, "anvil"), patch.object(pair.scenarios, "check_gas_schedule"),
              patch.object(pair.scenarios, "run_case", return_value=images)):
            installed.return_value.__enter__.return_value = "installed", {}
            out = self.tmp / "out"
            pair.execute(out, manifest, inputs, self.arc.read_bytes(), None)
            self.assertEqual(labels, [(r, s) for r in pair.ROLES for s in
                                      ("explain", "model", "build", "verify", "claim")])
            report = json.loads((out / "report.json").read_bytes())
            self.assertFalse(report["authorAndTimingVerified"])
            self.assertEqual(report["review"], "known-regression")
            self.assertEqual(report["manifestSha256"], pair.sha(pair.encode(manifest)))
            self.assertEqual(report["archiveSha256"], self.digest)
            for role in pair.ROLES:
                self.assertEqual(report["files"][role + "/Model.lean"], report["projects"][role]["modelSha256"])
            with self.assertRaisesRegex(ValueError, "proof changed"):
                pair.execute(self.tmp / "fail", manifest, inputs, self.arc.read_bytes(), None)
            self.assertFalse((self.tmp / "fail/report.json").exists())


if __name__ == "__main__":
    unittest.main()
