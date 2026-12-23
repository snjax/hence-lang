"""Fast release controls. Test the actual Lean replay separately in test_token_compilers."""
import json
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from website import gas


def peer(image, deploy, calls):
    return gas.price(image, 10, deploy, [calls], [True])


class Performance(unittest.TestCase):
    def test_same_subtotal_different_receipts(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in gas.evidence_inputs():
                (root / name).parent.mkdir(exist_ok=True, parents=True)
                shutil.copyfile(gas.RESULTS / name, root / name)
            for receipt in ("book/receipts.tsv", "alpha/positive.tsv"):
                path = root / "token_compilers" / receipt
                original = path.read_text()
                rows = original.splitlines()
                for index, delta in ((2, 1), (3, -1)):
                    prefix, price = rows[index].rsplit("\t", 1)
                    rows[index] = prefix + "\t" + str(int(price) + delta)
                path.write_text("\n".join(rows) + "\n")
                with patch.object(gas, "evidence_inputs", return_value=gas.evidence_inputs(root)):
                    with self.assertRaisesRegex(ValueError, receipt):
                        gas.check_evidence()
                path.write_text(original)

    def test_training_history_must_match_the_selection(self):
        with tempfile.TemporaryDirectory() as tmp:
            pool = Path(tmp) / "project_pool"
            shutil.copytree(gas.RESULTS / "project_pool", pool)
            with patch.object(gas, "RESULTS", Path(tmp)):
                run = gas.Run("project_pool/holdout")
                gas.pool_prices(run)
                # Both metadata files still agree with each other.
                path = pool / "history.jsonl"
                raw = path.read_bytes()
                changed = raw.replace(b'"gasLimit":1000000', b'"gasLimit":999999', 1)
                self.assertNotEqual(raw, changed)
                path.write_bytes(changed)
                with self.assertRaisesRegex(ValueError, "Pool history"):
                    gas.pool_prices(run)

    def test_frozen_benchmark_inputs(self):
        original = Path.read_bytes
        # Change exactly one file, keeping the published manifest untouched.
        for relative in ("examples/fixed/SharePool.lean", "examples/fixed/Token.lean",
                         "examples/fixed/SharePool.rules", "examples/fixed/PoolLeanOps.json",
                         "bench/fixed_profile/Token.sol", "bench/fixed_profile/SharePool.lithe.part",
                         "bench/results/token_compilers/alpha/positive.tsv",
                         "bench/results/project_pool/holdout/PoolLeanOps.json",
                         "bench/results/project_pool/compact/gas.tsv",
                         "bench/results/measured_compilers/inputs.json"):
            def changed(path):
                data = original(path)
                return data + b" " if path == gas.ROOT / relative else data

            with self.subTest(path=relative), patch.object(Path, "read_bytes", changed):
                with self.assertRaisesRegex(ValueError, "Stale beta gas") as error:
                    gas.check_evidence()
                self.assertIn(relative.removeprefix("bench/results/"), str(error.exception))

    def test_independent_minima_and_ties(self):
        # A wins total, B wins calls, C wins deployment. Only comparing with A would pass.
        rivals = [peer("A", 101, 102), peer("B", 150, 99), peer("C", 100, 150)]
        refs = {k: rivals for k in ("solc", "solar", "lithe")}
        refs["fixed"] = [peer("alpha", 100, 100)]
        failures, losses = [], []
        gas.competition("sample", peer("candidate", 100, 100), refs, failures, ["swap"], losses)
        self.assertEqual(len(losses), 3)
        self.assertIn("swap vs Solar B (+1 gas)", losses[1])
        self.assertEqual(len(failures), 6)
        self.assertIn("deployment vs Solar C (+0 gas)", failures[2])
        self.assertIn("calls vs Solar B (+1 gas)", failures[3])
        del refs["solar"]
        with self.assertRaisesRegex(ValueError, "Missing Solar"):
            gas.competition("sample", peer("candidate", 100, 100), refs, [], ["swap"], [])

    def test_losses_include_every_frozen_image_without_mixing_their_totals(self):
        def image(name, deploy, paid):
            return gas.price(name, 10, deploy, paid, [True, False])

        candidate = image("candidate", 100, [100, 100])
        series = image("series", 110, [101, 101])
        refs = {k: [series] for k in ("solc", "solar", "lithe", "fixed")}
        refs["solar"] = [series, image("small", 101, [98, 106]), image("other", 120, [110, 95])]
        failures, losses = [], []
        rows = gas.competition("sample", candidate, refs, failures, ["swap", "refund"], losses)
        self.assertEqual(failures, [])
        self.assertIn("Solar · small / series", rows[2])
        self.assertTrue(rows[2].endswith("| 202 | 0 |"))
        self.assertCountEqual(losses, ["sample swap vs Solar small (+2 gas)",
                                       "sample refund vs Solar other (+5 gas)"])

    def test_loss_report_includes_alternate_token_settings(self):
        losses = gas.checked_tables(qualify=True)["losses"].splitlines()
        for history in ("Strict", "Positive"):
            self.assertIn(f"{history} supply vs Solar v04 (+13 gas)", losses)
        self.assertIn("Positive transferFrom.allEqual vs solc v57 (+514 gas)", losses)
        self.assertEqual(len(losses), len(set(losses)))

    def test_alpha_is_mandatory_and_separate_from_competitors(self):
        candidate = peer("candidate", 100, 100)
        refs = {k: [peer(k, 101, 101)] for k in ("solc", "solar", "lithe")}
        for baselines in ([], [candidate, candidate]):
            with self.assertRaisesRegex(ValueError, "one alpha comparison"):
                gas.competition("sample", candidate, dict(refs, fixed=baselines), [], ["swap"], [])
        failures, losses = [], []
        gas.competition("sample", candidate, dict(refs, fixed=[peer("alpha", 99, 99)]),
                        failures, ["swap"], losses)
        self.assertEqual(failures, [])
        self.assertEqual(losses, ["sample swap vs Alpha.2 alpha (+1 gas)"])
        rows = gas.tables(qualify=True)["performance"].splitlines()
        self.assertEqual([s.split(" | ")[0] for s in rows if "Alpha.2" in s], ["| Strict", "| Positive", "| Pool"])
        pool = [s.split(" | ")[2:-1] for s in rows if s.startswith("| Pool") and "PoolLeanOps" in s]
        self.assertEqual(len(pool), 2)
        self.assertEqual(pool[0], pool[1])

    def test_alpha_archive_is_independent_of_the_beta_manifest(self):
        original = Path.read_bytes
        for relative in gas.TAGGED_INPUTS:
            def changed(path):
                data = original(path)
                return data + b" " if path == gas.RESULTS / relative else data

            with self.subTest(path=relative), patch.object(Path, "read_bytes", changed):
                with self.assertRaisesRegex(ValueError, "Stale alpha.2 archive"):
                    gas.tables(qualify=True)

    def test_alpha_bytecode_and_evidence(self):
        original = Path.read_text
        for kind in ("creation", "runtime"):
            target = gas.RESULTS / "token_compilers/alpha" / (kind + ".hex")

            def changed(path):
                text = original(path)
                return text + "00" if path == target else text

            with self.subTest(kind=kind), patch.object(Path, "read_text", changed):
                with self.assertRaisesRegex(ValueError, "Wrong alpha.2 token " + kind):
                    gas.alpha_token()
        saved = json.loads(gas.EVIDENCE.read_bytes())
        del saved["proofs"]["alpha/positive.lean"]
        with patch.object(gas, "EVIDENCE") as path:
            path.read_bytes.return_value = json.dumps(saved).encode()
            with self.assertRaisesRegex(ValueError, "Incomplete beta gas evidence"):
                gas.check_evidence()

    def test_receipt_and_profile_tampering(self):
        read = gas.read
        for case, message in (("status", "Token receipt"), ("price", "Default receipts"),
                              ("alpha", "Alpha receipt"), ("alpha-cost", "Alpha deployment"),
                              ("trace", "Pool receipt"), ("setting", "Pool selection")):
            def changed(path):
                rows = read(path)
                if path.name == "receipts.tsv":
                    if case == "status":
                        rows[1]["status"] = "revert"
                    elif case == "price":
                        rows[1]["gas"] = str(int(rows[1]["gas"]) + 1)
                elif path.parent.name == "alpha":
                    if case == "alpha":
                        rows[1]["status"] = "revert"
                    elif case == "alpha-cost":
                        rows[0]["v00"] = str(int(rows[0]["v00"]) + 1)
                elif path.parent.name == "holdout":
                    if case == "trace" and path.name == "gas.tsv":
                        rows[5]["children"] = "100"
                    elif case == "setting" and path.name == "settings.tsv":
                        rows[5]["token"] += "-changed"
                return rows

            with self.subTest(case=case), patch.object(gas, "read", changed):
                with self.assertRaisesRegex(ValueError, message):
                    gas.tables(qualify=True)


if __name__ == "__main__":
    unittest.main()
