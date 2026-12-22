"""Fast release controls. Test the actual Lean replay separately in test_token_compilers."""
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
            path = root / "token_compilers/book/receipts.tsv"
            rows = path.read_text().splitlines()
            for index, delta in ((2, 1), (3, -1)):
                prefix, price = rows[index].rsplit("\t", 1)
                rows[index] = prefix + "\t" + str(int(price) + delta)
            path.write_text("\n".join(rows) + "\n")
            with patch.object(gas, "evidence_inputs", return_value=gas.evidence_inputs(root)):
                with self.assertRaisesRegex(ValueError, "book/receipts.tsv"):
                    gas.check_evidence()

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

    def test_receipt_and_profile_tampering(self):
        read = gas.read
        for case, message in (("status", "Token receipt"), ("price", "Default receipts"),
                              ("trace", "Pool receipt"), ("setting", "Pool selection")):
            def changed(path):
                rows = read(path)
                if path.name == "receipts.tsv":
                    if case == "status":
                        rows[1]["status"] = "revert"
                    elif case == "price":
                        rows[1]["gas"] = str(int(rows[1]["gas"]) + 1)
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
