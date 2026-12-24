"""Exercise receipt consistency independently of the Lean replay tests."""
from copy import deepcopy
import subprocess
import sys
import unittest

from auto_conformance import digest, summarize
from verify_fixed import ROOT
from verify_inventory import obj


class Receipts(unittest.TestCase):
    def setUp(self):
        self.code = b"source", b"init", b"runtime"
        hashes = {k + "Sha256": digest(v) for k, v in zip(("source", "creation", "runtime"), self.code)}
        files = {"source.hence": hashes["sourceSha256"], "plan.json": digest(b"plan"),
                 "abi.json": digest(b"abi")}
        for key, blob in zip(("creation.hex", "runtime.hex"), self.code[1:]):
            files[key] = digest(b"0x" + blob.hex().encode() + b"\n")
        self.manifest = files
        self.paths = dict(**hashes, trust="kernel", witness={"paths": {"get": [["get", 65536, []]]}})
        self.prices = dict(**hashes, trust="kernel", methods={"get": 3000}, unmatched=500,
                           creation=dict(initSha256=hashes["creationSha256"], gas=150000, inputs=0))

    def result(self, *, stored=False, gas=False, paths=False, profile="Deploy", report=None):
        return summarize(*self.code, obj(self.manifest), profile, report and report["policy"], report,
                         self.prices if gas else None, self.paths if paths else None, stored=stored)

    def test_scope(self):
        book = self.result(paths=True)
        self.assertEqual(book["obligations"]["fundedOutcome"]["status"], "open")
        self.assertEqual(book["obligations"]["creationBudget"]["status"], "open")
        self.assertEqual(book["obligations"]["reachableEntries"]["steps"], {"get": 1})
        self.assertEqual(book["inventories"]["paths"]["profile"], "paths")
        priced = self.result(stored=True, gas=True)
        self.assertEqual(priced["obligations"]["reachableEntries"]["status"], "open")
        self.assertEqual(priced["obligations"]["fundedOutcome"]["status"], "conditional")
        self.assertEqual(priced["profile"], "auto-Deploy-gas")
        self.assertNotIn("supplementaryGas", priced["inventories"])
        for name in ("Parameter", "Batch"):
            extra = self.result(profile=name, gas=True, paths=True)
            inv = extra["inventories"]
            self.assertEqual(inv["paths"]["profile"], "paths-factory")
            self.assertEqual(inv["supplementaryGas"]["profile"], extra["profile"] + "-gas")
            self.assertNotEqual(inv["delivery"]["sha256"], inv["supplementaryGas"]["sha256"])

    def test_indexed(self):
        for profile, paths, history, writes in (
            ("relation", "paths", "Plain", "Writes"),
            ("relation-batch", "paths-factory", "Factory", "JointWrites"),
        ):
            result = self.result(profile=profile, paths=True)
            self.assertEqual(result["inventories"]["paths"]["profile"], paths)
            rules = result["obligations"]
            self.assertEqual(rules["history"]["theorem"], "IR.Auto.Relation.Lifecycle." + history)
            self.assertEqual(rules["writes"]["theorem"], "IR.Auto.Relation." + writes)
            self.assertEqual(rules["allocation"]["status"], "conditional")
            self.assertEqual(rules["reachableEntries"]["status"], "proved")
            for key in ("fundedOutcome", "creationBudget"):
                self.assertEqual(rules[key]["status"], "open")
                self.assertIn("--gas", str(rules[key]))
            for stored in (True, False):
                priced = self.result(profile=profile, stored=stored, gas=True, paths=True)
                receipts = priced["inventories"]
                self.assertEqual(receipts["delivery" if stored else "supplementaryGas"]["profile"],
                                 "auto-" + profile + "-gas")
                funded = priced["obligations"]["fundedOutcome"]
                self.assertEqual(funded["theorem"], "IR.Auto.Relation.Fulfilled")
                self.assertIn("capacity", funded["exception"])
                self.assertEqual(priced["obligations"]["creationBudget"]["status"], "conditional")

    def test_mismatched_input(self):
        with self.assertRaisesRegex(ValueError, "missing Auto package gas"):
            self.result(stored=True)
        for row, key in [(self.paths, k+"Sha256") for k in ("source", "runtime", "creation")] + [
                (self.prices, "sourceSha256"), (self.prices, "runtimeSha256"),
                (self.prices["creation"], "initSha256"), (self.manifest, "creation.hex")]:
            old, row[key] = row[key], digest(b"another program")
            with self.assertRaisesRegex(ValueError, "different deployment"):
                self.result(gas=True, paths=True)
            row[key] = old
        self.prices["methods"]["extra"] = 1000
        with self.assertRaisesRegex(ValueError, "entry sets"):
            self.result(gas=True, paths=True)
        self.paths["witness"]["paths"]["get"] = []
        with self.assertRaisesRegex(ValueError, "missing Auto entry path"):
            self.result(paths=True)

    def test_trust(self):
        report = {"policy": "native", "additional": [{"provider": "native"}]}
        self.paths["trust"] = self.prices["trust"] = report
        with self.assertRaisesRegex(ValueError, "kernel"):
            self.result(paths=True)
        with self.assertRaisesRegex(ValueError, "trust digest"):
            self.result(report=report)
        self.manifest["trust.json"] = digest(obj(report))
        self.result(report=report, gas=True, paths=True, stored=True)
        self.prices["trust"] = deepcopy(report)
        self.prices["trust"]["additional"].clear()
        with self.assertRaisesRegex(ValueError, "gas trust"):
            self.result(report=report, gas=True, paths=True, stored=True)
        self.paths["trust"] = {"policy": "z3"}
        with self.assertRaisesRegex(ValueError, "policy differs"):
            self.result(report=report, paths=True)

    def test_flag(self):
        for command in ("build", "verify"):
            r = subprocess.run([sys.executable, "-B", "scripts/hence_alpha.py", command,
                                "examples/fixed/Token.hence", "unused", "--engine", "fixed", "--qualify"],
                               cwd=ROOT, capture_output=True, text=True)
            self.assertEqual(r.returncode, 2, r.stderr)
            self.assertIn("--qualify requires an Auto contract", r.stderr)


if __name__ == "__main__":
    unittest.main()
