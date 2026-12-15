"""Exercise rule batching, a rejected last clause, and the one-proof interface."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

import fixed_rules
from fixed_property import fixed

ROOT = fixed.ROOT
EXAMPLES = ROOT / "examples/fixed"


class Rules(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.folder = Path(tmp.name)
        self.doc = self.folder / "Count.rules"
        self.out = self.folder / "CountProof.lean"

    def test_parse(self):
        for text in ("", "# comment", "unknown x", "nondecreasing", "post increase",
                     "post ! n == 1", "sends sellX token.eval(1);", "constant x\nnondecreasing x",
                     "constant x\npost sellX x == x\npost sellX x == x # repeated",
                     "nondecreasing x/2", "post increase total := 0"):
            with self.subTest(text=text), self.assertRaisesRegex(ValueError, "Count.rules"):
                self.doc.write_text(text)
                fixed_rules.read(self.doc)

    def test_document(self):
        source = EXAMPLES / "Product.lean"
        rules = fixed_rules.read(source.with_suffix(".rules"))
        self.assertEqual((rules.order, rules.query), ("nondecreasing", "x*y"))
        spec, proof, request = rules.assemble(source, "z3", None)
        self.assertIn("def Delivery : Prop := Measure ∧ Post1 ∧ Post2 ∧ Sends1 ∧ Sends2", spec)
        self.assertIn("⟨deliveredMeasure, deliveredPost1, deliveredPost2, deliveredSends1, deliveredSends2⟩", request)
        self.assertEqual(proof.count("theorem checked"), 5)
        self.assertEqual(request.count("#print axioms delivered"), 1)
        self.assertEqual(spec.count("#eval IO.println"), 1)
        self.assertNotIn("IR.Auto", spec)
        self.assertNotIn("Certified", request)
        for name, expr in (*rules.posts, *rules.sends):
            self.assertIn(f'"{name}" from "{expr}"', spec)

    def cli(self, *args):
        return subprocess.run([sys.executable, "-B", "scripts/fem.py", *args, "--rules", self.doc],
                              cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    def test_ambiguous(self):
        source = EXAMPLES / "Count.lean"
        self.doc.write_text("nondecreasing total")
        for flags in (("prove", source),
                      ("prove", source, "--engine", "fixed", "--constant", "total"),
                      ("certify", source, self.out, "--engine", "fixed", "--post", "increase", "total == 0")):
            p = self.cli(*flags)
            self.assertNotEqual(p.returncode, 0, p.stdout)
            self.assertIn("--rules", p.stdout)
            self.assertFalse(self.out.exists())

    def check(self, text, name="Count", policy=None):
        self.doc.write_text(text)
        return self.cli("prove", EXAMPLES / f"{name}.lean", "--engine", "fixed", "--out", self.out,
                        *(["--trust", policy] if policy else []))

    @unittest.skipUnless("--lean" in sys.argv, "requires Lean")
    def test_lean(self):
        prefix = "nondecreasing total\npost increase result.total == total + args.n\n"
        bad = self.check(prefix + "post increase result.total == total")
        self.assertNotEqual(bad.returncode, 0, bad.stdout)
        self.assertIn("omega could not prove", bad.stdout)
        self.assertFalse(self.out.exists())
        good = self.check(prefix)
        self.assertEqual(good.returncode, 0, good.stdout)
        self.assertIn("theorem delivered : Delivery := ⟨deliveredMeasure, deliveredPost1⟩", self.out.read_text())

    @unittest.skipUnless("--solver" in sys.argv, "requires solver")
    def test_solver(self):
        text = (EXAMPLES / "Product.rules").read_text()
        broken = text.replace("coinX.transfer(msg.sender", "coinY.transfer(msg.sender")
        self.assertNotEqual(text, broken)
        bad = self.check(broken, "Product", policy)
        self.assertNotEqual(bad.returncode, 0, bad.stdout)
        self.assertFalse(self.out.exists())
        sidecar = self.out.with_suffix(".lean.trust.json")
        self.assertFalse(sidecar.exists())
        good = self.check(text, "Product", policy)
        self.assertEqual(good.returncode, 0, good.stdout)
        report = json.loads(sidecar.read_text())
        self.assertEqual(report["theorem"], "FormalEVM.Request.delivered")
        self.assertTrue(any(row["provider"] == policy for row in report["additional"]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--solver", choices=("z3", "cvc5"))
    policy = parser.parse_args().solver
    unittest.main(argv=[sys.argv[0]])
