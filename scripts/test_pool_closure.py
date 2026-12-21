"""Regression tests for the verifier's pool statement inventories."""
from pathlib import Path
import re
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import link_proof
import pool_closure as closure
import stable_proof


def audited(profile):
    origin = link_proof.Origin(123, 0)
    if profile == "Stable":
        names = stable_proof.roots(origin)
    else:
        names = link_proof.roots(link_proof.Link(100, 101, 102, profile), origin)
    return names + [f"Hence.{profile}.requested"]


class Inventory(unittest.TestCase):
    def test_approved_theorems_and_contracts(self):
        for profile in ("Stable", "V1", "Liquidity"):
            with self.subTest(profile=profile):
                trusted = closure.ROOT / "trusted"
                header = (trusted / f"{profile}Closure.lean.in").read_text()
                names, contracts = header.split("private def contractRoots")
                pattern = r"``(Hence\.[a-zA-Z0-9_.]+)"
                self.assertCountEqual(re.findall(pattern, names), audited(profile))
                expected = [f"Hence.DSL.Examples.{profile}"]
                if profile == "Stable":
                    expected.append("Hence.Request.StableB")
                self.assertCountEqual(re.findall(pattern, contracts), expected)
                policy = (trusted / f"{profile.lower()}-roots.txt").read_text().splitlines()
                self.assertEqual(policy, sorted(set(policy)))
                for module in ("Hence.DSL.PoolSource", "Hence.DSL.Json", "Hence.EVM.Machine",
                               "StableLink" if profile == "Stable" else "PoolLink"):
                    self.assertIn(module, policy)

    def test_statement_and_constructor_traversal(self):
        # The unused constructor is part of the inductive type. The witness
        # used only in the proof is outside the statement review boundary.
        fixture = """import Lean
inductive Shape where
  | point (x : Nat)
  | pair (a b : Shape)
def proofOnly := Shape.point 1
theorem claim : Nonempty Shape := ⟨proofOnly⟩
def Hence.DSL.abiJson := 3
def Hence.DSL.Contract.abi := 4
def Hence.DSL.Examples.Token := 5
def Pool := 6
private def theoremRoots : List Lean.Name := [``claim]
private def contractRoots : List Lean.Name := [``Pool]
"""
        with TemporaryDirectory() as tmp:
            path = Path(tmp).resolve() / "Probe.lean"
            path.write_text(fixture + (closure.ROOT / "trusted/PoolClosure.lean.in").read_text())
            output = closure.run(closure.ROOT, "env", "lean", "--trust=0", str(path))
        names = [s.split(" ", 2)[2] for s in output.splitlines() if s.startswith("DEF ")]
        self.assertCountEqual(names, ["Shape", "Shape.point", "Shape.pair", "Pool",
                                      "Hence.DSL.abiJson", "Hence.DSL.Contract.abi", "Hence.DSL.Examples.Token"])

    def test_only_local_lean_source(self):
        folder = Path("local")
        trusted = closure.ROOT / "trusted"

        def probe(cwd, *args):
            self.assertEqual(cwd, folder)
            self.assertEqual(args[:-1], ("env", "lean", "--trust=0"))
            source = Path(args[-1]).read_bytes()
            self.assertEqual(source, (trusted / "V1Closure.lean.in").read_bytes() +
                             b"\n" + (trusted / "PoolClosure.lean.in").read_bytes())
            return "".join(f"ROOT {name}\n" for name in audited("V1"))

        with patch.object(closure, "run", side_effect=probe) as run:
            with self.assertRaisesRegex(ValueError, "unknown pool"):
                closure.check(folder, [], "../V1")
            run.assert_not_called()
            with self.assertRaisesRegex(ValueError, "V1 theorem inventory"):
                closure.check(folder, ["#eval IO.println 1"], "V1")
            run.assert_called_once()

    def test_fail_closed(self):
        policy = ["Hence.A", "StableLink"]
        roots = ["Hence.claim"]
        expected = "ROOT Hence.claim\nDEF StableLink p\nDEF Hence.A a\nDEF Hence.A b\n"
        self.assertEqual(closure.validate(expected, roots, policy), (2, 3))
        for changed in (expected + "DEF Surprise.M p\n", expected.replace("DEF StableLink p", ""),
                        expected.replace("StableLink", "PoolLink"), expected + "ROOT Hence.claim\n",
                        expected.replace("Hence.claim", "Hence.weaker"), ""):
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                closure.validate(changed, roots, policy)


if __name__ == "__main__":
    unittest.main()
