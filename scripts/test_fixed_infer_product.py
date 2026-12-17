"""Check proposals against mutations and optionally the actual Lean send plans."""
from itertools import product
import os
from pathlib import Path
import unittest

from fixed_infer_product import infer
from fixed_product import obligations, validate


def swap(fee=73, scale=80):
    def balance(slot):
        return dict(target=slot, signature="balanceOf(address)", tag=0x70a08231, args=["self"])

    # A separate leading calculation shifts every read and price temporary.
    return dict(balance(3), name="swap", reads=[0, 1, 3], types=["uint256"] * 2, writes=[],
                before=[["mul", ["arg", 0], ["lit", 997]]], following=[
        dict(balance(1), before=[["lt", ["lit", 0], ["temp", 1]]]),
        dict(target=3, signature="transferFrom(address,address,uint256)", tag=0x23b872dd,
             args=["sender", "self", "arg0"]),
        balance(3),
        dict(target=1, signature="transfer(address,uint256)", tag=0xa9059cbb,
             args=["sender", "temp9"], before=[
                 ["sub", ["temp", 3], ["temp", 1]],
                 ["mul", ["temp", 4], ["lit", fee]],
                 ["mul", ["temp", 5], ["temp", 2]],
                 ["mul", ["temp", 1], ["lit", scale]],
                 ["add", ["temp", 7], ["temp", 5]],
                 ["div", ["temp", 6], ["temp", 8]],
                 ["lt", ["lit", 0], ["temp", 9]],
                 ["le", ["arg", 1], ["temp", 9]],
             ]),
    ])


class Product(unittest.TestCase):
    slots = ["supply", "cash", "shares", "asset"]

    def test_slot_and_rate(self):
        for fee, scale in [(73, 80), (0, 17), (1, 1), (2**180, 2**181)]:
            proposal = infer(swap(fee, scale), self.slots)
            self.assertEqual(proposal, ("swap", "asset", "cash", str(fee), str(scale)))
            validate([proposal], ["asset", "cash"], True)
        for fee, scale in [(2, 1), (0, 0), (True, 2), (-1, 3), (2, 2**256)]:
            self.assertIsNone(infer(swap(fee, scale), self.slots))

    def test_operand_order(self):
        # The four binary choices are independent. Subtraction and division
        # must retain their operand order, and both uses of fee must agree.
        for backwards in product((False, True), repeat=4):
            row = swap()
            ops = row["following"][-1]["before"]
            for term, reverse in zip(ops[1:5], backwards, strict=True):
                if reverse:
                    term[1], term[2] = term[2], term[1]
            self.assertEqual(infer(row, self.slots), ("swap", "asset", "cash", "73", "80"))
        row = swap()
        ops = row["following"][-1]["before"]
        # Reassociate the numerator to (fee * reserve) * received.
        ops[2:3] = [["mul", ["lit", 73], ["temp", 2]], ["mul", ["temp", 6], ["temp", 4]]]
        ops[5][1] = ["temp", 8]
        ops[6][1:] = [["temp", 7], ["temp", 9]]
        for op in ops[-2:]:
            op[2] = ["temp", 10]
        row["following"][-1]["args"][-1] = "temp10"
        self.assertEqual(infer(row, self.slots), ("swap", "asset", "cash", "73", "80"))
        ops[2][1] = ["lit", 74]
        self.assertIsNone(infer(row, self.slots))

    def test_wrong_calls(self):
        for shifts in ({"types": ["uint256"]}, {"reads": [0, 1]}, {"name": "_"},
                       {"following": []}, {"target": -1}, {"writes": [[2, "arg0"]]}):
            self.assertIsNone(infer(dict(swap(), **shifts), self.slots))
        for index, changes in [
                (0, {"signature": "other(address)"}), (0, {"tag": 0}),
                (1, {"target": 1}), (1, {"args": ["sender", "self", "arg1"]}),
                (2, {"args": ["sender"]}), (2, {"target": 1}),
                (3, {"target": 3}), (3, {"args": ["sender", "temp5"]}),
                (3, {"args": ["self", "temp9"]})]:
            row = swap()
            row["following"][index].update(changes)
            self.assertIsNone(infer(row, self.slots), changes)
        for slots in [[], self.slots[:3], ["a", "b", "c", "b"], ["a", "b", "c", "bad.field"]]:
            self.assertIsNone(infer(swap(), slots))

    def test_only_empty_continuation(self):
        empty = dict(tests=[], writes=[], logs=[])
        row = dict(swap(), effect=empty)
        self.assertEqual(infer(row, self.slots), infer(swap(), self.slots))
        for effect in (dict(empty, tests=[["lt", ["lit", 0], ["arg", 0]]]),
                       dict(empty, writes=[[0, ["arg", 0]]]),
                       dict(empty, logs=[{"name": "Paid"}]),
                       dict(empty, unknown=[]), {}, [], None):
            self.assertIsNone(infer(dict(row, effect=effect), self.slots), effect)
        self.assertIsNone(infer(dict(row, writes=[[0, "arg0"]]), self.slots))
        row["following"][-1]["args"][0] = "self"
        self.assertIsNone(infer(row, self.slots))

    def test_wrong_arithmetic(self):
        for index, replacement in [
                (0, ["sub", ["temp", 1], ["temp", 3]]),
                (1, ["mul", ["arg", 0], ["lit", 73]]),
                (2, ["mul", ["temp", 5], ["temp", 1]]),
                (3, ["mul", ["temp", 3], ["lit", 80]]),
                (4, ["add", ["temp", 7], ["temp", 4]]),
                (5, ["div", ["temp", 6], ["temp", 9]]),
                (5, ["div", ["temp", 8], ["temp", 6]]),
                (6, ["le", ["lit", 0], ["temp", 9]]),
                (7, ["le", ["arg", 0], ["temp", 9]])]:
            row = swap()
            row["following"][-1]["before"][index] = replacement
            self.assertIsNone(infer(row, self.slots), replacement)

    @unittest.skipUnless(os.environ.get("FIXED_LEAN") == "1", "set FIXED_LEAN=1 for Lean")
    def test_commuted_price_and_rounding(self):
        import fixed_views as views
        path = Path(__file__).resolve().parents[1] / "examples/fixed/DistinctMarket.lean"
        name = path.stem
        template = path.read_text().replace("received * 997", "997 * received")
        original = "checkedMax (dy ≤ reserve ∧ (first * 1000 + net) * (reserve - dy) ≥ first * 1000 * reserve)"
        self.assertIn(original, template)
        products = [("sellX", "coinX", "coinY", "997", "1000"), ("sellY", "coinY", "coinX", "997", "1000")]
        for reject, price in (
                (False, "checkedMax (dy * (net + 1000 * first) ≤ reserve * net)"),
                (False, "checked (received * (reserve * 997) / (net + 1000 * first))"),
                (True, "checkedMin (reserve * net ≤ dy * (net + 1000 * first))")):
            source = template.replace(original, price)
            plan = views.propose(views._prelude(name, source), name)
            actual = [infer(row, ["coinX", "coinY"]) for row in plan[-1]]
            self.assertEqual(actual, [None, None] if reject else products, price)
            # Force the same proposed rules through Lean even when inference
            # rejects them, so a false positive cannot hide behind Python.
            self.check_rules(name, source, plan[4], products, reject)

    @staticmethod
    def check_rules(name, source, abi, products, reject=False):
        import fixed_views as views
        generated = obligations(products, abi, f"_root_.{name}", "boot", "code", observed=True)
        checks = []
        for _, proof in generated:
            if reject:
                statement, _ = proof.split(" := by", 1)
                proof = f"""{statement} ∨ True := by
  fail_if_success (left; verify_exchange _root_.{name}.methods; done)
  exact Or.inr True.intro
"""
            checks.append(proof)
        module = ("import FormalEVM.IR.Auto.Batch.PairFlow\n" + source +
                  "\nnamespace FormalEVM.ProductTest\nopen IR.Auto IR.Auto.Batch\n" +
                  "set_option maxHeartbeats 16000000\nset_option maxRecDepth 64000\n" +
                  "".join(checks) + "end FormalEVM.ProductTest\n")
        views.fixed._lake("env", "lean", "--trust=0", "--stdin", source=module)

    @unittest.skipUnless(os.environ.get("FIXED_LEAN") == "1", "set FIXED_LEAN=1 for Lean")
    def test_guard_before_reserves(self):
        import fixed_views as views
        from fixed_infer_flows import suggest
        path = Path(__file__).resolve().parents[1] / "examples/fixed/DistinctMarket.lean"
        source = path.read_text().replace("    let first ←", "    require (0 < n)\n    let first ←", 1)
        plan, (slots, account) = views.propose(views._prelude(path.stem, source), path.stem, flow_names=True)
        for row in plan[-1]:
            self.assertEqual(row["before"], [["lt", ["lit", 0], ["arg", 0]]])
        rules = suggest(plan[-1], slots, account)
        self.assertEqual(rules.products, (("sellX", "coinX", "coinY", "997", "1000"),
                                          ("sellY", "coinY", "coinX", "997", "1000")))
        self.check_rules(path.stem, source, plan[4], rules.products)

    @unittest.skipUnless(os.environ.get("FIXED_LEAN") == "1", "set FIXED_LEAN=1 for Lean")
    def test_fixed_plans(self):
        import fixed_views as views
        examples = Path(__file__).resolve().parents[1] / "examples/fixed"
        for name in ("PoolShares", "LiquidityMarket", "SharePool"):
            path = examples / f"{name}.lean"
            source = path.read_text()
            rules = path.with_suffix(".rules").read_text()
            slots = ["coinX", "coinY", "supply"]
            if name == "LiquidityMarket":
                slots.insert(2, "shares")
            if name == "SharePool":
                for old, new in (("coinX", "leftAsset"), ("coinY", "rightAsset"), ("sellX", "trade"),
                                 ("997", "79"), ("1000", "83")):
                    source, rules = source.replace(old, new), rules.replace(old, new)
                    slots = [slot.replace(old, new) for slot in slots]
            plan = views.propose(views._prelude(name, source), name)
            abi, calls = plan[4], plan[-1]
            products = [p for row in calls if (p := infer(row, slots))]
            self.assertEqual(products, [tuple(line.split()[1:]) for line in rules.splitlines()
                                        if line.startswith("product ")], name)
            self.check_rules(name, source, abi, products)


if __name__ == "__main__":
    unittest.main()
