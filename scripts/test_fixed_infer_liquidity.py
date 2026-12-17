"""Check role inference independently of package generation and Lean replay."""
from copy import deepcopy
import unittest

from fixed_infer_liquidity import infer
from fixed_liquidity_rule import validate


SLOTS = ["outstanding", "second", "inventory", "unused", "first"]
BOOK = "positions"


def call(target, signature, *args):
    return dict(target=target, signature=signature, args=list(args))


def balance(target):
    return call(target, "balanceOf(address)", "self")


def take(target, amount):
    return call(target, "transferFrom(address,address,uint256)", "sender", "self", amount)


def give(target, amount):
    return call(target, "transfer(address,uint256)", "sender", amount)


def proposal(method, arity, steps, local, reads=(0, 1)):
    writes = [[0, ["temp", 27]]]
    row = dict(steps[0], name=method, following=steps[1:], types=["uint256"] * arity,
               writes=[], effect={"writes": writes})
    if local:
        row["senderBase"] = len(SLOTS)
        writes.insert(0, [len(SLOTS), ["temp", 28]])
    if reads:
        row["reads"] = list(reads)
    return row


def deposit(local=True):
    steps = [balance(4), balance(1), take(4, "temp10"), take(1, "temp22")]
    if not local:
        steps.append(give(2, "arg0"))
    return proposal("enter", 3, steps, local)


class InferLiquidity(unittest.TestCase):
    def test_renamed_fields_and_reordered_layout(self):
        for local in (True, False):
            seed = [take(4, "arg0"), take(1, "arg1")]
            leave = [balance(4), balance(1), give(4, "temp0"), give(1, "temp17")]
            if not local:
                seed = [balance(2), call(2, "totalSupply()"), *seed, give(2, "arg0")]
                leave.insert(2, take(2, "arg0"))
            start = proposal("start", 2, seed, local, () if local else (0, 1))
            start["effect"]["writes"][-1] = [0, ["arg", 0]]
            finish = proposal("leave", 3, leave, local)
            finish["effect"]["writes"].reverse()
            rows = [start, deposit(local), finish]
            before = deepcopy(rows)
            lp = "positions[msg.sender]" if local else "inventory"
            rules = [infer(row, SLOTS, BOOK if local else None) for row in rows]
            self.assertEqual(rows, before)
            self.assertEqual(rules, [(side, name, "first", "second", lp, "outstanding")
                                     for side, name in (("seed", "start"), ("add", "enter"),
                                                        ("remove", "leave"))])
            validate(rules, ["first", "second", "inventory"], True, [], external_inventory=True)

    def test_external_with_unrelated_book(self):
        row = deposit(False)
        row["senderBase"] = len(SLOTS)
        self.assertEqual(infer(row, SLOTS, BOOK),
                         ("add", "enter", "first", "second", "inventory", "outstanding"))

    def test_swap_never_implies_deposit(self):
        steps = [balance(4), balance(1), take(4, "arg0"), balance(4), give(1, "temp8")]
        row = proposal("addLiquidity", 2, steps, False, (0, 1, 3))
        del row["effect"]
        self.assertIsNone(infer(row, SLOTS, BOOK))

    def test_reject_mismatched_requests(self):
        for index, replacement in ((0, balance(4)), (1, take(1, "temp10")),
                                   (2, give(1, "temp22")), (3, give(4, "arg0")),
                                   (3, give(2, "arg1")),
                                   (3, call(2, "transfer(address,uint256)", "self", "arg0")),
                                   (3, give(-1, "arg0")), (3, give(len(SLOTS), "arg0"))):
            with self.subTest(index=index, replacement=replacement):
                row = deposit(False)
                row["following"][index] = replacement
                self.assertIsNone(infer(row, SLOTS, None))

    def test_reject_ambiguous_layout_or_shape(self):
        for writes in ([], [[0, []]], [[5, []]], [[5, []], [0, []], [3, []]],
                       [[5, []], [4, []]], [[5, []], [-1, []]], [[5, []], [5, []]]):
            with self.subTest(writes=writes):
                row = deposit()
                row["effect"]["writes"] = writes
                self.assertIsNone(infer(row, SLOTS, BOOK))
        for bad in ({"types": ["uint256"] * 2}, {"reads": [0]}, {"senderBase": 1},
                    {"effect": None}, {"signature": "balanceOf(uint256)"}, {"name": "_"}):
            self.assertIsNone(infer(dict(deposit(), **bad), SLOTS, BOOK))
        self.assertIsNone(infer(deposit(), SLOTS, None))
        self.assertIsNone(infer(deposit(), SLOTS, "first"))


if __name__ == "__main__":
    unittest.main()
