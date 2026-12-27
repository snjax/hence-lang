#!/usr/bin/env python3
"""The passes after scheduling: which code they may touch, and that nothing changes where nothing is shared.

    python3 -B scripts/test_core_link.py
"""
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT/"scripts")]
from backend.core import cfg, codegen, compact, evm, ir, upgrade
import core


def build(program, **options):
    return codegen.compile(program, codegen.Options(**options))


def bounds(out):
    return [m["gas"]["max"] for m in out.hints["methods"]]


class Aliases(unittest.TestCase):
    def program(self):
        return ir.Program("Read", methods=[ir.Method(name, returns=("uint256",), body=[ir.Node("return", args=(value,))])
                                           for name, value in (("current", 71), ("retained", 71), ("another", 71), ("old", 71), ("different", 73))])

    def test_equal_methods_have_one_entry(self):
        apart, out = build(self.program(), aliases=False), build(self.program())
        self.assertLess(len(out.runtime), len(apart.runtime))
        self.assertEqual(bounds(out), bounds(apart))
        entry = {m["name"]: m["entry"] for m in out.hints["methods"]}
        self.assertEqual(len(set(entry.values())), 2)
        self.assertNotEqual(entry["different"], entry["current"])

    def test_what_stays(self):
        block = [b"\x60\x02", b"\x00"]
        both = lambda before, *marks: [("label", "first"), *block, before, ("label", "next"), *marks, *block]
        # Code that falls into the block, a place that the hints describe, and a name that is neither an entry nor a return point.
        self.assertEqual(compact.returns(both(b"\x80"), {"first", "next"}), both(b"\x80"))
        self.assertEqual(compact.returns(both(b"\x00", ("at", "call")), {"first", "next"}), both(b"\x00", ("at", "call")))
        self.assertEqual(compact.returns(both(b"\x00"), {"first"}), both(b"\x00"))
        self.assertEqual(compact.returns(both(b"\x00"), {"first", "next"}), [("data", "next"), ("label", "first"), *block, b"\x00"])

    def test_ends_that_open_the_lock(self):
        """The hints say of such a write only where it is and which constant it stores. A call has results of its own."""
        def ends(op, **attrs):
            place = lambda: ("at", op, cfg.Inst(op, None, (0, 0), attrs=attrs), ())
            return [x for name in "ab" for x in (("label", f"m/back~{name}"), b"\x5f", b"\x5f", place(), b"\x5d", b"\x00")]
        lock, other = ({"family": f"{f}+0", "transient": True} for f in (ir.LOCK, "seen"))
        kept = lambda items: [x[1] for x in compact.returns(items, set()) if x[0] == "label"]
        self.assertEqual(kept(ends("store", **lock)), ["m/back~a"])
        self.assertEqual(kept(ends("store", **other)), ["m/back~a", "m/back~b"])
        self.assertEqual(kept(ends("call")), ["m/back~a", "m/back~b"])
        version = json.loads(core.specification(ROOT/"tests/core/unseen/adapted/DeadlineEscrow.hence", "--version"))
        program, places = upgrade.lower(version, None)
        apart, out = (codegen.compile(program, codegen.Options(aliases=x), places=places) for x in (False, True))
        opened = lambda x: {s["pc"] for s in x.hints["lock"]["sites"] if s.get("value") == 0}
        self.assertLess(len(opened(out)), len(opened(apart)))
        for x in apart, out:
            stores = {pc for pc, op, _ in evm.disassemble(x.runtime) if op == "tstore"}
            self.assertEqual({s["pc"] for s in x.hints["lock"]["sites"] if s["op"] == "tstore"}, stores)
        self.assertEqual(bounds(out), bounds(apart))

    def test_refusals_are_not_ends(self):
        block = [b"\x5f", b"\x5f", b"\xfd"]
        code = [("label", "first"), *block, ("label", "next"), *block]
        self.assertEqual(compact.returns(code, {"first", "next"}), code)


class Places(unittest.TestCase):
    def test_labels_behind_each_other(self):
        code = [("label", "a"), ("data", "x"), ("label", "b"), ("label", "c"), b"\x00", ("label", "d"), b"\x00"]
        out = compact.adjacent(code)
        self.assertEqual([x[1] for x in out if x[0] == "label"], ["a", "d"])
        (before, marks, _), (after, named, _) = codegen.link(code), codegen.link(out)
        self.assertEqual((before.count(b"\x5b"), after.count(b"\x5b")), (4, 2))
        self.assertEqual({named[x] for x in "abcx"}, {0})
        self.assertEqual(set(marks), set(named))

    def test_a_name_between_is_still_a_jump_target(self):
        """The block of b stands for the one of c, whose name comes before it, and the code of a falls into b."""
        block = [b"\x60\x02", b"\x00"]
        code = [("ref", "m/back~c"), b"\x56", ("label", "a"), ("label", "m/back~b"), *block, ("label", "m/back~c"), *block]
        out = compact.adjacent(compact.returns(code, set()))
        code, named, _ = codegen.link(out)
        self.assertEqual(code.count(b"\x5b"), 1)
        self.assertEqual({code[named[x]] for x in ("a", "m/back~b", "m/back~c")}, {0x5b})

    def test_code_between(self):
        code = [("label", "a"), b"\x50", ("label", "b"), ("ref", "a"), b"\x57", ("label", "c"), b"\x00"]
        self.assertEqual(compact.adjacent(code), code)


class Calls(unittest.TestCase):
    """TwoLogs has a transition without a result, and both methods have its arguments on the stack in the other order."""
    @classmethod
    def setUpClass(cls):
        core.tactics("compiled")
        said = json.loads(core.specification(ROOT/"tests/core/small/TwoLogs.hence", "--version"))
        program, places = upgrade.lower(said, None)
        cls.out = {(void, order): codegen.compile(program, codegen.Options(void_returns=void, order_calls=order), places=places)
                   for void in (False, True) for order in (False, True)}

    def test_no_word_is_handed_back(self):
        for order in False, True:
            plain, void = self.out[False, order], self.out[True, order]
            self.assertLess(len(void.runtime), len(plain.runtime))
            self.assertTrue(all(a < b for a, b in zip(bounds(void), bounds(plain), strict=True)))

    def test_order_of_the_arguments(self):
        for void in False, True:
            plain, order = self.out[void, False], self.out[void, True]
            self.assertLess(len(order.runtime), len(plain.runtime))
            self.assertEqual(bounds(order), bounds(plain))

    def test_swap(self):
        self.assertEqual(compact.swap_top(("a", "b", "c", "d"), 2), ("c", "b", "a", "d"))
        self.assertEqual(compact.swap_top(("a", "b"), None), ("a", "b"))


class Lock(unittest.TestCase):
    """At a high price of a byte a piece could begin with the test of the lock, and each method would ask on its own."""

    def test_the_lock_is_tested_once(self):
        version = json.loads(core.specification(ROOT/"tests/core/unseen/adapted/WrappedEther.hence", "--version"))
        program, places = upgrade.lower(version, None)
        bare, whole = codegen.reserved(program)
        self.assertEqual([len(b.body)+3 for b in bare.methods], [len(m.body) for m in program.methods])
        self.assertEqual([sorted(map(id, m.body)) for m in whole(bare).methods], [sorted(map(id, m.body)) for m in program.methods])
        for price in 0, 14, 30:
            out = codegen.compile(program, codegen.Options(byte_price=price), places=places)
            self.assertEqual(sum(op == "tload" for _, op, _ in evm.disassemble(out.runtime)), 1, price)


if __name__ == "__main__":
    unittest.main()
