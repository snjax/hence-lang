"""Regression cases for the size passes. Run with python3 -B scripts/test_core_size.py."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from backend.core import codegen, evm, ir
from backend.core.identity import identity
from backend.core.outline import share as outline


def fixture(literal=1, extra=False):
    """Two differently named, otherwise identical branches with a live word at entry."""
    def method(prefix, value):
        arg = prefix + "arg"
        test = prefix + "ok"
        prev, out = arg, prefix + "answer"
        branch = []
        for i in range(64):
            v = prefix + str(i)
            branch.append(ir.Node("mul", (v,), (prev, i+2)))
            prev = v
        branch.append(ir.Node("yield", args=(prev,)))
        body = [ir.Node("lt", (test,), (arg, 100)),
                ir.Node("if", (out,), (test,), blocks=(branch, [ir.Node("yield", args=(value,))])),
                ir.Node("return", args=(out, test) if extra else (out,))]
        return ir.Method(prefix, (("uint256", arg),), ("uint256",)*(2 if extra else 1), body=body)
    return ir.Program("Branches", methods=[method("a", 1), method("b", literal)])


class Failures(unittest.TestCase):
    def test_refusal_tails(self):
        tail = b"\x60\x20\x5f\x52\x60\x20\x5f\xfd"
        items = [("label", "a"), b"\x60\x01" + tail, ("label", "b"), b"\x60\x02" + tail]
        baseline = codegen.share_tails(items, 1)
        shared = codegen.share_tails(items, 1, failures=True)
        self.assertLess(len(codegen.link(shared)[0]), len(codegen.link(baseline)[0]))
        self.assertEqual(codegen.link(shared)[0].count(b"\xfd"), 1)

    def test_equal_refusals(self):
        """Two methods that refuse with the same words have nothing that differs, so one of them only jumps."""
        tail = b"\x60\x01\x60\x20\x5f\x52\x60\x20\x5f\xfd"
        items = [("label", "a"), tail, ("label", "b"), tail]
        code = lambda failures: codegen.link(codegen.share_tails(items, 1, failures=failures))[0]
        self.assertEqual([code(x).count(b"\xfd") for x in (False, True)], [2, 1])

    def test_redirect(self):
        items = [("ref", "a"), b"\x56", ("label", "a"), ("ref", "b"), b"\x56", ("label", "b"), b"\x00"]
        out, moved = codegen.straight(items)
        self.assertEqual(out, [("ref", "b"), b"\x56", ("label", "b"), b"\x00"])
        self.assertEqual(moved, {"a": "b"})
        for keep in ([("ref", "a")] + items, [("ref", "a"), b"\x57"] + items[2:],
                     [b"\x00", ("label", "a"), ("ref", "b"), b"\x56", ("label", "b"), ("ref", "a"), b"\x56"]):
            self.assertEqual(codegen.straight(keep), (keep, {}))


class Sparse(unittest.TestCase):
    def test_exact(self):
        for upper, offset, low in [(1, 160, 1), (1, 160, 17), (3, 241, 65535), (33, 248, 0x123456)]:
            value = (upper << offset) | low
            code, gas = evm.constant(value, 1.08, sparse=True)
            self.assertEqual((gas, evm.effect(code, 0)), (15, 1))
            self.assertLess(len(code), len(evm.push(value)))
            self.assertEqual(evm.constant(value, .05, sparse=True), (evm.push(value), 3))
            stack = []
            for _, op, arg in evm.disassemble(code):
                if op.startswith("push"):
                    stack.append(arg)
                elif op == "dup1":
                    stack.append(stack[-1])
                elif op == "shl":
                    shift = stack.pop()
                    stack[-1] <<= shift
                else:
                    self.assertEqual(op, "or")
                    stack.append(stack.pop() | stack.pop())
            self.assertEqual(stack, [value])


class Conditional(unittest.TestCase):
    def test_shared(self):
        p = fixture()
        q = outline(p, 1.08)
        ir.validate(q)
        self.assertEqual(len(codegen.functions(q)), 1)
        self.assertFalse(p.functions)
        self.assertEqual(p.methods[0].body[1].op, "if")
        out = codegen.compile(p)
        self.assertEqual(len(out.hints["functions"]), 1)
        self.assertLess(len(out.runtime), len(codegen.compile(p, codegen.Options(outline=False)).runtime))

    def test_boundaries(self):
        varied = outline(fixture(literal=2), 1.08)
        ir.validate(varied)
        self.assertTrue(varied.functions)
        self.assertFalse(outline(fixture(), .05).functions)
        # A live comparison either becomes a second output or stays in the caller.
        p = fixture(extra=True)
        q = outline(p, 1.08)
        ir.validate(q)
        self.assertTrue(q.functions)
        for m in q.methods:
            self.assertEqual(len(m.body[-1].args), 2)
        # A user function can already have the obvious generated name.
        p.functions["piece1"] = ir.Function("piece1", (), 0, [ir.Node("return")])
        self.assertIn("piece2", outline(p, 1.08).functions)


class Identity(unittest.TestCase):
    def move(self):
        left = {"family": "caps", "field": "x"}
        right = {"family": "caps", "field": "y"}
        body = [ir.Node("sload", ("a",), attrs=left),
                ir.Node("sload", ("b",), attrs=right),
                ir.Node("sub", ("l",), ("a", "amount")),
                ir.Node("add", ("r",), ("b", "amount")),
                ir.Node("sstore", args=("l",), attrs=left),
                ir.Node("sstore", args=("r",), attrs=right),
                ir.Node("log", args=("amount",)),
                ir.Node("return")]
        return ir.Method("debit", (("uint256", "amount"),), body=body)

    def test_event_remains_unconditional(self):
        m = self.move()
        q = identity(m)
        self.assertEqual(q.body[1:], m.body[-2:])
        self.assertEqual(q.body[0].args, ("amount",))
        updates, skip = q.body[0].blocks
        self.assertEqual(updates[:-1], m.body[:-2])
        self.assertEqual([n.op for n in skip], ["yield"])

    def test_rejects_observable_effects(self):
        m = self.move()
        m.body.insert(1, ir.Node("if", args=("a",), blocks=([ir.Node("yield")], [ir.Node("revert")])))
        self.assertIs(identity(m), m)
        m = self.move()
        m.body[-2].args = ("a",)
        self.assertIs(identity(m), m)
        m = self.move()
        m.body.pop(-2)  # a static call must still fail on an attempted write
        self.assertIs(identity(m), m)
        m = self.move()
        m.body[2].args = ("a", 1)
        self.assertIs(identity(m), m)


class Search(unittest.TestCase):
    def test_several_prices_of_a_byte(self):
        """The search compiles shared functions in several forms and counts their ways, too."""
        for outline in False, True:
            plain, best = (codegen.compile(fixture(), codegen.Options(outline=outline, search=search)) for search in (False, True))
            self.assertEqual([m["signature"] for m in best.hints["methods"]], [m["signature"] for m in plain.hints["methods"]])


if __name__ == "__main__":
    unittest.main()
