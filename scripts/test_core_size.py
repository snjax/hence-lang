"""Regression cases for the size passes. Run with python3 -B scripts/test_core_size.py."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from backend.core import codegen, evm, ir, layout, opt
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


class PackedWrites(unittest.TestCase):
    places = {"book": layout.Place("book", "direct", 0, ("uint8",),
                                   (layout.Field("x", 0, 0, 128), layout.Field("y", 0, 128, 128)))}

    def update(self, key, field, amount):
        old, new = f"old{amount}", f"new{amount}"
        at = {"family": "book", "field": field}
        return [ir.Node("sload", (old,), (key,), at), ir.Node("add", (new,), (old, amount)),
                ir.Node("sstore", (), (key, new), at)]

    def test_aliases(self):
        # Write x[i], then x[j], then y[i]. Keys may coincide at run time.
        nodes = self.update("i", "x", 1) + self.update("j", "x", 2) + self.update("i", "y", 3)
        names = opt.Names()
        body = opt.simplify(opt.lower(nodes, self.places, names), names)
        self.assertEqual([n.op for n in body if n.op in ("load", "store")], ["load", "store"] * 2)
        for j in (0, 1):
            storage = [(7 << 128) + 11, (13 << 128) + 17]
            expected = list(storage)
            expected[0] += (3 << 128) + 1
            expected[j] += 2
            env = {"i": 0, "j": j}
            for n in body:
                args = [env[v] if isinstance(v, str) else v for v in n.args]
                if n.op == "store":
                    storage[args[0]] = args[1]
                else:
                    env[n.out[0]] = storage[args[0]] if n.op == "load" else opt.arithmetic(n.op, args)
            self.assertEqual(storage, expected)

    def test_keep_observations(self):
        first = self.update("i", "x", 1)
        last = self.update("i", "y", 3)
        for barrier in ("invoke", "call", "staticcall", "create", "log", "if", "loop", "return"):
            nodes = first + [ir.Node(barrier)] + last
            self.assertEqual(opt.pair_writes(nodes, self.places), nodes)
        # A later input reads an earlier write through a possible alias.
        nodes = first + self.update("j", "x", 2) + self.update("i", "x", 3)
        self.assertEqual(opt.pair_writes(nodes, self.places), nodes)
        # A read of y[j] must still see the old y[i] if i == j.
        read = ir.Node("sload", ("seen",), ("j",), {"family": "book", "field": "y"})
        nodes = first + [read] + last
        self.assertEqual(opt.pair_writes(nodes, self.places), nodes)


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
        self.assertEqual([n.op for n in q.body], ["if"])
        self.assertEqual(q.body[0].args, ("amount",))
        updates, skip = q.body[0].blocks
        self.assertEqual(updates, m.body)
        self.assertEqual(skip, m.body[-2:])

    def test_single_update_and_shared_tail(self):
        m = self.move()
        m = ir.Method("debit", (("uint112", "amount"),),
                      body=[m.body[i] for i in (0, 2, 4, 6, 6, 7)])
        q = identity(m)
        self.assertEqual(q.body[1:], m.body[3:])
        updates, skip = q.body[0].blocks
        self.assertEqual(updates[:-1], m.body[:3])
        self.assertEqual([n.op for n in skip], ["yield"])

    def test_identity_respects_both_size_limits(self):
        p = ir.Program("Moves", methods=[self.move()])
        options = codegen.Options(fixed=False, packing=False)
        for too_big in (ir.TooLong("runtime", codegen.LIMIT+1), unittest.mock.Mock(creation=bytes(codegen.START+1))):
            fallback = object()
            with patch.object(codegen, "compiled", side_effect=[too_big, fallback]) as emit:
                self.assertIs(codegen.composed(p, options, None, None), fallback)
                self.assertIsNot(emit.call_args_list[0].args[0], p)
                self.assertIs(emit.call_args_list[1].args[0], p)

    def test_unsigned_disjunction(self):
        defs = {"enough": ("ge", ("a", "n")), "unlimited": ("eq", ("a", evm.MAX))}
        for args in (("enough", "unlimited"), ("unlimited", "enough")):
            self.assertEqual(opt.fold("or", args, defs), "enough")
        self.assertEqual(opt.fold("or", ("enough", 1), defs), 1)
        self.assertIsNone(opt.fold("or", ("a", 1), defs))
        for cmp in (("gt", ("a", "n")), ("ge", ("n", "a"))):
            defs["enough"] = cmp
            self.assertIsNone(opt.fold("or", ("enough", "unlimited"), defs))

    def test_nested_write_invalidates_load(self):
        for op in ("sstore", "tstore"):
            store = ir.Node(op, args=(1,), attrs={"family": "x"})
            nested = ir.Node("if", args=("a",), blocks=([store], []))
            self.assertIn(opt.Simplify.key(store, ())[:2], opt.conflicts(nested))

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
