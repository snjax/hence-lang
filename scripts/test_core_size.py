"""Regression cases for the size passes. Run with python3 -B scripts/test_core_size.py."""
from pathlib import Path
from types import SimpleNamespace
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from backend.core import cfg, codegen, deadlines, evm, forward, ir, layout, nat, opt, outline as pieces, share, stack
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


class FieldNames(unittest.TestCase):
    def test_names_are_local(self):
        program = ir.parse("""contract Distinct
storage a() { value: 64 }
storage b() { value: 8 }
method set(uint256 x) {
  sstore a.value (and x 18446744073709551615)
  sstore b.value (and x 255)
}
""")
        result = share.share(program, codegen.Options(runs=1, width=24))
        self.assertEqual({name: f.fields for name, f in result.families.items()},
                         {"a": (("value", 64),), "b": (("value", 8),)})
        self.assertEqual([n.attrs["family"] for n in result.methods[0].body if n.op == "sstore"], ["a", "b"])


class StackArguments(unittest.TestCase):
    def test_same_operands_different_lifetimes(self):
        engine = stack.Scheduler(SimpleNamespace(leaves={}, liveness=lambda: {}))
        words = ("x", "y")

        def prepare(keep=(), dead=()):
            return engine.prepare(words, ("y",), set(keep), set(dead))[1:]

        self.assertEqual(prepare(dead=["x"]), (b"\x50", ()))         # POP
        self.assertEqual(prepare(keep=["y"]), (b"\x81", words))     # DUP2
        self.assertEqual(prepare(), (b"\x90", ("x",)))             # SWAP1
        self.assertEqual(engine.prepare(words, ("y", "x", "y"), set(), set())[1:], (b"\x81", ()))
        self.assertEqual(engine.prepare(words, (), set(), set())[1:], (b"", words))

    def test_repeated_suffix(self):
        # Both (1, 2) and (1, 0, 1, 2) start with 1. Extend the longer match.
        goal = (0, 1, 0, 1, 2)
        self.assertEqual(stack.arrange(goal[1:], goal, (False,)*3, (None,)*3, 1), (4, (("dup", 2),)))
        # A full match can still need another copy below the arguments.
        _, moves = stack.arrange(goal, goal, (True, False, False), (None,)*3, 1)
        words = list(goal)
        for op, i in moves:
            if op == "dup":
                words.insert(0, words[i-1])
            else:
                self.assertEqual(op, "swap")
                words[0], words[i] = words[i], words[0]
        self.assertEqual(tuple(words[:5]), goal)
        self.assertIn(0, words[5:])

    def test_long_call(self):
        # A shared routine with repeated arguments and two cheap constants.
        frame = (0, 5, 9, 7, 8, 1, 3, 6)
        args = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 1, 5, 4)
        loads = (None, None, 14.4, None, 5.16, None, None, None, None, None)
        _, moves = stack.arrange(frame, args, (False,)*10, loads, 1.08)
        words = list(frame)
        for op, i in moves:
            if op == "dup":
                self.assertTrue(1 <= i <= 16)
                words.insert(0, words[i-1])
            else:
                self.assertEqual(op, "load")
                self.assertIsNotNone(loads[i])
                words.insert(0, i)
        self.assertEqual(tuple(words), args + frame)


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
    def test_merge_preserves_names_from_previous_passes(self):
        # The second read forwards to the first when the two tests of p merge.
        def read(v):
            return ir.Node("sload", (v,), attrs={"family": "time"})
        n = ir.Node
        first = n("if", args=("p",), blocks=(
            [read("hi~1"), n("log", args=("hi~1",)), n("yield")], [n("yield")]))
        second = n("if", ("z",), ("p",), blocks=(
            [read("hi~2"), n("yield", args=("hi~2",))], [n("yield", args=(1,))]))
        names = opt.Names()
        nodes = opt.inline(ir.Program("Clock"), [first, second, n("return", args=("z",))], names)
        merged = opt.optimize(nodes, names)
        self.assertEqual([x.op for x in merged], ["if", "return"])
        yes, no = merged[0].blocks
        self.assertEqual([x.op for x in yes], ["sload", "log", "yield"])
        self.assertEqual(yes[-1].args, yes[0].out)
        self.assertEqual(no[-1].args, (1,))

    def test_substitution_cycle_is_an_error(self):
        s = opt.Simplify(opt.Names())
        s.sub = {"a": "b", "b": "c"}
        self.assertEqual(s.atom("a"), "c")
        s.sub["c"] = "a"
        with self.assertRaisesRegex(ir.IRError, "cyclic SSA"):
            s.atom("a")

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

    def test_wide_arms(self):
        # Three copies are cheap enough to share when only one runs.
        def arm(name, a, b):
            return [ir.Node("muldiv", (name,), (a, b, "d")), ir.Node("yield", args=(name,))]
        inner = ir.Node("if", ("t",), ("y",), blocks=(arm("u", "a", "b"), arm("v", "b", "c")))
        outer = ir.Node("if", ("r",), ("x",), blocks=(arm("w", "a", "c"), [inner, ir.Node("yield", args=("t",))]))
        method = ir.Method("price", tuple(("uint256", x) for x in "abcdxy"), ("uint256",),
                           body=[outer, ir.Node("return", args=("r",))])
        p = ir.Program("Branches", methods=[method])
        ir.validate(p)
        q = outline(p, 3)
        self.assertEqual(len(q.functions), 1)
        self.assertEqual(sum(n.op == "invoke" for _, nodes in pieces.blocks(q.methods[0].body) for n in nodes), 3)
        self.assertFalse(outline(p, 1).functions)
        self.assertFalse(outline(p, 3, results=0).functions)
        self.assertFalse(outline(p, 3, barred=set(pieces.bodies(p))).functions)

    def test_reindex_only_changed_bodies(self):
        p, cache = fixture(), {}
        old = pieces.pieces(p, cache=cache)
        left, right = pieces.bodies(p)
        previous = cache[right, False][1]
        q = pieces.copied(p, {left})
        q.methods[0].body[1].blocks[0][0].args = ("aarg", 700)
        current = pieces.pieces(q, cache=cache)
        self.assertNotEqual(old, current)
        self.assertIs(cache[right, False][1], previous)
        self.assertEqual(list(current.items()), list(pieces.pieces(q).items()))
        self.assertEqual(pieces.pieces(q, {left}, True, cache), pieces.pieces(q, {left}, True))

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


class RangeFacts(unittest.TestCase):
    def test_bounds_follow_the_path(self):
        x = nat.word(["amount"], 100)
        total = nat.add(x, nat.ONE)
        start = nat.Path(None)
        self.assertEqual(start.bounds(total), (1, 101))
        left, right = start.fork(), start.fork()
        for branch, lower, upper in ((left, 5, 14), (right, 12, 70)):
            self.assertEqual(branch.bounds(total), (1, 101))
            branch.floor(x, lower)
            self.assertEqual(branch.bounds(total), (lower+1, 101))
            branch.cap(x, upper)
            self.assertEqual(branch.bounds(total), (lower+1, upper+1))
        self.assertEqual(start.bounds(total), (1, 101))
        start.common_facts(left, right)
        self.assertEqual(start.bounds(total), (6, 71))

    def test_comparison_and_recursion(self):
        a, b, c = [nat.word([s], 100) for s in "abc"]
        q = nat.div(nat.mul(a, nat.lit(7)), b)
        p = nat.Path(None)
        p.floor(b, 1)
        self.assertEqual(p.hi(q), 700)
        p.assume(nat.compare("le", a, c))
        p.assume(nat.compare("le", c, b))
        self.assertEqual(p.hi(q), 7)
        # The same question inside its own comparison must stop the cycle.
        p.asking.add(q.id)
        self.assertEqual(p.hi(q), 700)
        p.asking.clear()
        self.assertEqual(p.hi(q), 7)

    def test_join_preserves_only_common_conditions(self):
        a, b = [nat.word([s], 100) for s in "ab"]
        c = nat.compare("eq", a, b)
        v = nat.ite(c, nat.lit(3), nat.lit(9))
        p = nat.Path(None)
        self.assertEqual(p.bounds(v), (3, 9))
        left, right = p.fork(), p.fork()
        left.assume(c)
        self.assertEqual(left.bounds(v), (3, 3))
        p.common_facts(left, right)
        self.assertEqual(p.bounds(v), (3, 9))
        right.assume(c)
        p.common_facts(left, right)
        self.assertEqual(p.bounds(v), (3, 3))


class ScaledLimits(unittest.TestCase):
    def test_thresholds(self):
        flag, amount = nat.word(["which"], 1), nat.word(["a"], evm.MAX)
        path = nat.Path(None)
        factor = nat.ite(flag, nat.lit(3), nat.lit(5))
        for args in ((factor, amount), (amount, factor)):
            product = nat.term("mul", *args)
            for op, cap, x, y in (("lt", 15, 4, 2), ("le", 15, 5, 3), ("lt", 17, 5, 3), ("lt", 1, 0, 0)):
                self.assertEqual(path.scaled_limit(op, product, nat.lit(cap)),
                                 (amount, nat.ite(flag, nat.lit(x), nat.lit(y))))

    def test_keep_original(self):
        flag, amount = nat.word(["which"], 1), nat.word(["a"], evm.MAX)
        path = nat.Path(None)

        def limit(op="le", unit=nat.ONE, cap=nat.lit(10), q=amount):
            product = nat.term("mul", q, nat.ite(flag, unit, nat.lit(3)))
            return path.scaled_limit(op, product, cap)
        self.assertIsNone(limit(op="eq"))
        self.assertIsNone(limit(unit=nat.ZERO))
        self.assertIsNone(limit(unit=amount))
        self.assertIsNone(limit(cap=nat.ZERO, op="lt"))
        self.assertIsNone(limit(cap=amount))
        self.assertIsNone(limit(q=nat.word(["small"], 100)))


class EntryBounds(unittest.TestCase):
    def guards(self, typ, limit, op="ge", before=(), error=None):
        m = ir.Method("at", ((typ, "index"),))
        b = cfg.Builder(ir.Program("Indices", methods=[m]), opt.Names(), m)
        check = ir.Node(op, ("ok",), (limit, "index"))
        fail = ir.Node("revert", attrs=error or {})
        branch = ir.Node("if", args=("ok",), blocks=([ir.Node("yield")], [fail]))
        b.entry(True, [*before, check, branch])
        # The value and minimum calldata length checks always stay.
        return sum(n.op == "guard" for n in b.block.insts)

    def test_unsigned_bound_implies_clean_encoding(self):
        for typ, limit in (("int8", 127), ("int128", 2**127-1), ("uint8", 255),
                           ("address", 2**160-1), ("bool", 1)):
            with self.subTest(typ=typ):
                self.assertEqual(self.guards(typ, limit), 2)
                self.assertEqual(self.guards(typ, limit+1), 3)
        self.assertEqual(self.guards("bytes1", 1), 3)
        for op in ("le", "sgt", "slt", "ne"):
            self.assertEqual(self.guards("int128", 2, op), 3)

    def test_other_observations_still_require_abi_check(self):
        for op in ("load", "invoke", "call", "store", "return", "revert", "log"):
            with self.subTest(op=op):
                self.assertEqual(self.guards("int128", 2, before=[ir.Node(op)]), 3)
        self.assertEqual(self.guards("int128", 2, error={"error": "InvalidIndex"}), 3)


class SharedReads(unittest.TestCase):
    fields = {"params": ir.Family("params", fields=(("rate", 16), ("cap", 16)))}
    places = layout.allocate(fields.values())
    rate = ir.Node("sload", ("rate",), attrs={"family": "params", "field": "rate"})
    cap = ir.Node("sload", ("cap",), attrs={"family": "params", "field": "cap"})
    call = ir.Node("invoke", ("value",), ("amount",), {"function": "fee"})
    guard = ir.Node("if", args=("arg",), blocks=([ir.Node("yield")], [ir.Node("revert")]))
    result = ir.Node("return", args=("rate",))

    def plans(self, body, places=None):
        fee = ir.Function("fee", ("arg",), 1, body, shared=True)
        use = ir.Method("trade", body=[self.cap, self.call, ir.Node("return", args=("cap", "value"))])
        program = ir.Program("Fees", self.fields, functions={"fee": fee}, methods=[use])
        return forward.plan(program, places or self.places, ["fee"])

    def test_cold_read_after_check(self):
        plans = self.plans([self.guard, self.rate, self.result])
        self.assertEqual(plans["fee"].body, [self.rate, self.result])
        body = forward.rewrite([self.call], plans, opt.Names())
        self.assertEqual([n.op for n in body], ["if", "load", "invoke"])
        self.assertEqual(body[0].args, ("amount",))
        self.assertEqual(body[2].args[-1], body[1].out[0])
        self.assertEqual(self.plans([self.rate, self.result], layout.allocate(self.fields.values(), packing=False)), {})

    def test_all_paths(self):
        left = [self.rate, ir.Node("return", args=("rate",))]
        right = [self.cap, ir.Node("return", args=("cap",))]
        def branch(other):
            return [ir.Node("if", args=("arg",), blocks=(left, other))]
        self.assertIn("fee", self.plans(branch(right)))
        self.assertEqual(self.plans(branch([ir.Node("return", args=(0,))])), {})
        self.assertEqual(self.plans([ir.Node("call"), *left]), {})
        typed = ir.Node("if", args=("arg",), blocks=([ir.Node("yield")], [ir.Node("revert", args=(1,))]))
        self.assertEqual(self.plans([typed, *left]), {})
        self.assertEqual(self.plans([ir.Node("tload", ("v",), attrs={"family": "params"}), *left]), {})

    def test_barriers(self):
        # The caller reads the cap, a helper updates the rate, then the caller needs the whole word again.
        write = ir.Node("sstore", args=(4,), attrs=self.rate.attrs)
        for body, count in (([write], 2), ([ir.Node("call")], 2), ([], 1)):
            with self.subTest(body=body):
                f = ir.Function("update", (), 0, [*body, ir.Node("return")], shared=True)
                p = ir.Program("Fees", self.fields, functions={"update": f})
                nodes = [self.cap, ir.Node("invoke", attrs={"function": "update"}), self.rate,
                         ir.Node("return", args=("cap", "rate"))]
                names = opt.Names()
                lowered = opt.lower(opt.inline(p, nodes, names, shared={"update"}), self.places, names)
                actual = opt.optimize(lowered, names)
                self.assertEqual(sum(n.op == "load" for n in actual), count)

    def test_environment_result(self):
        # Only one caller needs the clock after computing the price.
        methods, group = [], []
        for prefix, outputs in (("a", (0, 1)), ("b", (1,))):
            t, value = prefix + "time", prefix + "price"
            body = [ir.Node("timestamp", (t,)), ir.Node("add", (value,), (t, 7)),
                    ir.Node("return", args=(t, value) if prefix == "a" else (value,))]
            m = ir.Method(prefix, returns=("uint256",)*len(outputs), body=body)
            methods.append(m)
            group.append(pieces.Piece((("method", m.signature), ()), 0, 2, (), outputs, (7,)))
        p = ir.Program("Prices", methods=methods)
        pieces.extract(p, group, "price")
        ir.validate(p)
        self.assertEqual(p.functions["price"].results, 1)
        self.assertEqual([n.op for n in opt.clean(methods[0].body)], ["timestamp", "invoke", "return"])
        self.assertEqual([n.op for n in opt.clean(methods[1].body)], ["invoke", "return"])


class Deadlines(unittest.TestCase):
    def fixture(self, body, clock=None):
        field = ir.Family("time", fields=(("time", 256),))
        return ir.Program("Test", families={"time": field}, logical=True, clock=clock,
                          assignments=frozenset({"time"}), methods=[ir.Method("use", body=body+[ir.Node("return")])])

    def test_clock_bound_only_applies_to_timestamps(self):
        for clock, comparisons in [(None, 2), (64, 1), (65, 2)]:
            n = ir.Node
            body = [n("timestamp", ("block",)), n("sstore", args=("block",), attrs=deadlines.at("time")),
                    n("sstore", args=(2**256-1,), attrs=deadlines.at("time"))]
            p = self.fixture(body, clock)
            self.assertEqual(list(deadlines.candidates(p)), [("time", "time")])
            code = deadlines.encode(p, ("time",)).methods[0].body
            self.assertEqual([t.args for t in code if t.op == "lt"],
                             [(v, deadlines.ESCAPE) for v in ("block", 2**256-1)[-comparisons:]])
            self.assertEqual([t.attrs["field"] for t in code if t.op == "sstore"], ["time.low"]*2)
            for attr, value in [("version", 1), ("follows", {"test": "next"})]:
                setattr(p, attr, value)
                self.assertEqual(deadlines.select(p, codegen.Options())[0], ())
                setattr(p, attr, None)
            p.assignments = frozenset()
            self.assertFalse(list(deadlines.candidates(p)))

    def test_cached_load_does_not_cross_effects(self):
        n = ir.Node
        load = lambda v: n("sload", (v,), attrs=deadlines.at("time"))
        branch = n("if", args=("a",), blocks=([n("sstore", args=(1,), attrs=deadlines.at("time")), n("yield")],
                                                [n("yield")]))
        loop = n("loop", attrs={"vars": ()}, blocks=([load("d"), n("break")],))
        p = self.fixture([load("a"), load("b"), branch, load("c"), loop, load("e")])
        code = deadlines.encode(p, ("time",)).methods[0].body
        self.assertEqual([t.out for t in code if t.op == "copy"], [("b",)])
        self.assertEqual([t.out for t in code if t.op == "if" and t.out], [("a",), ("c",), ("e",)])
        self.assertEqual(next(t for t in code if t.op == "loop").blocks[0][0].op, "sload")

    def test_loop_annotation_indices(self):
        loads = [deadlines.at("rate") for _ in range(11)]
        loads[1] = deadlines.at("time")
        n = ir.Node("note", attrs=dict(loads=loads, law="$l1 < $l10 and $l10 <= $l1"))
        result = deadlines.note(n, ("time",))
        it = f"ite($l1 = {deadlines.ESCAPE}, $l11, $l1)"
        self.assertEqual(result.attrs["law"], f"{it} < $l10 and $l10 <= {it}")
        self.assertEqual(result.attrs["loads"][1], deadlines.at("time.low"))
        self.assertEqual(result.attrs["loads"][11], deadlines.at("time.spill"))
        self.assertEqual(loads[1], deadlines.at("time"))


class PackedWrites(unittest.TestCase):
    places = {"book": layout.Place("book", "direct", 0, ("uint8",),
                                   (layout.Field("x", 0, 0, 128), layout.Field("y", 0, 128, 128)))}

    def update(self, key, field, amount):
        old, new = f"old{amount}", f"new{amount}"
        at = {"family": "book", "field": field}
        return [ir.Node("sload", (old,), (key,), at), ir.Node("add", (new,), (old, amount)),
                ir.Node("sstore", (), (key, new), at)]

    def test_inline_estimate(self):
        book = ir.Family("book", ("uint8",), (("x", 128), ("y", 128)), words=(("x", "y"),))
        look = pieces.Look(False, {"book": book})
        pair = [self.update("i", "x", 1)[-1], self.update("i", "y", 2)[-1]]
        together = look.gas(look.stores(pair), {})
        apart = sum(look.gas(look.stores([n]), {}) for n in pair)
        self.assertLess(together, apart)

    def test_intervening_field_read(self):
        first = self.update("i", "x", 1)[-1]
        last = self.update("i", "y", 2)[-1]
        for field, writes in (("x", 2), ("y", 1)):
            load = ir.Node("sload", ("v",), ("j",), {"family": "book", "field": field})
            code = opt.gather([first, load, last], self.places)
            self.assertEqual(sum(n.op == "sstore" for n in code), writes)
            self.assertEqual(code[0].op, "sstore" if field == "x" else "sload")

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

    def test_zero_check_keeps_definedness_of_uint_operand(self):
        for op, args in (("not", ("b",)), ("sub", (42, "b")),
                         ("div", (42, "b")), ("mod", (42, "b"))):
            with self.subTest(op=op):
                m = self.move()
                guard = [ir.Node(op, ("room",), args),
                         ir.Node("lt", ("short",), ("room", "amount")),
                         ir.Node("if", args=("short",), blocks=([ir.Node("revert")], [ir.Node("yield")])),
                         ir.Node("yield")]
                m.body.insert(2, ir.Node("if", args=("a",), blocks=(guard, [ir.Node("yield")])))
                self.assertIs(identity(m), m)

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
