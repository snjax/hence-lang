#!/usr/bin/env python3
"""Hints that cannot be used end in a rejection that names them, not in a crash or an endless run.

A wrong hint never makes a wrong package pass, because the theorem is about the bytes. This test is
about the answer that a user gets. The engine has to be compiled before (see scripts/core.py)."""
import copy
import json
import pathlib
import signal
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import core
from backend.core import cfg, codegen, hints, stock

SOURCE = core.ROOT / "tests/core/Powers.hence"
EXCHANGE = core.ROOT / "examples/core/uniswap/Exchange.hence"


def compiled(path, library=None):
    return codegen.compile(stock.lower(json.loads(core.specification(path)))[0], codegen.Options(packing=False), library=library or {})


def heads(hints):
    return [c for c in hints["cuts"] if c["kind"] == "loop"]


DAMAGE = {
    "the cut of a loop is gone": lambda h: h.update(cuts=[]),
    "no loops": lambda h: h.update(loops=[]),
    "loops are a number": lambda h: h.update(loops=7),
    "a head behind the code": lambda h: [c.update(pc=10**6) for c in heads(h)],
    "a head that is no number": lambda h: [c.update(pc="x") for c in heads(h)],
    "a value without a place": lambda h: [v.update(at=["nowhere", 3]) for c in heads(h) for v in c["vars"]],
    "a gas bound that is a text": lambda h: h["methods"][0]["gas"].update(max="much"),
    "a layout without entries": lambda h: h["layout"].pop("entries"),
}

# The first condition is needed again at the end, behind a long division and eight stored numbers.
SOLD = """contract Sold {
  state settled, other, part0, part1, part2, part3, part4, part5, part6, part7: uint256
  external pay(debt: UInt, worth: UInt, price: UInt, interest: UInt, most: UInt) {
    require price > 0
    let payment = min ? { 10000 * debt * 10^18 <= 6000 * worth * price + 3700 * payment * 10^18 }
    require payment <= part0 + part1 + part2 + part3 + part4 + part5 + part6 + part7
    let served = max ? { served * price <= payment * interest }
    require served <= most
    if interest > most { other = served }
    if 10000 * debt * 10^18 <= 6000 * worth * price { settled = payment }
    return (payment, served, part0, part1, part2, part3, part4, part5, part6, part7)
  }
}
"""


# The way that stores three numbers is dearer than the one that asks the token.
ASKED = """contract Asked {
  interface ERC20 { view balanceOf(owner: address): UInt }
  endpoint Token using ERC20
  state token: Token
  state seen, a, b, c: uint256
  constructor(t: Token) { token = t }
  external apart(n: uint256) {
    if n < 7 { return call token.balanceOf(caller) } else {
      a = n
      b = n
      c = n
    }
    return n
  }
  external meet(n: uint256) {
    if n < 7 { seen = call token.balanceOf(caller) } else {
      a = n
      b = n
      c = n
    }
    return call token.balanceOf(self)
  }
  external plain(n: uint256) { a = n }
}
"""


SIDES = """contract Sides {
  state first, second: UInt
  transition side(a: UInt, b: UInt, c: UInt) {
    %s
    return s
  }
  external keep(a: UInt, b: UInt, c: UInt) {
    require a <= 10^9 && b <= 10^9 && c <= 7
    let one = side(a, b, c)
    let two = side(b, a + b, c)
    first = one
    second = two
  }
}
"""


class Hints(unittest.TestCase):
    def test_damaged_hints(self):
        out = compiled(SOURCE)
        text = core.joined(SOURCE)
        for name, damage in DAMAGE.items():
            with self.subTest(name):
                hints = copy.deepcopy(out.hints)
                damage(hints)
                with self.assertRaises(core.Rejected) as found:
                    core.check(core.Part("Powers", text, out.creation, out.runtime, hints), [], core.BLOCK, True)
                self.assertEqual(found.exception.reason, "hints", found.exception.open)

    def test_every_loop_of_the_compiler_has_a_head(self):
        for path in SOURCE, core.ROOT / "examples/core/ThreePool.hence", core.ROOT / "examples/fixed/Token.hence":
            with self.subTest(path.stem):
                out = compiled(path)
                self.assertIsNone(core.endless(out))
                bare = core.endless(SimpleNamespace(runtime=out.runtime, hints={}))
                self.assertEqual(bare is None, not out.hints.get("loops"))

    def test_a_shared_solver_states_the_sizes_of_what_it_gets(self):
        """A shared solver knows nothing about its arguments but what its invariant says. A loop in the method itself
        still knows the way to it, and repeated facts only delay its proof."""
        with tempfile.TemporaryDirectory() as folder:
            path = pathlib.Path(folder, "LateRoot.hence")      # a square root has no loop
            path.write_text((core.ROOT / "tests/core/small/LateRoot.hence").read_text().replace("^2 <=", "^3 <=").replace("^2 >=", "^3 >="))
            hints = json.loads(json.dumps(compiled(path).hints))
        shared, owner = {f["name"] for f in hints["functions"]}, {c["id"]: c["method"] for c in hints["cuts"]}
        loops = [(owner[x["cut"]] in shared, x) for x in hints["loops"] if "constraint" in x]
        self.assertEqual({inside for inside, _ in loops}, {True, False})
        for inside, loop in loops:
            sizes = [c for k in ("below", "above") for c in loop["constraint"][k] if isinstance(c, list)
                     if any(e[0] == "<" and e[1] == c for e in loop.get("invariant", []))]
            self.assertEqual(bool(sizes), inside, loop)

    def test_a_shared_transition_says_what_it_takes_for_granted(self):
        """The conditions of a search in it are proved once, and for that the bounds of the arguments have to be known. A
        transition without a search owes nothing on the way, so its callers have nothing to prove."""
        def granted(result):
            with tempfile.TemporaryDirectory() as folder:
                path = pathlib.Path(folder, "Sides.hence")
                path.write_text(SIDES % result)
                hints = json.loads(json.dumps(compiled(path).hints))
            return next(f for f in hints["functions"] if f["name"].startswith("side"))["granted"]
        # long enough to be a function of its own
        plain = " + ".join(f"(if a < b + {i} then (a * b + c) / (b + {i}) else (a + {i}) * (b + c) / (a + {i+7}))" for i in range(1, 6))
        self.assertEqual(granted(f"let s = {plain}"), [])
        found = granted("let r = max ? { r^3 <= a * b + c }\n    let s = r + (%s)" % plain)
        self.assertEqual(found, [["<=", ["stack", 1], 10**9], ["<=", ["stack", 2], 2 * 10**9], ["<", ["stack", 3], 8]])

    def test_a_child_with_a_loop_is_data(self):
        """Read as code, the bytes of the exchange inside of its factory look like a loop."""
        folder = core.ROOT / "examples/core/uniswap"
        child = compiled(folder / "Exchange.hence")
        maker = compiled(folder / "Factory.hence", {"Exchange": child})
        self.assertIn(child.creation, maker.runtime)
        self.assertIsNone(core.endless(maker))

    def test_a_number_that_is_a_place_in_a_child_is_no_return_address(self):
        """The code pushes 4 and stops. A loop begins at 4. Only what the hints call a child is data, and only
        as long as no jump goes there."""
        loop, child = bytes.fromhex("5b600456"), {"library": {"Child": {"offset": 4, "size": 4}}}
        for code, hints, found in (("60045000", child, None), ("60045000", {}, 4), ("60045600", child, 4), ("60045600", {}, 4)):
            with self.subTest(code=code, hints=hints):
                self.assertEqual(core.endless(SimpleNamespace(runtime=bytes.fromhex(code) + loop, hints=hints)), found)

    def test_what_every_way_has_checked_holds_where_they_meet(self):
        """Two arms compute the balance before the payment, each under its own name. The statement of the join has to say that
        value, and that it is not zero if both have tested it. What one arm alone has tested holds under its condition."""
        def law(*checks, other="paid"):
            blocks = {"entry": cfg.Block("entry", insts=[cfg.Inst("lt", "less", ("a", "b"))], term=("branch", "less", "left", "right")),
                      "meet": cfg.Block("meet", params=("rest",), term=("exit",))}
            for arm, taken in ("left", "paid"), ("right", other):
                insts = [cfg.Inst("sub", f"rest in {arm}", ("total", taken)), cfg.Inst("iszero", f"none in {arm}", (f"rest in {arm}",))]
                if arm in checks:
                    insts.append(cfg.Inst("guard", None, (f"none in {arm}",), attrs={"to": cfg.FAIL}))
                blocks[arm] = cfg.Block(arm, insts=insts, term=("jump", "meet", (f"rest in {arm}",)))
            graph = object.__new__(cfg.Graph)
            graph.blocks, graph.entry = blocks, "entry"
            graph.leaves = {"a": ("arg", 0), "b": ("arg", 1), "total": ("arg", 2), "paid": ("callvalue",)}
            routine = SimpleNamespace(g=graph, source=graph, spilled={}, layouts={("end", "entry"): ()})
            return hints.statement(routine, "meet", "entry", hints.Terms(routine, 0), {"rest"}, set(), None)
        value = ["%", ["-", ["+", ["arg", 2], 1 << 256], ["callvalue"]], 1 << 256]
        self.assertEqual(law("left", "right"), [["=", "rest", value], ["not", ["=", value, 0]]])
        some = ["not", ["=", "rest", 0]]
        less, more = ["<", ["arg", 0], ["arg", 1]], ["<=", ["arg", 1], ["arg", 0]]
        self.assertEqual(law(), [["=", "rest", value]])
        # the left arm is taken if a < b, so its test is stated for the paths that did not come through the other one
        self.assertEqual(law("left"), [["=", "rest", value], ["or", more, some]])
        self.assertEqual(law("right"), [["=", "rest", value], ["or", less, some]])
        self.assertCountEqual(law("left", "right", other="a"), [["or", more, some], ["or", less, some]])

    def test_a_check_in_both_arms_of_an_inner_choice_holds(self):
        """A shared function tests a word of its caller only inside the two arms of an inner choice, each time under another
        name, and in the other arm of the outer choice. So every way has tested it. The pool lost the moment at which its
        amplification begins to move without this. The same if one way goes round a loop in between."""
        def law(checks, loop=False):
            def arm(name, term):
                insts = [cfg.Inst("iszero", f"none in {name}", ("c",)), cfg.Inst("guard", None, (f"none in {name}",), attrs={"to": cfg.FAIL})]
                return cfg.Block(name, insts=insts if name in checks else [], term=term)
            blocks = {"entry": cfg.Block("entry", insts=[cfg.Inst("lt", "less", ("a", "b"))], term=("branch", "less", "left", "choice")),
                      "left": arm("left", ("jump", "meet", ())),
                      "choice": cfg.Block("choice", insts=[cfg.Inst("lt", "small", ("b", 7))], term=("branch", "small", "one", "two")),
                      "one": arm("one", ("jump", "inner", ())), "two": arm("two", ("jump", "inner", ())),
                      "inner": cfg.Block("inner", term=("branch", "small", "again", "meet") if loop else ("jump", "meet", ())),
                      "meet": cfg.Block("meet", params=("rest",), term=("exit",))}
            if loop:
                blocks["again"] = cfg.Block("again", term=("jump", "inner", ()))
            graph = object.__new__(cfg.Graph)
            graph.blocks, graph.entry = blocks, "entry"
            graph.leaves = {"a": ("arg", 0), "b": ("arg", 1), "c": ("arg", 2)}
            routine = SimpleNamespace(g=graph, source=graph, spilled={}, layouts={("end", "entry"): ()})
            return hints.statement(routine, "meet", "entry", hints.Terms(routine, 0), set(), set(), None)
        some = ["not", ["=", ["arg", 2], 0]]
        for loop in False, True:
            with self.subTest(loop=loop):
                self.assertIn(some, law({"left", "one", "two"}, loop))
                self.assertNotIn(some, law({"left", "one"}, loop))
                self.assertNotIn(some, law({"one", "two"}, loop))

    def test_a_check_of_every_arm_does_not_hide_which_word_one_arm_hands_over(self):
        """Both arms load slot 3 and test it. Only the left one hands that word over, the right one an argument. That the slot is
        not zero says nothing about `rest` then, so the statement has to say it for the left arm."""
        blocks = {"entry": cfg.Block("entry", insts=[cfg.Inst("lt", "less", ("a", "b"))], term=("branch", "less", "left", "right")),
                  "meet": cfg.Block("meet", params=("rest",), term=("exit",))}
        for arm in "left", "right":
            word = f"word in {arm}"
            insts = [cfg.Inst("load", word, (3,), attrs={"transient": False}), cfg.Inst("iszero", f"none in {arm}", (word,)),
                     cfg.Inst("guard", None, (f"none in {arm}",), attrs={"to": cfg.FAIL})]
            blocks[arm] = cfg.Block(arm, insts=insts, term=("jump", "meet", (word if arm == "left" else "a",)))
        graph = object.__new__(cfg.Graph)
        graph.blocks, graph.entry = blocks, "entry"
        graph.leaves = {"a": ("arg", 0), "b": ("arg", 1)}
        routine = SimpleNamespace(g=graph, source=graph, spilled={}, layouts={("end", "entry"): ()})
        law = hints.statement(routine, "meet", "entry", hints.Terms(routine, 0), {"rest"}, set(), None)
        self.assertEqual(law, [["not", ["=", ["split", ["store", 3]], 0]],
                               ["or", ["<=", ["arg", 1], ["arg", 0]], ["not", ["=", "rest", 0]]]])

    def test_a_check_under_a_nested_condition_is_not_stated(self):
        """What one arm has checked is worth a statement if a plain comparison leads to that arm. The words of a long division
        are tested under conditions with several levels. With two of those the kernel could not check the proofs of a vault."""
        def law(cond, *insts):
            blocks = {"entry": cfg.Block("entry", insts=[*insts], term=("branch", cond, "left", "right")),
                      "left": cfg.Block("left", insts=[cfg.Inst("iszero", "none", ("total",)),
                                                       cfg.Inst("guard", None, ("none",), attrs={"to": cfg.FAIL})], term=("jump", "meet", ("total",))),
                      "right": cfg.Block("right", term=("jump", "meet", ("a",))), "meet": cfg.Block("meet", params=("rest",), term=("exit",))}
            graph = object.__new__(cfg.Graph)
            graph.blocks, graph.entry = blocks, "entry"
            graph.leaves = {"a": ("arg", 0), "b": ("arg", 1), "total": ("arg", 2)}
            routine = SimpleNamespace(g=graph, source=graph, spilled={}, layouts={("end", "entry"): ()})
            return hints.statement(routine, "meet", "entry", hints.Terms(routine, 0), {"rest"}, set(), None)
        less, more = cfg.Inst("lt", "less", ("a", "b")), cfg.Inst("lt", "more", ("b", "total"))
        self.assertEqual(law("less", less), [["or", ["<=", ["arg", 1], ["arg", 0]], ["not", ["=", "rest", 0]]]])
        self.assertEqual(law("both", less, more, cfg.Inst("and", "both", ("less", "more"))), [])
        self.assertEqual(law("any", less, more, cfg.Inst("or", "any", ("less", "more"))), [])

    def test_a_check_with_a_sum_of_two_numbers_is_not_stated(self):
        """`1000 - fee` is `1000 + 2^256 - fee` in a statement. While the kernel unfolds that, it adds the two numbers by counting
        and gives up. It could not check nine paths of a pool with a fee. A difference between two words has no such sum."""
        def law(top):
            blocks = {"entry": cfg.Block("entry", insts=[cfg.Inst("lt", "less", ("a", "b"))], term=("branch", "less", "left", "right")),
                      "left": cfg.Block("left", insts=[cfg.Inst("sub", "rest", (top, "fee")), cfg.Inst("iszero", "none", ("rest",)),
                                                       cfg.Inst("guard", None, ("none",), attrs={"to": cfg.FAIL})], term=("jump", "meet", ())),
                      "right": cfg.Block("right", term=("jump", "meet", ())), "meet": cfg.Block("meet", term=("exit",))}
            graph = object.__new__(cfg.Graph)
            graph.blocks, graph.entry = blocks, "entry"
            graph.leaves = {"a": ("arg", 0), "b": ("arg", 1), "fee": ("arg", 2), "total": ("arg", 3)}
            routine = SimpleNamespace(g=graph, source=graph, spilled={}, layouts={("end", "entry"): ()})
            return hints.statement(routine, "meet", "entry", hints.Terms(routine, 0), set(), set(), None)
        rest = ["%", ["-", ["+", ["arg", 3], 1 << 256], ["arg", 2]], 1 << 256]
        self.assertEqual(law("total"), [["or", ["<=", ["arg", 1], ["arg", 0]], ["not", ["=", rest, 0]]]])
        self.assertEqual(law(1000), [])

    def test_a_check_with_a_nested_sum_of_numbers_is_not_stated(self):
        def law(*insts):
            blocks = {"entry": cfg.Block("entry", insts=[cfg.Inst("lt", "less", ("a", "b"))], term=("branch", "less", "left", "right")),
                      "left": cfg.Block("left", insts=[*insts, cfg.Inst("iszero", "none", ("rest",)),
                                                       cfg.Inst("guard", None, ("none",), attrs={"to": cfg.FAIL})], term=("jump", "meet", ())),
                      "right": cfg.Block("right", term=("jump", "meet", ())), "meet": cfg.Block("meet", term=("exit",))}
            graph = object.__new__(cfg.Graph)
            graph.blocks, graph.entry = blocks, "entry"
            graph.leaves = {"a": ("arg", 0), "b": ("arg", 1), "fee": ("arg", 2), "total": ("arg", 3)}
            routine = SimpleNamespace(g=graph, source=graph, spilled={}, layouts={("end", "entry"): ()})
            return hints.statement(routine, "meet", "entry", hints.Terms(routine, 0), set(), set(), None)
        self.assertEqual(len(law(cfg.Inst("mul", "rest", ("fee", "total")))), 1)
        self.assertEqual(law(cfg.Inst("sub", "more", (1000, "fee")), cfg.Inst("mul", "rest", ("more", "total"))), [])
        self.assertEqual(law(cfg.Inst("sub", "rest", ("total", 1000))), [])     # total + 2^256 - 1000

    def test_a_check_that_a_note_covers_is_not_stated_again(self):
        """ThreePool says at a join `supply != 0 => 0 < invariant`, and the arm with a supply has tested the invariant for
        zero. Said twice, one path of add_liquidity needed nearly twice the work."""
        some = lambda x: ["split", ["stack", x]]
        note = ["=>", ["not", ["=", some(13), 0]], ["<", 0, some(5)]]
        check = ["or", ["=", some(13), 0], ["not", ["=", some(5), 0]]]
        self.assertEqual(hints.clause(note), hints.clause(check))
        self.assertLess(hints.clause(["not", ["=", 0, some(5)]]), hints.clause(check))
        for other in (["or", ["not", ["=", some(13), 0]], ["not", ["=", some(5), 0]]], ["or", ["=", some(13), 0], ["=", some(5), 0]],
                      ["or", ["=", some(13), 0], ["<", 1, some(5)]], ["not", ["and", ["=", some(13), 0], ["=", some(5), 0]]]):
            self.assertFalse(hints.clause(other) <= hints.clause(check), other)

    def test_a_contract_relies_on_what_one_arm_has_checked(self):
        """The case that the rule was made for: with a supply the code divides by the assets and tests them for zero, without
        one it divides by one."""
        cuts = json.loads(json.dumps(compiled(core.ROOT / "tests/core/small/FirstBehindFee.hence").hints))["cuts"]
        said = [e for c in cuts if c["kind"] == "join" for e in c.get("law", [])]
        one = [e for e in said if e[0] == "or"]
        self.assertEqual(len(one), 1)
        _, empty, some = one[0]
        self.assertEqual((empty[0], empty[1][0], empty[2]), ("=", "split", 0))
        self.assertEqual((some[0], some[1][0], some[1][2]), ("not", "=", 0))
        self.assertTrue(any(e[:2] == ["=", some[1][1]] and e[2][:2] == ["ite", empty] for e in said))

    def test_calls_of_a_way_that_is_not_the_dearest_count(self):
        """The claim of a method without calls is all the gas that it needs. So it may say that there is none only if no way has
        one, and else it says the most of any way, also where two ways go on as one."""
        with tempfile.TemporaryDirectory() as folder:
            path = pathlib.Path(folder, "Asked.hence")
            path.write_text(ASKED)
            found = {m["signature"].split("(")[0]: m["gas"] for m in compiled(path).hints["methods"]}
        self.assertEqual({name: gas["calls"] for name, gas in found.items()}, {"apart": 1, "meet": 2, "plain": 0})
        self.assertGreater(found["apart"]["max"], 3 * 22100)     # the way that stores and calls nobody

    def test_a_contract_relies_on_what_every_way_has_checked(self):
        """The case that the rule was made for: both ways to the amount of tokens divide by the ether before the payment."""
        joins = [c for c in json.loads(json.dumps(compiled(EXCHANGE).hints))["cuts"] if c["kind"] == "join" and "addLiquidity" in c["method"]]
        laws = [c.get("law", []) for c in joins]
        self.assertTrue([e for law in laws for e in law if e[0] == "=" and isinstance(e[1], str) and ["not", ["=", e[2], 0]] in law],
                        f"no join of addLiquidity says that a value which both ways compute is not zero. The joins say {laws}")

    def test_paths_that_have_checked_something_stay_apart_at_a_loop(self):
        """Behind the head of a loop only its invariant is known. It does not say what one branch of an `if` has tested, and
        without that the specification seems to reject what the code accepts."""
        def joined(body):
            with tempfile.TemporaryDirectory() as folder:
                path = pathlib.Path(folder, "Limit.hence")
                path.write_text("contract Limit { external view f(a: UInt, b: UInt, c: UInt, k: UInt) { %s "
                                "let s = max ? { s * s * s <= a } return s } }" % body)
                return ["split" in c for c in heads(compiled(path).hints)]
        for body in ("if k == 1 { require a <= b } else { require a <= c }", "if k == 1 { require a <= b }"):
            with self.subTest(body=body):
                found = joined(body)
                self.assertTrue(found, "the root has no loop any more")
                self.assertFalse(any(found))

    def test_a_join_names_a_condition_that_lives_in_memory(self):
        """Each arm knows the condition of its branch, and the checker writes its value then. So the join has to name this
        word, also if the stack was too short and the code keeps it in memory. Else the arms differ where they meet."""
        real, seen = hints.decided, []

        def decided(g, terms, branch, between, held=()):
            out = real(g, terms, branch, between, held)
            # a graph without words in memory does not say so
            if (condition := g.blocks[branch].term[1]) in getattr(g, "spilled", {}):
                seen.append(condition in out)
            return out
        with tempfile.TemporaryDirectory() as folder, patch.object(hints, "decided", decided):
            path = pathlib.Path(folder, "Sold.hence")
            path.write_text(SOLD)
            # No method writes the parts, so they would stand in the code and leave enough room on the stack.
            codegen.compile(stock.lower(json.loads(core.specification(path)))[0],
                            codegen.Options(packing=False, fixed=False), library={})
        self.assertTrue(seen, "no branch of this source tests a word in memory any more")
        self.assertTrue(all(seen))

    def test_a_word_that_differs_where_paths_meet_is_named(self):
        """A chain of caps before a root. The last cap was chosen on the way to the loop and is needed in each round, so the
        head of the loop cannot stand for both ways. Any other word on the stack has to be older than the branch."""
        real, wrong, seen = hints.cut, [], []

        def cut(routine, b, marks, selector, split=None, found=None, branch=None):
            d, loop = real(routine, b, marks, selector, split, found, branch)
            if split and found is None:
                blocks = [routine.source.blocks[x] for x in split[1]]
                new = {p for x in blocks for p in x.params} | {i.out for x in blocks for i in x.insts if i.out}
                seen.append(d["id"])
                wrong.extend((d["id"], x) for x in routine.layouts[b] if x in new and x not in {v["name"] for v in d["vars"]})
            return d, loop
        with tempfile.TemporaryDirectory() as folder, patch.object(hints, "cut", cut):
            for steps in range(4, 11):
                caps = "".join(f"let v{i+1} = if v{i} > {5000-i} then {5000-i} else v{i} " if i % 2 == 0 else
                               f"let v{i+1} = if v{i} < b then v{i} else b " for i in range(steps))
                path = pathlib.Path(folder, f"Caps{steps}.hence")
                path.write_text("contract Caps%d { external view root(a: UInt, b: UInt) { require a <= 2^60 && b <= 2^60 "
                                "let v0 = a %slet s = max ? { s * s <= v%d } return s } }" % (steps, caps, steps))
                compiled(path)
        self.assertTrue(seen, "no paths meet in these sources any more")
        self.assertEqual(wrong, [])

    def test_a_long_product_compiles_at_once(self):
        """It uses each of its words several times, so to follow every use would double the work with each step."""
        def late(*_):
            raise TimeoutError("the compiler was not done after a minute")
        with tempfile.TemporaryDirectory() as folder:
            path = pathlib.Path(folder, "Power.hence")
            path.write_text("contract Power { external view f(a: UInt, b: UInt) { let x = a * b return x * x * x / 10^18 } }")
            before = signal.signal(signal.SIGALRM, late)
            signal.alarm(60)
            try:
                compiled(path)
            finally:
                signal.alarm(0)
                signal.signal(signal.SIGALRM, before)


if __name__ == "__main__":
    unittest.main()
