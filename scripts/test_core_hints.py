#!/usr/bin/env python3
"""Hints that cannot be used end in a rejection that names them, not in a crash or an endless run.

A wrong hint never makes a wrong package pass, because the theorem is about the bytes. This test is
about the answer that a user gets. The engine has to be compiled before (see scripts/core.py)."""
import copy
import json
import pathlib
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import core
from backend.core import codegen, hints, stock

SOURCE = core.ROOT / "tests/core/Powers.hence"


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
  state paid, other, part0, part1, part2, part3, part4, part5, part6, part7: uint256
  external pay(debt: UInt, worth: UInt, price: UInt, interest: UInt, most: UInt) {
    require price > 0
    let payment = min ? { 10000 * debt * 10^18 <= 6000 * worth * price + 3700 * payment * 10^18 }
    require payment <= part0 + part1 + part2 + part3 + part4 + part5 + part6 + part7
    let served = max ? { served * price <= payment * interest }
    require served <= most
    if interest > most { other = served }
    if 10000 * debt * 10^18 <= 6000 * worth * price { paid = payment }
    return (payment, served, part0, part1, part2, part3, part4, part5, part6, part7)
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
        hints = json.loads(json.dumps(compiled(core.ROOT / "tests/core/small/LateRoot.hence").hints))
        shared, owner = {f["name"] for f in hints["functions"]}, {c["id"]: c["method"] for c in hints["cuts"]}
        loops = [(owner[x["cut"]] in shared, x) for x in hints["loops"] if "constraint" in x]
        self.assertEqual({inside for inside, _ in loops}, {True, False})
        for inside, loop in loops:
            sizes = [c for k in ("below", "above") for c in loop["constraint"][k] if isinstance(c, list)
                     if any(e[0] == "<" and e[1] == c for e in loop.get("invariant", []))]
            self.assertEqual(bool(sizes), inside, loop)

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
        """The compiler copies the balance before the payment and its test into both arms. The statement of the join has
        to say both, or nothing is known about the balance after it. What one arm alone has tested stays a condition."""
        def law(path):
            return [e for c in json.loads(json.dumps(compiled(path).hints))["cuts"] if c["kind"] == "join" for e in c["law"]]
        enter = core.ROOT / "tests/core/small/Enter.hence"
        values = [e[2] for e in law(enter) if e[0] == "=" and isinstance(e[1], str)]
        self.assertEqual(len(values), 1)
        self.assertIn(["not", ["=", values[0], 0]], law(enter))
        choice = "if reserve > 5 then paid * reserve / eth else paid * reserve / limit"
        text, old = enter.read_text(), "min ? { tokens * eth >= paid * reserve }"
        self.assertEqual(text.count(old), 1)
        with tempfile.TemporaryDirectory() as folder:
            apart = pathlib.Path(folder, "Enter.hence")
            apart.write_text(text.replace(old, choice))
            said = law(apart)
        self.assertTrue(said)
        self.assertFalse([e for e in said if e[0] == "not"])

    def test_a_join_names_a_condition_that_lives_in_memory(self):
        """Each arm knows the condition of its branch, and the checker writes its value then. So the join has to name this
        word, also if the stack was too short and the code keeps it in memory. Else the arms differ where they meet."""
        real, seen = hints.decided, []

        def decided(g, terms, branch, between):
            out = real(g, terms, branch, between)
            if (condition := g.blocks[branch].term[1]) in g.spilled:
                seen.append(condition in out)
            return out
        with tempfile.TemporaryDirectory() as folder, patch.object(hints, "decided", decided):
            path = pathlib.Path(folder, "Sold.hence")
            path.write_text(SOLD)
            compiled(path)
        self.assertTrue(seen, "no branch of this source tests a word in memory any more")
        self.assertTrue(all(seen))


if __name__ == "__main__":
    unittest.main()
