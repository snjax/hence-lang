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

import core
from backend.core import codegen, stock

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

    def test_a_solver_states_the_sizes_of_the_words_that_it_gets(self):
        """A shared solver knows nothing about its arguments but what its invariant says. The size of a coefficient that
        the code computes from other numbers follows from theirs, so the loops of Exchange that get products say nothing."""
        def words(e):
            return e[0] in ("stack", "memory") or e[0] == "+" and words(e[1]) and e[2][0] == "*" and e[2][2] == 1 << 256
        found = set()
        for loop in json.loads(json.dumps(compiled(core.ROOT / "examples/core/Exchange.hence").hints))["loops"]:
            for c in sum(loop.get("constraint", {}).values(), []):
                if isinstance(c, list):
                    limited = any(e[0] == "<" and e[1] == c for e in loop.get("invariant", []))
                    self.assertEqual(limited, words(c), c)
                    found.add(limited)
        self.assertEqual(found, {True, False})

    def test_a_child_with_a_loop_is_data(self):
        """Read as code, the bytes of the exchange inside of its factory look like a loop."""
        folder = core.ROOT / "examples/core/uniswap"
        child = compiled(folder / "Exchange.hence")
        maker = compiled(folder / "Factory.hence", {"Exchange": child})
        self.assertIn(child.creation, maker.runtime)
        self.assertIsNone(core.endless(maker))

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


if __name__ == "__main__":
    unittest.main()
