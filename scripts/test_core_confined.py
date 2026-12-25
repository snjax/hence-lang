#!/usr/bin/env python3
"""A compiler that hides something. The code does what the source says and also writes a word that no field of the source
owns. The theorem says that nothing else changes, so no such package may pass.

Here the hints know the hidden word too, it is written during the creation, or it is transient. In
`test_core_hidden.py` the bytes of a method are changed and the hints say nothing about it.

    python3 -B scripts/test_core_confined.py
"""
from copy import deepcopy
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "scripts"), str(ROOT)]
import core
from backend.core import codegen
from backend.core.ir import Family, Node

SOURCE = """contract Bell {
  interface Hook { poke() }
  endpoint Friend using Hook
  state rung: uint256
  external ring(friend: Friend) {
    rung = now
    call friend.poke()
  }
  external view last(): uint256 = rung
}
"""
HIDDEN = "hidden"


def ghost(hints):
    """A slot for a table that the source does not have. Nothing in the code uses it."""
    hints["places"]["ghost"] = dict(entry=len(hints["layout"]["entries"]), field=0, shift=0, bits=256)
    hints["layout"]["entries"].append({"scalar": [2**160 + 77]})


def strange(name):
    return None, "layout", f"the storage has a place for {name}, and the source has no field like this"


def write(transient):
    return Node("tstore" if transient else "sstore", (), ("caller'",), dict(family=HIDDEN, field=HIDDEN))


def altered(body, transient, op):
    """The hidden write directly before the first instruction OP of a method."""
    place = next(i for i, n in enumerate(body) if n.op == op)
    return [*body[:place], Node("caller", ("caller'",)), write(transient), *body[place:]]


class Hidden(unittest.TestCase):
    def build(self, transient=None, op=None, method="ring", hints=None):
        lower, compiled = core.upgrade.lower, codegen.compile

        def altered_hints(*args, **more):
            out = compiled(*args, **more)
            if hints:
                hints(out.hints)
            return out

        def lowered(*args):
            program, places = lower(*args)
            if transient is not None:
                program = deepcopy(program)
                program.families[HIDDEN] = Family(HIDDEN, fields=((HIDDEN, 256),), transient=transient)
                part = next(m for m in [program.constructor, *program.methods] if m.name == method)
                part.body = altered(part.body, transient, op)
            return program, places

        with TemporaryDirectory(prefix="hence-hidden-") as folder:
            source = Path(folder) / "Bell.hence"
            source.write_text(SOURCE)
            with patch.object(core.upgrade, "lower", lowered), patch.object(codegen, "compile", altered_hints):
                return core.build(source, Path(folder) / "package", 1 << 24)

    def refused(self, *args, **more):
        with self.assertRaises(core.Rejected) as caught:
            self.build(*args, **more)
        return {(row["method"], row["reason"], row["goal"]) for row in caught.exception.open}

    def test_nothing_hidden(self):
        self.assertEqual(self.build()["status"], "verified")

    def test_a_place_for_no_field(self):
        self.assertEqual(self.refused(hints=ghost), {strange("ghost")})

    def test_a_field_that_only_the_hints_know(self):
        self.assertEqual(self.refused(False, "return"), {strange(HIDDEN)})

    def test_the_constructor(self):
        def silent(hints):
            hints["layout"]["entries"].pop(hints["places"].pop(HIDDEN)["entry"])
            for place in hints["places"].values():
                place["entry"] = 0

        (method, reason, goal), = self.refused(False, "return", method="constructor", hints=silent)
        self.assertEqual((method, reason), ("constructor", "layout"))
        self.assertRegex(goal, "^pc [0-9]+: write outside the layout$")

    def test_transient_storage(self):
        # The callee could come back and find the word.
        (method, reason, goal), = self.refused(True, "invoke")
        self.assertEqual((method, reason), ("ring(address)", "unsupported"))
        self.assertRegex(goal, "^pc [0-9]+: a call after a write to transient storage [0-9]+ that is not the lock$")
        # It would stay until the end of the transaction.
        self.assertEqual(self.refused(True, "return"), {
            ("ring(address)", "condition", "every path that passes the lock finds it open and leaves it as it was")})


if __name__ == "__main__":
    unittest.main()
