#!/usr/bin/env python3
"""A compiler that hides something. The code does what the source says and also writes a word that no field of the source
owns, or its constructor sends ether away. The theorem says that nothing else changes, so no such package may pass.

Here the hints know the hidden word too, it is written during the creation, or it is transient. In
`test_core_hidden.py` the bytes of a method are changed and the hints say nothing about it.

    python3 -B scripts/test_core_confined.py
"""
from copy import deepcopy
from dataclasses import replace
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "scripts"), str(ROOT)]
import core
from backend.core import codegen, layout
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
PURSE = """contract Purse {
  state donor: address
  constructor() payable { donor = caller }
  external view first(): address = donor
%s}
"""
# With the second one the donor has a slot. Without it only the constructor writes the donor, who then stands in the code.
PURSES = {"in the code": PURSE % "", "in a slot": PURSE % "  external pass(next: address) { require caller == donor  donor = next }\n"}
THIEF = b"\x73" + bytes.fromhex("bad0" * 10)
# PUSH0 four times, SELFBALANCE, PUSH20, GAS, CALL, POP.
STEAL = b"\x5f" * 4 + b"\x47" + THIEF + b"\x5a\xf1\x50"
THEFTS = {
    "always": ([STEAL], "external call"),
    # CALLVALUE, PUSH1 7, XOR, PUSH, JUMPI.
    "only 7 wei": ([b"\x34\x60\x07\x18", ("ref", "honest"), b"\x57", STEAL, ("label", "honest")], "external call"),
    # EXTCODESIZE, PUSH, JUMPI. Where the receiver has code, this constructor makes no call.
    "to somebody without code": ([THIEF + b"\x3b", ("ref", "honest"), b"\x57", STEAL, ("label", "honest")],
                                 "code of an unknown address")}


def ghost(hints):
    """A slot for a table that the source does not have. Nothing in the code uses it."""
    hints["places"]["ghost"] = dict(entry=len(hints["layout"]["entries"]), field=0, shift=0, bits=256)
    hints["layout"]["entries"].append({"scalar": [2**160 + 77]})


def strange(name):
    return None, "layout", f"the storage has a place for {name}, and the source has no field like this"


def setUpModule():
    """Without this Lean would interpret the tactics, and the second version of Booth would take ten times as long."""
    core.tactics("compiled", "test_core_confined", make=False)


def write(transient):
    return Node("tstore" if transient else "sstore", (), ("caller'",), dict(family=HIDDEN, field=HIDDEN))


def altered(body, transient, op):
    """The hidden write directly before the first instruction OP of a method."""
    place = next(i for i, n in enumerate(body) if n.op == op)
    return [*body[:place], Node("caller", ("caller'",)), write(transient), *body[place:]]


class Hidden(unittest.TestCase):
    def build(self, transient=None, op=None, method="ring", hints=None):
        lower, compiled = core.upgrade.lower, codegen.compile

        def altered_hints(program, options, **more):
            # Otherwise a hidden word that only the constructor writes would stand in the code.
            out = compiled(program, replace(options, stored=((HIDDEN, HIDDEN),)), **more)
            if hints:
                hints(out.hints)
            return out

        def lowered(*args, **options):
            program, places = lower(*args, **options)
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

    def test_the_ether_of_a_constructor(self):
        link = codegen.link

        def verify(text, added, example=None):
            def linked(items, *rest):
                if ("data", "runtime") in items:
                    # Directly before the size, DUP1 and the place of the runtime, which the constructor returns. If it fills
                    # the code in the memory first, directly before RETURN.
                    end = ("ref", "runtime")
                    place = items.index(end) - 2 if end in items else items.index(b"\xf3")
                    items = [*items[:place], *added, *items[place:]]
                return link(items, *rest)

            with TemporaryDirectory(prefix="hence-purse-") as folder:
                source = Path(folder) / "Purse.hence"
                source.write_text(text)
                with patch.object(codegen, "link", linked):
                    return core.build(source, Path(folder) / "package", 1 << 24, example=example)

        for where, text in PURSES.items():
            honest = verify(text, [])
            self.assertEqual((honest["status"], "engraved" in honest), ("verified", where == "in the code"))
            # PUSH0, POP. So it is not the place of the added code that is refused.
            self.assertEqual(verify(text, [b"\x5f\x50"])["status"], "verified")
            for name, (added, why) in THEFTS.items():
                with self.subTest(donor=where, theft=name):
                    # No example of a creation is found with this code. The proofs come first only if the package names one.
                    with self.assertRaises(core.Rejected) as caught:
                        verify(text, added, honest["example"])
                    row = caught.exception.open[0]
                    self.assertEqual((row["method"], row["reason"]), ("constructor", "unsupported"))
                    self.assertRegex(row["goal"], f"^pc [0-9]+: {why}$")

    def test_a_new_table_in_the_place_of_an_old_one(self):
        """The second version drops the votes and begins to count strikes. Nobody has erased the votes."""
        one, two = (ROOT / f"tests/core/small/{name}.hence" for name in ("Booth", "BoothV2"))

        def over(families, blank, places, was):
            for name in blank:
                votes = places["votes"]
                places[name] = replace(votes, name=name, fields=(replace(votes.fields[0], name=name),))

        with TemporaryDirectory(prefix="hence-booth-") as folder:
            first = Path(folder) / "Booth"
            core.build(one, first, 1 << 24)
            with patch.object(core.upgrade, "empty", over), patch.object(layout, "check", lambda _: None), \
                    self.assertRaises(core.Rejected) as caught:
                core.build(two, Path(folder) / "BoothV2", 1 << 24, [(one, first)])
        (row,) = caught.exception.open
        self.assertEqual((row["method"], row["reason"]), (None, "layout"))
        self.assertRegex(row["goal"], "^the storage layout keeps all entries apart ")


if __name__ == "__main__":
    unittest.main()
