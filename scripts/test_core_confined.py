#!/usr/bin/env python3
"""A compiler that hides something. The code does what the source says and also writes a word that no field of the source
owns, or its constructor sends ether away. The theorem says that nothing else changes, so no such package may pass.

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
PURSE = """contract Purse {
  state donor: address
  constructor() payable { donor = caller }
  external view first(): address = donor
}
"""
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


def write(transient):
    return Node("tstore" if transient else "sstore", (), ("caller'",), dict(family=HIDDEN, field=HIDDEN))


def altered(body, transient, op):
    """The hidden write directly before the first instruction OP of a method."""
    place = next(i for i, n in enumerate(body) if n.op == op)
    return [*body[:place], Node("caller", ("caller'",)), write(transient), *body[place:]]


class Hidden(unittest.TestCase):
    def build(self, transient=None, op=None, method="ring"):
        lower = core.upgrade.lower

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
            with patch.object(core.upgrade, "lower", lowered):
                return core.build(source, Path(folder) / "package", 1 << 24)

    def refused(self, *args, **more):
        with self.assertRaises(core.Rejected) as caught:
            self.build(*args, **more)
        return {(row["method"], row["reason"], row["goal"]) for row in caught.exception.open}

    def test_nothing_hidden(self):
        self.assertEqual(self.build()["status"], "verified")

    def test_a_field_that_only_the_hints_know(self):
        # The specification never changes this field, so the word would have to be the one that was there.
        self.assertEqual(self.refused(False, "return"), {("ring(address)", "condition", f'sender = s "{HIDDEN}" []')})

    def test_the_constructor(self):
        # Before the contract there was nothing, and the specification gives no value to this field.
        self.assertEqual(self.refused(False, "return", method="constructor"), {("constructor", "condition", "sender = 0")})

    def test_transient_storage(self):
        # The callee could come back and find the word.
        (method, reason, goal), = self.refused(True, "invoke")
        self.assertEqual((method, reason), ("ring(address)", "unsupported"))
        self.assertRegex(goal, "^pc [0-9]+: a call while other methods are open$")
        # It would stay until the end of the transaction.
        self.assertEqual(self.refused(True, "return"), {
            ("ring(address)", "condition", "every path that passes the lock finds it open and leaves it as it was")})

    def test_the_ether_of_a_constructor(self):
        link = codegen.link

        def verify(added):
            def linked(items, *rest):
                if ("data", "runtime") in items:
                    # Directly before the size, DUP1 and the place of the runtime, which the constructor returns.
                    place = items.index(("ref", "runtime")) - 2
                    items = [*items[:place], *added, *items[place:]]
                return link(items, *rest)

            with TemporaryDirectory(prefix="hence-purse-") as folder:
                source = Path(folder) / "Purse.hence"
                source.write_text(PURSE)
                with patch.object(codegen, "link", linked):
                    return core.build(source, Path(folder) / "package", 1 << 24)

        self.assertEqual(verify([])["status"], "verified")
        # PUSH0, POP. So it is not the place of the added code that is refused.
        self.assertEqual(verify([b"\x5f\x50"])["status"], "verified")
        for name, (added, why) in THEFTS.items():
            with self.subTest(theft=name):
                with self.assertRaises(core.Rejected) as caught:
                    verify(added)
                (row,) = caught.exception.open
                self.assertEqual((row["method"], row["reason"]), ("constructor", "unsupported"))
                self.assertRegex(row["goal"], f"^pc [0-9]+: {why}$")


if __name__ == "__main__":
    unittest.main()
