#!/usr/bin/env python3
"""The hint about fields that a contract stores although nothing else in it depends on them.

    python3 -B scripts/test_core_unobserved.py

A field is named only if nothing that a caller sees depends on it. Each example here comes with a small change after which
somebody does see the field, and then the hint has to be gone.
"""
from dataclasses import replace
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "scripts"), str(ROOT)]
import core
from core_unobserved import sentences, unobserved

DEAL = """contract Deals {
  entity Deal(id: UInt) { amount: uint256 }
  state count, held: uint256
  state last: UInt
  invariant sum(Deal.amount) == held
  event Opened(UInt, UInt)
  external payable open() {
    emit Opened(count, paid)
    Deal(count).amount = paid
    held += paid
    count += 1
  }
  external close(id: UInt) {
    let amount = Deal(id).amount
    held -= amount
    Deal(id).amount = 0
    send(caller, amount)
  }
}
"""
TAKES = "    let amount = Deal(id).amount\n"
CURVE = (ROOT / "examples/auto/curves/ProductBand.hence").read_text()


class Unobserved(unittest.TestCase):
    def rows(self, text, reasons=(), computed=()):
        with TemporaryDirectory(prefix="hence-unobserved-") as tmp:
            source = Path(tmp) / "Source.hence"
            source.write_text(text)
            host = json.loads(core.specification(source, "--version"))["host"]
        return {r["table"]: [x["line"] for x in r["rules"]] for r in unobserved(host, set(reasons), computed)}

    def edited(self, text, *pairs):
        for old, new in pairs:
            self.assertEqual(text.count(old), 1, old)
            text = text.replace(old, new)
        return text

    def test_a_total_for_the_proof(self):
        self.assertEqual(self.rows(DEAL), {"held": [5]})
        read = TAKES, TAKES + "    let all = held\n"
        for name, *pairs in (
                ("a result", read, ("    send(caller, amount)\n", "    send(caller, amount)\n    return all\n")),
                ("an event", ("emit Opened(count, paid)", "emit Opened(count, held)")),
                ("a condition", ("    held += paid\n", "    require held < 2^128\n    held += paid\n")),
                ("a payment", read, ("send(caller, amount)", "send(caller, all)")),
                ("a view", ("  external close", "  external view total() = held\n  external close")),
                ("a branch", ("    held += paid\n    count += 1\n", "    if held > 5 { count += 1 }\n    held += paid\n")),
                ("a key", ("Deal(count).amount = paid", "Deal(held).amount = paid")),
                ("another field that is seen", ("    held += paid\n    count += 1\n", "    count = held\n    held += paid\n"))):
            with self.subTest(seen_in=name):
                self.assertEqual(self.rows(self.edited(DEAL, *pairs)), {})

    def test_a_chain_of_fields(self):
        """`last` keeps `held`, and nobody asks for either of them."""
        chain = self.edited(DEAL, ("    held += paid\n", "    last = held\n    held += paid\n"))
        self.assertEqual(self.rows(chain), {"held": [5], "last": []})
        self.assertEqual(self.rows(self.edited(chain, ("  external close", "  external view newest() = last\n  external close"))), {})

    def test_a_debit_that_can_fail_is_a_condition(self):
        self.assertEqual(self.rows(DEAL, {("close(uint256)", 15)}), {})
        self.assertEqual(self.rows(DEAL, {("close(uint256)", 16), ("open()", 15)}), {"held": [5]})

    def test_an_unknown_reads_what_determines_it(self):
        """`y = ?` is the solution of rules about `k`. The method has just given `k` a new value, so the stored one does not matter."""
        self.assertEqual(self.rows(CURVE), {"k": [9, 10]})
        for name, pair in (("the old value", ("    k = x * y\n", "")), ("a part of it", ("    k = x * y\n", "    k -= 0\n")),
                           ("only in some calls", ("    k = x * y\n", "    if amount > 5 { k = x * y }\n")),
                           ("a call in between", ("    k = x * y\n", "    k = x * y\n    send(caller, 0)\n"))):
            with self.subTest(uses=name):
                self.assertEqual(self.rows(self.edited(CURVE, pair)), {})

    def test_what_the_constructor_writes(self):
        text = "contract Fixed {\n  state a, b: UInt\n  constructor() { a = 1 b = 2 }\n  external view first() = a\n}\n"
        self.assertEqual(self.rows(text), {"b": []})

    def test_a_field_without_a_slot(self):
        self.assertEqual(self.rows(DEAL, computed={"held"}), {})

    def test_the_words(self):
        first, last = "No result, event, condition or call of this contract depends on `k`.", (
            "A call that writes it pays about 5,000 gas for that, or 22,100 if the field was zero.")
        told = lambda *rules: list(sentences(dict(table="k", rules=list(rules))))
        self.assertEqual(told(), [first, "No invariant mentions it either.", last])
        self.assertEqual(told(dict(line=12)), [first, "It is stored only for the invariant in line 12.", last])
        self.assertEqual(told(dict(line=12), dict(line=3, file="Base.hence")),
                         [first, "It is stored only for the invariants in line 12 and Base.hence, line 3.", last])
        why = "It has a slot because line 9 has to fail when the new value exceeds the type, and only the stored value shows that. A `UInt` has no such limit."
        self.assertEqual(list(sentences(dict(table="k", rules=[dict(line=12)], limit=dict(line=9)))),
                         [first, "It is stored only for the invariant in line 12.", why, last])

    def test_the_report(self):
        """A build goes on and names the field. A contract with upgrades is silent, since the next version may read it."""
        with TemporaryDirectory(prefix="hence-unobserved-") as tmp:
            source = Path(tmp) / "Shelf.hence"
            source.write_text("contract Shelf {\n  state n, seen: UInt\n  external put() { n = 1 seen = 2 }\n  external view room() = n\n}\n")
            report = core.build(source, Path(tmp) / "package", core.BLOCK)
            self.assertEqual((report["status"], report["unobserved"]), ("verified", [dict(contract="Shelf", table="seen", rules=[], limit=None)]))
            said = list(core.text().report(report, Path(tmp) / "package"))
            self.assertIn("  No result, event, condition or call of this contract depends on `seen`.", said)
            self.assertTrue(any("Stored without a use: seen" in line for line in said), said)
            part = core.member(source, Path(tmp) / "package")
            found = dict(methods=report["methods"], computed=[])
            self.assertEqual([r["table"] for r in core.unobserved(part, found)], ["seen"])
            for changed in replace(part, version=1), replace(part, replaces="Old"):
                self.assertEqual(core.unobserved(changed, found), [])

    def test_why_a_total_has_a_slot(self):
        """As `uint256` a total refuses at the limit of its type, and the report names the line. As `UInt` it has no slot."""
        text = ("contract Jar {\n  entity Owner(who: address) { coins: uint256 }\n  state total: uint256\n  invariant sum(Owner.coins) == total\n"
                "  external put(n: UInt) {\n    Owner(caller).coins += n\n    total += n\n  }\n  external view mine() = Owner(caller).coins\n}\n")
        with TemporaryDirectory(prefix="hence-unobserved-") as tmp:
            source = Path(tmp) / "Jar.hence"
            row = dict(contract="Jar", table="total", rules=[dict(line=4)], limit=dict(line=7))
            first = "    Owner(caller).coins += n\n    total += n\n"
            earlier = [dict(row, limit=dict(line=6))]
            for name, pair, computed, hint in (("as uint256", ("", ""), [], [row]), ("before another write", (first, "    total += n\n    Owner(caller).coins += n\n"), [], earlier),
                                               ("as UInt", ("total: uint256", "total: UInt"), ["total"], [])):
                with self.subTest(name):
                    source.write_text(self.edited(text, pair) if pair[0] else text)
                    report = core.build(source, Path(tmp) / name.replace(" ", ""), core.BLOCK)
                    self.assertEqual((report["status"], [c["table"] for c in report["computed"]], report["unobserved"]), ("verified", computed, hint))


if __name__ == "__main__":
    unittest.main()
