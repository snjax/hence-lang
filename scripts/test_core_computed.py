#!/usr/bin/env python3
"""Fields that an invariant computes and no slot holds.

    python3 -B scripts/test_core_computed.py

The compiler leaves a slot out if that pays for itself. Every form that it can offer has to verify, not only
the cheapest one, and hints that leave out any other slot are refused: a field that nothing determines, two
that only determine each other, or one that the code still stores.
"""
from dataclasses import replace
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "scripts"), str(ROOT)]
import core
import core_explain
from backend.core import choose, codegen, computed, ir, stock, upgrade
from backend.core.evm import OPS, disassemble

SMALL = ROOT / "tests/core/small"
OPTIONS = codegen.Options(packing=False)
UNPLACED = "the storage layout keeps all entries apart and has a place for every table that no invariant determines"
UPGRADEABLE = """contract Shelf {
  upgradeable by keeper
  state keeper: address
  state used, free: UInt
  invariant used + free == 100
  constructor() { keeper = caller free = 100 }
  external put(n: UInt) { require n <= free free -= n used += n }
  external view room() = free
  abi { setCode(address) = upgrade }
}
"""
NEXT = """import "Shelf.hence"
contract ShelfV2 {
  upgrade from Shelf { used = old.used free = old.free }
  state used, free: UInt
  invariant used + free == 100
  constructor() { free = 100 }
  external take(n: UInt) { require n <= used free += n used -= n }
  external put(n: UInt) { require n <= free free -= n used += n }
  external view room() = free
}
"""


def lowered(source):
    return stock.lower(json.loads(core.specification(source)))[0]


def stored(source):
    """The contract with every field in a slot."""
    return codegen.compiled(lowered(source), OPTIONS, None, {})


def without(source, field):
    """The contract with this field computed."""
    forms = (codegen.compiled(other()[0], OPTIONS, None, {}) for other in lowered(source).others)
    return next(out for out in forms if field not in out.hints["places"])


def judge(source, out, runtime=None, **hints):
    """What the theorem says about the contract, or why it is rejected."""
    runtime = runtime or out.runtime
    part = core.Part("", core.joined(source), out.creation.replace(out.runtime, runtime), runtime, out.hints | hints)
    try:
        return "verified", core.check(part, [], core.BLOCK, True)["computed"]
    except core.Rejected as exc:
        return exc.reason, exc.open[0]["goal"]


def version(source, gone=None, was=None):
    """One version of a contract, with the field `gone` computed. The compiler never does this, so it is forced here."""
    real = stock.lower
    said = json.loads(core.specification(source, "--version"))
    sums = {t: x for t, *x in computed.candidates(said["host"], {}) if t == gone}
    assert len(sums) == (gone is not None)
    with patch.object(stock, "lower", lambda spec, **options: real(spec, sums if spec is said["host"] else None, **options)):
        program, places = upgrade.lower(said, was and was.hints)
    out = codegen.compile(program, OPTIONS, places=places, library={})
    assert gone not in out.hints["places"]
    return core.Part(said["host"]["name"], core.joined(source), out.creation, out.runtime, out.hints,
                     version=said["number"] if said["upgradeable"] else 0, replaces=said["upgrade"]["from"] if said["upgrade"] else "")


def outcome(new, *old):
    """What the theorem says about a version, alone or as the one that replaces another, or why it is rejected."""
    try:
        return "verified", [x["table"] for x in core.check(new, list(old), core.BLOCK, True)["computed"]]
    except core.Rejected as exc:
        return exc.reason, exc.open[0]["goal"]


class Computed(unittest.TestCase):
    def test_every_form(self):
        for name, fields in ("Vat", {"gross": 6, "tax": 6, "net": 6}), ("Float", {"total": 10, "lent": 10, "idle": 10}), ("Raffle", {"count": 7, "free": 7}):
            source = SMALL / f"{name}.hence"
            forms = [codegen.compiled(other()[0], OPTIONS, None, {}) for other in lowered(source).others]
            left = [fields.keys() - out.hints["places"].keys() for out in forms]
            self.assertEqual(sorted(x for gone in left for x in gone), sorted(fields))
            for (field,), out in zip(left, forms):
                with self.subTest(contract=name, field=field):
                    equation = {"Vat": "net + tax == gross", "Float": "lent + idle == total", "Raffle": "count + free == 500"}[name]
                    self.assertEqual(judge(source, out), ("verified", [
                        {"contract": name, "table": field, "line": fields[field], "condition": equation}]))

    def test_an_equation_inside_a_conjunction(self):
        source = SMALL / "Lot.hence"
        for field in "lot", "sold", "left":
            with self.subTest(field=field):
                self.assertEqual(judge(source, without(source, field)), ("verified", [
                    {"contract": "Lot", "table": field, "line": 5, "condition": "sold + left == lot && lot <= 2^96"}]))
        self.assertNotIn("lot", codegen.compile(lowered(source), OPTIONS).hints["places"])
        # Only one side of the first two has to hold, so the equation says nothing about a state in which the other one does.
        # The third is a conjunction that only limits the field.
        for rule in "sold + left == lot || lot <= 2^96", "(sold + left == lot || left == 0) && lot <= 2^96", "sold <= lot && lot <= 2^96":
            with self.subTest(rule=rule), TemporaryDirectory(prefix="hence-computed-") as tmp:
                loose = Path(tmp) / "Lot.hence"
                loose.write_text(source.read_text().replace("sold + left == lot && lot <= 2^96", rule))
                program = lowered(loose)
                self.assertFalse(program.others)
                out = codegen.compile(program, OPTIONS)
                places = {k: v for k, v in out.hints["places"].items() if k != "lot"}
                self.assertEqual(judge(loose, out, places=places), ("layout", UNPLACED))

    def test_slots_that_must_not_be_left_out(self):
        """The first contract has a slot for every field, and only the hints say something else."""
        source = SMALL / "Float.hence"
        out = stored(source)
        places = out.hints["places"]
        self.assertEqual(judge(source, out), ("verified", []))
        drop = lambda *gone: {k: v for k, v in places.items() if k not in gone}
        for gone in ("lent", "idle"), ("lent", "total"), ("lent", "idle", "total"):
            with self.subTest(gone=gone):
                self.assertEqual(judge(source, out, places=drop(*gone)), ("layout", UNPLACED))
        # Here the code still uses the slot, which is no part of the storage any more.
        for field in places:
            with self.subTest(field=field):
                reason, goal = judge(source, out, places=drop(field))
                self.assertEqual(reason, "layout")
                self.assertRegex(goal, "^pc [0-9]+: read outside the layout$")

    def test_a_field_that_nothing_determines(self):
        with TemporaryDirectory(prefix="hence-computed-") as tmp:
            source = Path(tmp) / "Loose.hence"
            for rule in "a <= b", "a + b == a + b", "a - a == b - b", "a * 0 == b * 0", "a + c(zero) == b":
                source.write_text(f"contract Loose {{\n  state a, b: UInt\n  relation c(address): UInt\n  invariant {rule}\n"
                                  "  external f() { }\n  external view g() = a\n  external view h() = b\n}\n")
                out = codegen.compile(lowered(source), OPTIONS)
                places = out.hints["places"]
                self.assertEqual(set(places), {"a", "b", "c"}, rule)
                for field in "a", "b":
                    with self.subTest(rule=rule, field=field):
                        self.assertEqual(judge(source, out, places={k: v for k, v in places.items() if k != field}), ("layout", UNPLACED))

    def test_a_wrong_value(self):
        """The value is computed in the code, so a wrong operation has to break the proof."""
        source = SMALL / "Vat.hence"
        out = without(source, "net")
        entry = next(m["entry"] for m in out.hints["methods"] if m["signature"] == "gained()")
        after = [(pc, name) for pc, name, _ in disassemble(out.runtime) if pc > entry]
        pc = next(pc for pc, name in after if name == "sub")
        code = lambda op: out.runtime[:pc] + bytes([OPS[op][0]]) + out.runtime[pc+1:]
        self.assertEqual(judge(source, out, code("sub"))[0], "verified")
        for op in "add", "xor", "lt":
            with self.subTest(op=op):
                self.assertEqual(judge(source, out, code(op))[0], "condition")

    def test_a_view_during_a_call(self):
        """While `visit` waits, others may ask for the field that has no slot. So both numbers behind it have to be there before the call."""
        source = SMALL / "Float.hence"
        out = without(source, "idle")
        entry = {m["signature"]: m["entry"] for m in out.hints["methods"]}
        code = {pc: name for pc, name, _ in disassemble(out.runtime)}
        first = lambda op, after: next(pc for pc in code if pc > after and code[pc] == op)
        put = lambda pc, op: out.runtime[:pc] + bytes([OPS[op][0]]) + out.runtime[pc+1:]
        view, store = first("sub", entry["left()"]), first("sstore", entry["visit(address,uint256)"])
        self.assertLess(store, first("call", entry["visit(address,uint256)"]))
        self.assertEqual(judge(source, out)[0], "verified")
        self.assertEqual(judge(source, out, put(view, "add"))[0], "condition")
        reason, goal = judge(source, out, put(store, "tstore"))
        self.assertEqual(reason, "unsupported")
        self.assertIn("a call after a write to transient storage", goal)
        # The equation does not hold yet when the others come in.
        with TemporaryDirectory(prefix="hence-computed-") as tmp:
            late = Path(tmp) / "Float.hence"
            text, call = source.read_text(), "    call visitor.ring() during (deposit, left)\n"
            self.assertIn("    idle -= amount\n" + call, text)
            late.write_text(text.replace("    idle -= amount\n" + call, call + "    idle -= amount\n"))
            with self.assertRaisesRegex(core.Rejected, "already changed idle"):
                lowered(late)
            # Keep the read in the callback's scope, before the deferred debit.
            block = call + '    require idle <= 900000 else "Too much is left"\n'
            self.assertIn("    idle -= amount\n" + block, text)
            late.write_text(text.replace("    idle -= amount\n" + block, block + "    idle -= amount\n"))
            self.refused(late)

    def refused(self, source):
        """The package is rejected with every field in a slot and in each form without one."""
        forms = [stored(source), *(codegen.compiled(other()[0], OPTIONS, None, {}) for other in lowered(source).others)]
        self.assertGreater(len(forms), 1)
        for out in forms:
            with self.subTest(places=sorted(out.hints["places"])):
                self.assertEqual(judge(source, out)[0], "condition")

    def test_equations_that_fail_in_one_method(self):
        """An equation that some method breaks is no invariant, however close it comes. A difference below zero has no value."""
        near = (SMALL / "Float.hence").read_text()
        gap = """contract Gap {
  state top, used, rest: UInt
  invariant rest == top - used
  invariant top <= 1000000
  external raise(n: UInt) { require n <= 1000000 && top <= 1000000 - n top += n rest += n }
  external use(n: UInt) { require n <= rest used += n rest -= n }
  external view left() = rest
}
"""
        with TemporaryDirectory(prefix="hence-computed-") as tmp:
            source = Path(tmp) / "Near.hence"
            for text, old, new in (near, "if back { idle += amount }", "if back { idle += amount + 1 }"), (
                    gap, "require n <= rest used += n rest -= n", "require n <= top used += n if n <= rest { rest -= n } else { rest = 0 }"):
                self.assertIn(old, text)
                source.write_text(text.replace(old, new))
                self.refused(source)
            source.write_text(gap)
            for field in "top", "used", "rest":
                self.assertEqual(judge(source, without(source, field))[0], "verified", field)

    def test_a_total_that_nobody_reads(self):
        """`sum(Owner.coins) == total` gives `total`, but no code can add up all entries. So it has a slot unless nothing needs the value."""
        source = SMALL / "Coffer.hence"
        out = codegen.compile(lowered(source), OPTIONS)
        self.assertEqual(set(out.hints["places"]), {"Owner.coins", "Owner.tips", "given"})
        self.assertEqual(judge(source, out), ("verified", [
            {"contract": "Coffer", "table": "total", "line": 10, "condition": "sum(Owner.coins) == total"},
            {"contract": "Coffer", "table": "bought", "line": 11, "condition": "sum(Owner.tips) == bought + given"}]))
        text = source.read_text()
        with TemporaryDirectory(prefix="hence-computed-") as tmp:
            near = Path(tmp) / "Coffer.hence"
            # A field that the rule needs beside the sum has to stay.
            places = {k: v for k, v in out.hints["places"].items() if k != "given"}
            self.assertEqual(judge(source, out, places=places), ("layout", UNPLACED))
            # Without the rule nothing gives the value.
            loose = text.replace("  invariant sum(Owner.coins) == total\n", "")
            near.write_text(loose)
            self.assertEqual(judge(near, out), ("layout", UNPLACED))
            # A rule that holds for every value of the total gives none, and neither do entries without places.
            near.write_text(text.replace("== total\n", "== total - total + given\n"))
            self.assertEqual(judge(near, out), ("layout", UNPLACED))
            places = {k: v for k, v in out.hints["places"].items() if k != "Owner.coins"}
            self.assertEqual(judge(source, out, places=places), ("layout", UNPLACED))
            # A type with a limit needs the old value for its check, and so do a view and a condition.
            limited = text.replace("state total, bought: UInt", "state bought: UInt\n  state total: uint256")
            for changed in limited, limited.replace("external view allGiven", "external view all() = total\n  external view allGiven"):
                near.write_text(changed)
                form = codegen.compile(lowered(near), OPTIONS)
                self.assertIn("total", form.hints["places"])
                self.assertEqual(form.program.kept, {"total": 19})
            # Two debits of one entry can exceed the sum, and then the call has to fail. So `both` needs the value.
            near.write_text(text.replace("    require me != other\n", ""))
            with self.assertRaisesRegex(ir.IRError, "total can need more than one word.*Without a slot it could have any size, but in line 34 both\\(\\) needs its value"):
                lowered(near)

    def test_a_forged_package_that_hides_the_slot_of_a_total(self):
        """The source needs the value of `total`, for a view or for the limit of its type. The attacker wants a certificate without
        its slot. The rule gives the value, so the layout alone is no reason to refuse, and the code has to be one."""
        text = (SMALL / "Coffer.hence").read_text()
        view = "  external view all() = {}\n  external view allGiven"
        limited = text.replace("state total, bought: UInt", "state bought: UInt\n  state total: uint256")
        seen = text.replace("  external view allGiven", view.format("total"))
        with TemporaryDirectory(prefix="hence-computed-") as tmp:
            near = Path(tmp) / "Coffer.hence"

            def made(source):
                near.write_text(source)
                return codegen.compile(lowered(near), OPTIONS)
            small, wrong = made(text), made(text.replace("  external view allGiven", view.format("given")))
            out = made(limited.replace("  external view allGiven", view.format("total")))
            places, layout = out.hints["places"], out.hints["layout"]
            self.assertEqual(set(places), {"Owner.coins", "Owner.tips", "total", "given"})
            self.assertEqual(judge(near, out)[0], "verified")
            # The code uses the slot, and the hints say that the total is computed.
            rest, at = {k: v for k, v in places.items() if k != "total"}, places["total"]["entry"]
            self.assertTrue(all(p["entry"] != at for p in rest.values()))
            fewer = {k: v | {"entry": v["entry"] - (v["entry"] > at)} for k, v in rest.items()}
            entries = [e for i, e in enumerate(layout["entries"]) if i != at]
            for name, hints in ("an entry of no field", {"places": rest}), ("no entry", {"places": fewer, "layout": layout | {"entries": entries}}):
                with self.subTest(name):
                    reason, goal = judge(near, out, **hints)
                    self.assertEqual(reason, "layout")
                    self.assertRegex(goal, "^pc [0-9]+: (read|write) outside the layout$")
            # The slot goes to another field, whose value is the sum of others as well.
            self.assertEqual(judge(near, out, places=rest | {"bought": places["total"]})[0], "condition")
            # The code has no slot for the total either. It does not refuse what exceeds the type, or its view answers something else.
            for source, forged, goal in (limited, small, rf's "total" \[\] .* < {2**256}$'), (seen, wrong, r'= s "total" \[\]$'):
                near.write_text(source)
                self.assertNotIn("total", forged.hints["places"])
                with self.subTest(goal=goal):
                    reason, said = judge(near, forged)
                    self.assertEqual(reason, "condition")
                    self.assertRegex(" ".join(said.split()), goal)
            # Slots for half of all owners. The entries of the others would be missing in the sum.
            near.write_text(text)
            entries = [e | {"bits": e["bits"] - 1} if "direct" in e else e for e in small.hints["layout"]["entries"]]
            self.assertNotEqual(entries, small.hints["layout"]["entries"])
            self.assertEqual(judge(near, small, layout=small.hints["layout"] | {"entries": entries}), ("layout", UNPLACED))

    def test_a_total_that_limits_its_entries(self):
        """That a `UInt` entry fits one word can follow from the stored total alone. Then the total has a slot, unless an invariant limits it."""
        source = ROOT / "examples/ledgers/Rewards.hence"
        text, rule = source.read_text(), "  invariant sum(Provider.units) == shares\n"
        self.assertEqual(text.count(rule), 1)
        with TemporaryDirectory(prefix="hence-computed-") as tmp:
            near = Path(tmp) / "Rewards.hence"
            for more, slot in ("", True), ("  invariant shares <= 10^30\n", False):
                with self.subTest(limit=more):
                    near.write_text(text.replace(rule, rule + more))
                    out = codegen.compile(lowered(near), OPTIONS)
                    self.assertEqual("shares" in out.hints["places"], slot)
                    self.assertEqual(judge(near, out)[0], "verified")

    def test_entries_and_a_total_without_a_limit(self):
        """Nothing limits either of them. The refusal says why the total has a slot: for its entries, or for a reader."""
        text = ("contract Entries {\n  entity Owner(who: address) { coins: UInt }\n  state total: UInt\n  invariant sum(Owner.coins) == total\n\n"
                "  external put(n: UInt) {\n    total += n\n    Owner(caller).coins += n\n  }\n}\n")
        with TemporaryDirectory(prefix="hence-computed-") as tmp:
            near = Path(tmp) / "Entries.hence"
            for more, why in (("", r"in line 8 only its value shows that the new Owner\.coins fits one word$"),
                              ("  external view all() = total\n", r"in line 10 all\(\) needs its value$")):
                with self.subTest(why=why):
                    near.write_text(text.replace("  }\n}\n", f"  }}\n{more}}}\n"))
                    with self.assertRaisesRegex(ir.IRError, "total can need more than one word.*Without a slot it could have any size, but " + why):
                        lowered(near)

    def test_a_total_that_somebody_reads(self):
        """As soon as a view, an event or a call uses the total, it has a slot again, and then it has to fit one word."""
        text = (SMALL / "Coffer.hence").read_text()
        uses = {
            "view": [("  external view allGiven", "  external view all() = total\n  external view allGiven")],
            "event": [("  constructor(", "  event Put(UInt)\n  constructor("),
                      ("    owner.coins += amount\n    total += amount\n", "    owner.coins += amount\n    emit Put(total)\n    total += amount\n")],
            "call": [("  entity Owner", "  interface Watcher { seen(amount: UInt) }\n  endpoint Guest using Watcher\n  entity Owner"),
                     ("  external put(owner: Owner, amount: UInt) {", "  external show(guest: Guest) { call guest.seen(total) }\n"
                      "  external put(owner: Owner, amount: UInt) {")],
            "condition": [("    owner.coins += amount\n", "    require total != 7\n    owner.coins += amount\n")]}
        with TemporaryDirectory(prefix="hence-computed-") as tmp:
            near = Path(tmp) / "Coffer.hence"
            for use, changes in uses.items():
                changed = text
                for old, new in changes:
                    self.assertEqual(changed.count(old), 1)
                    changed = changed.replace(old, new)
                with self.subTest(use=use):
                    near.write_text(changed)
                    with self.assertRaisesRegex(ir.IRError, "total can need more than one word.*Without a slot it could have any size, but in line [0-9]+ [a-zA-Z]+\\(\\) needs its value"):
                        lowered(near)
                    # With a limit that every method keeps, the same use is fine, and the total has its slot.
                    near.write_text(changed.replace("state total, bought: UInt", "state bought: UInt\n  state total: uint256"))
                    self.assertIn("total", codegen.compile(lowered(near), OPTIONS).hints["places"])

    def test_a_total_with_wrong_updates(self):
        """The rule is proved as with a slot, so a method that breaks it is refused."""
        text = (SMALL / "Coffer.hence").read_text()
        with TemporaryDirectory(prefix="hence-computed-") as tmp:
            near = Path(tmp) / "Coffer.hence"
            for old, new in (("    me.coins -= amount\n    total -= amount\n  }\n  external close", "    me.coins -= amount\n  }\n  external close"),
                             ("    total -= me.coins\n", "    total -= me.coins - 1\n"),
                             ("    owner.coins += amount\n    total += amount\n", "    owner.coins += amount\n    total += amount + 1\n")):
                with self.subTest(new=new):
                    self.assertEqual(text.count(old), 1)
                    near.write_text(text.replace(old, new))
                    out = codegen.compile(lowered(near), OPTIONS)
                    self.assertNotIn("total", out.hints["places"])
                    self.assertEqual(judge(near, out)[0], "condition")

    def test_the_choice(self):
        # One method writes both numbers, and the view would need two slots for the value of one.
        both = lowered(ROOT / "examples/auto/affine/Batches.hence")
        self.assertTrue(both.others)
        self.assertEqual(len(codegen.compile(both, OPTIONS).hints["places"]), 3)
        # Two equations share a field, which therefore keeps its slot.
        out = codegen.compile(lowered(SMALL / "Split.hence"), OPTIONS)
        self.assertEqual(len(out.hints["places"]), 3)
        self.assertIn("fee", out.hints["places"])
        # Without a difference the field goes that the source leaves to the invariant, in whatever order they are declared.
        text = (ROOT / "examples/auto/Allocation.hence").read_text()
        with TemporaryDirectory(prefix="hence-computed-") as tmp:
            source = Path(tmp) / "Allocation.hence"
            for order in "free, reserved, fees", "fees, reserved, free", "reserved, fees, free":
                source.write_text(text.replace("free, reserved, fees", order))
                self.assertEqual(set(codegen.compile(lowered(source), OPTIONS).hints["places"]), {"free", "reserved"}, order)
        # Never more than a cold slot for a method, and less in all.
        for name in "Float", "Raffle", "Split", "Vat":
            old, new = (choose.claims(f(lowered(SMALL / f"{name}.hence"))) for f in (
                lambda p: codegen.compiled(p, OPTIONS, None, {}), lambda p: codegen.compile(p, OPTIONS)))
            self.assertLess(sum(new.values()), sum(old.values())-20000, name)
            self.assertTrue(all(new[m] < old[m]+choose.COLD for m in old), name)

    def test_sums_that_exceed_a_word(self):
        """Both sides of the equation fit a word in the storage, so the sum of two of them has to."""
        def fields(text):
            with TemporaryDirectory(prefix="hence-computed-") as tmp:
                source = Path(tmp) / "Sum.hence"
                source.write_text(f"contract Sum {{\n  state a, b, c: UInt\n{text}\n  external f() {{ }}\n}}\n")
                return {t for t, *_ in computed.candidates(json.loads(core.specification(source)), {})}
        self.assertEqual(fields("  invariant a + b == c"), {"a", "b"})
        self.assertEqual(fields("  invariant a + b == c\n  invariant c <= 100"), {"a", "b", "c"})
        self.assertEqual(fields("  invariant a == b * 3"), set())
        self.assertEqual(fields("  invariant a == b * 3\n  invariant b < 100"), {"a"})

    def test_contracts_with_versions(self):
        """The next version may not have the invariant, so every field keeps its slot."""
        with TemporaryDirectory(prefix="hence-computed-") as tmp:
            source = Path(tmp) / "Shelf.hence"
            source.write_text(UPGRADEABLE)
            program, places = upgrade.lower(json.loads(core.specification(source, "--version")))
            out = codegen.compile(program, OPTIONS, places=places)
            self.assertLessEqual({"used", "free"}, out.hints["places"].keys())
            source.write_text(UPGRADEABLE.replace("  upgradeable by keeper\n", "").replace("  abi { setCode(address) = upgrade }\n", ""))
            self.assertEqual(len(codegen.compile(lowered(source), OPTIONS).hints["places"]), 2)

    def test_a_field_that_only_one_version_stores(self):
        with TemporaryDirectory(prefix="hence-computed-") as tmp:
            first, second = Path(tmp) / "Shelf.hence", Path(tmp) / "ShelfV2.hence"
            first.write_text(UPGRADEABLE)
            second.write_text(NEXT)
            stores, computes = version(first), version(first, "used")
            new = version(second, was=stores)
            self.assertEqual(outcome(new, stores), ("verified", []))
            # The second version needs a slot of the first one that nobody has written.
            with self.assertRaisesRegex(ir.IRError, "has no place for used"):
                version(second, was=computes)
            self.assertEqual(outcome(new, computes), ("condition", "the change finds the storage of the first version"))
            # The other way round the value is the same, because the new invariant has to hold after the change.
            self.assertEqual(outcome(version(second, "used", stores), stores), ("verified", ["used"]))
            for start in "0", "old.used + 1", "old.free":
                with self.subTest(start=start):
                    second.write_text(NEXT.replace("used = old.used", f"used = {start}"))
                    reason, goal = outcome(version(second, "used", stores), stores)
                    self.assertEqual(reason, "condition")
                    self.assertIn("an invariant of the new version holds after the upgrade", goal)
            # The change writes a value for a field that the second version only computes. It would stay behind in a slot
            # that no field of the second version has.
            second.write_text(NEXT.replace("used = old.used free = old.free", "used = 100 - old.used free = 100 - old.free").replace("room()", "left()"))
            self.assertEqual(outcome(version(second, was=stores), stores), ("verified", []))
            for field in "used", "free":
                with self.subTest(written=field):
                    self.assertEqual(outcome(version(second, field, stores), stores), (
                        "condition", f"every field that the change writes has a place in the second version, but {field} has none"))

    def test_a_missing_field_in_a_version(self):
        """The theorems about upgrades say as well that no field is missing, so a version without a place for one is rejected."""
        def lost(part, *gone):
            return replace(part, hints=part.hints | {"places": {k: v for k, v in part.hints["places"].items() if k not in gone}})

        with TemporaryDirectory(prefix="hence-computed-") as tmp:
            first, second = Path(tmp) / "Shelf.hence", Path(tmp) / "ShelfV2.hence"
            first.write_text(UPGRADEABLE)
            second.write_text(NEXT)
            old = version(first)
            new = version(second, was=old)
            for gone in ("keeper",), ("used", "free"):
                with self.subTest(gone=gone):
                    self.assertEqual(outcome(lost(old, *gone)), ("layout", UNPLACED))
                    # Here the fault is in the package that belongs to the first version.
                    self.assertEqual(outcome(new, lost(old, *gone)), ("callee", UNPLACED))
            self.assertEqual(outcome(lost(new, "used", "free"), old), ("layout", UNPLACED))
            write, end = core.certificate, "\nend Certificate\n"
            for new, others, said in ((old, [], "verified.contract.old.Determined"),
                                      (new, [old], "verified.contract.old.Determined ∧ verified.contract.new.Determined")):
                text = lambda *args: write(*args).removesuffix(end) + f"\nexample : {said} := verified.guarantee.determined{end}"
                with self.subTest(said=said), patch.object(core, "certificate", text):
                    self.assertEqual(outcome(new, *others), ("verified", []))


class Copied(unittest.TestCase):
    """Fields in the code that all their reads take from one place."""
    # Repeated reads in independent methods survive changes to the arithmetic outliner.
    SOURCE = """contract Fixed {
  state floor: UInt
  constructor(n: UInt) { floor = n }
  external first() { return floor }
  external second(n: UInt) { return if n < floor then floor else n }
  external third(n: UInt) { return n == floor }
  external fourth(n: UInt) { require n > floor }
}
"""

    def test_a_long_contract_tries_it_only_if_told_so(self):
        with TemporaryDirectory(prefix="hence-computed-") as tmp:
            source = Path(tmp) / "Fixed.hence"
            source.write_text(self.SOURCE)
            program = lowered(source)
        short = codegen.compile(program, OPTIONS)
        self.assertTrue(short.program.rows)
        self.assertEqual(choose.untried(short, OPTIONS), [])
        with patch.object(choose, "SMALL", choose.length(program)):
            self.assertEqual(codegen.compile(program, OPTIONS).creation, short.creation)
        with patch.object(choose, "SMALL", choose.length(program)-1):
            long = codegen.compile(program, OPTIONS)
            self.assertFalse(long.program.rows)
            self.assertLess(len(short.creation), len(long.creation))
            fields = sorted({name for _, name in short.program.rows})
            self.assertEqual(choose.untried(long, OPTIONS), fields)
            told = replace(OPTIONS, runs=200, search=True)
            self.assertTrue(codegen.compile(program, told).program.rows)
            self.assertEqual(choose.untried(long, told), [])

    def test_the_explanation_names_the_places(self):
        place = lambda field, start: dict(contract="Shares", field=field, start=start, length=32)
        found = dict(places=[place("part", 40), place("part", 90), place("rate", 140)])
        first, *fields = core_explain.engraved(found)
        self.assertIn("another hash", first)
        self.assertEqual(fields, ["part of Shares: 32 bytes at 40, 90", "rate of Shares: 32 bytes at 140"])
        self.assertIn("reads part, rate from one place", list(core_explain.engraved(found | {"untried": ["part", "rate"]}))[-1])


if __name__ == "__main__":
    core.tactics("compiled")
    unittest.main()
