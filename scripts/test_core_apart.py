"""Fields share a storage word only if the proof is found like that.

    python3 -B scripts/test_core_apart.py

If a proof stays open and there is no example against the source, the driver gives each field a slot of its own and proves that
code. With --apart it does so at once. Fields that only the constructor writes stand in the code, and they get slots for the same
reason, or if the chain would not accept the longer code. Here the proofs are replaced by answers, so the tests do not depend on what the prover can
do today, except the one that proves both codes of a contract.
"""
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "scripts"), str(ROOT)]
import core
import core_explain
import core_solvers
import core_unproved
from backend.core import codegen, ir, upgrade

CUBE = """contract Cube {
  external view value(n: uint64, a: uint32) {
    require 0 < a
    let y = max ? { a * y + y^3 <= n }
    return y
  }
}
"""
SHARED = """contract Shared {
  state total: uint128
  state last: uint64
  external put(n: uint128) {
    require total + n < 2^128
    total += n
    last = now
  }
}
"""
CHOICES = """contract Choices {
  state free: uint64
  state used: uint64
  state last: uint64
  state who: address
  invariant free + used == 100
  constructor() { free = 100 }
  external take(n: uint64) {
    require n <= free
    free -= n
    used += n
    last = now
    who = caller
  }
}
"""
# Two fields that can share a slot, and one that only the constructor writes.
OWNED = SHARED.replace("Shared", "Owned").replace("  external", "  state owner: address\n  constructor() { owner = caller }\n  external").replace(
    "require", "require caller == owner && ")
ALONE_OWNED = """contract AloneOwned {
  state owner: address
  state total: UInt
  constructor() { owner = caller }
  external put(n: UInt) {
    require caller == owner
    total = n
  }
}
"""
# The code of the second method reads the owner once more.
TWO_OWNED = ALONE_OWNED.replace("AloneOwned", "TwoOwned").replace("  constructor() {", "  state first: UInt\n  constructor() { first = now").replace(
    "== owner", "== owner && n != first")[:-2] + "  external clear() { require caller == owner total = 0 }\n}\n"
# Two tables in the code are longer than all the rest.
TABLES = """contract Tables {
  enum Place { a, b, c, d, e, f, g, h }
  state one, two: UInt[Place]
  constructor(n: UInt, m: UInt) {
    one[a] = n
    two[b] = m
  }
  external view first(at: Place) = one[at]
  external view second(at: Place) = two[at]
}
"""
# A solver that finds every question hard, except the one whether it is there.
SILENT = """#!/bin/sh
while read -r number question; do
  case "$question" in "(assert true)") echo "$number sat"; echo easy;; *) echo "$number unknown"; echo hard;; esac
done
"""
ALONE = """contract Alone {
  state total: UInt
  external put(n: UInt) { total = n }
}
"""
VERSIONED = """contract Versioned {
  upgradeable by keeper
  state keeper: address
  state open: bool
  constructor() { keeper = caller }
  external turn() { open = !open }
}
"""
NEXT = """import "Versioned.hence"
contract Next {
  upgrade from Versioned {
    count = 0
    keeper = old.keeper
    open = old.open
  }
  state open: bool
  state count: uint64
  state keeper: address
  external turn() { open = !open count += 1 }
}
"""
LIMITS = """contract Limits {{
  state high, low: {0}
  invariant high {1}
  invariant low {2}
  constructor() {{ low = 1 }}
  external put(n: UInt) {{
    require n <= low
    high = n
    low = n
  }}
}}
"""
GROUPS = """
import random
from backend.core.share import groups
for seed in range(1500):
    r = random.Random(seed)
    fields = {("f", f"x{i}"): r.choice((1, 8, 20, 64, 100, 160)) for i in range(r.randint(4, 8))}
    use = lambda: {(f, ()): r.choice((1, 1, 2)) for f in fields if r.random() < .5}
    print(sorted(map(sorted, groups(fields, [(1, False, use(), use()) for _ in range(3)]))))
"""
OPEN = dict(line=None, path="", assumptions=[], goal="open", reason="condition")


class Apart(unittest.TestCase):
    def test_replay_keeps_root_search_options(self):
        pool = ROOT / "examples/core/ThreePool.hence"
        self.assertEqual(core_unproved.options(pool), dict(clock=None, apart=False, estimates=True))
        exchange = ROOT / "examples/core/Exchange.hence"
        self.assertEqual(core_unproved.options(exchange), dict(clock=None, apart=True, estimates=False))
        self.assertTrue(core_unproved.options(ROOT / "examples/fixed/Token.hence")["estimates"])

    def build(self, source, *answers, **options):
        """What comes out, the storage of each code that was to be proved, and what the user was told."""
        tried, answers, self.images = [], list(answers), []

        def verify(source, folder, *_, **__):
            places = json.loads((folder / "hints.json").read_text())["places"]
            self.images.append((folder / "runtime.hex").read_text())
            tried.append(any(p.get("shift") for p in places.values()))
            if rows := answers.pop(0):
                refusal = core.Rejected(rows[0].get("reason", "condition"), "open", "put(uint128)")
                refusal.open = [OPEN | {"method": "put(uint128)"} | r for r in rows]
                refusal.short = rows[0].get("short", False)
                raise refusal
            return {"methods": [], "example": None, "storage": {}}
        real, core.verify = core.verify, verify
        said = StringIO()
        try:
            with TemporaryDirectory() as tmp, redirect_stderr(said):
                path, package = Path(tmp) / "C.hence", Path(tmp) / "package"
                path.write_text(source)
                try:
                    self.report = core.build(path, package, core.BLOCK, **options)
                    places = json.loads((package / "hints.json").read_text())["places"]
                    out = "shared" if any(p.get("shift") for p in places.values()) else "apart"
                except core.Rejected as exc:
                    self.assertFalse(package.exists())
                    out = exc.open[0]["goal"]
        finally:
            core.verify = real
        self.assertEqual(answers, [], "fewer proofs than expected")
        return out, tried, said.getvalue()

    def test_open_root_search_is_recompiled_and_reproved(self):
        entry = {"path": "start of the loop 2.22"}
        out, tried, said = self.build(CUBE, [entry], None)
        self.assertEqual((out, tried), ("apart", [False, False]))
        self.assertIn("without trial rounds", said)
        self.assertNotEqual(*self.images)
        self.assertEqual(self.report["storage"], {})
        # The second image must fail too if its proof stays open.
        self.assertEqual(self.build(CUBE, [entry], [entry])[:2], ("open", [False, False]))

    def test_direct_search_is_the_same_image_as_the_proved_retry(self):
        entry = {"path": "start of the loop 2.22"}
        self.build(CUBE, [entry], None)
        direct = self.images[-1]
        self.assertEqual(self.build(CUBE, None, estimates=False), ("apart", [False], ""))
        self.assertEqual(self.images, [direct])
        self.assertEqual(self.build(CUBE, [entry], estimates=False)[:2], ("open", [False]))
        self.assertEqual(self.images, [direct])

    def test_a_layout_retry_keeps_the_general_search(self):
        source = SHARED[:-2] + CUBE.split("{", 1)[1]
        entry = {"path": "start of the loop 2.22"}
        # First the estimate blocks a proof, then the two fields need their own slots.
        out, tried, _ = self.build(source, [entry], [{}], None, clock=64)
        self.assertEqual((out, tried), ("apart", [True, True, False]))
        self.assertEqual(len(set(self.images)), 3)
        combined = self.images[-1]
        self.build(source, None, clock=64, estimates=False, apart=True)
        self.assertEqual(self.images, [combined])
        # A failed proof for the final image must still discard the package.
        self.assertEqual(self.build(source, [entry], [{}], [{}], clock=64)[0], "open")

    def test_root_retry_is_only_for_the_whole_program_and_a_proof_gap(self):
        entry = {"path": "start of the loop 2.22"}
        for extra in ({"short": True}, {"example": "a call"}, {"contract": "Other"}, {"path": "success 2.22"}):
            with self.subTest(extra=extra):
                self.assertEqual(self.build(CUBE, [entry | extra])[:2], ("open", [False]))
        self.assertEqual(self.build(CUBE, [entry], scope=core.Scope(part=(1, 2)))[:2], ("open", [False]))
        self.assertEqual(self.build(ALONE, [entry])[:2], ("open", [False]))

    def test_a_proof_with_shared_words_is_enough(self):
        self.assertEqual(self.build(SHARED, None), ("shared", [True], ""))
        self.assertEqual(self.report["storage"], {})

    def test_an_open_proof_gives_each_field_a_slot(self):
        out, tried, said = self.build(SHARED, [{}], None)
        self.assertEqual((out, tried), ("apart", [True, False]))
        self.assertIn("a slot of its own", said)
        self.assertNotIn("the solvers", said)
        self.assertEqual(self.report["storage"], {"apart": ["put(uint128)"], "parted": {"fields": [["last", "total"]], "methods": ["put(uint128)"]}})

    def test_the_report_names_the_hard_questions(self):
        out, tried, said = self.build(SHARED, [{"questions": 25}], None)
        self.assertEqual((out, tried), ("apart", [True, False]))
        self.assertIn("(last, total), since one path asks 25 hard questions", said)
        self.assertEqual(self.report["storage"]["parted"]["questions"], 25)

    def attempts(self, source, *answers, **options):
        """For each code that was to be proved: whether fields share a slot, whether one stands in the code, whether the first open
        condition ends the run, and the limit of hard questions. Then the storage of the report, or what stayed open."""
        tried, answers, self.engraved = [], list(answers), (kept := [])

        def verify(source, folder, limit, callees, first, *_, questions=0, **__):
            places = json.loads((folder / "hints.json").read_text())["places"].values()
            tried.append((any(p.get("shift") for p in places), any("code" in p for p in places), first, questions))
            kept.append([name for name, p in json.loads((folder / "hints.json").read_text())["places"].items() if "code" in p])
            if (row := answers.pop(0)) is not None:
                refusal = core.Rejected("condition", "open", "put(uint128)")
                refusal.open = [OPEN | {"method": "put(uint128)"} | row]
                raise refusal
            return {"methods": [], "example": None, "storage": {}, "engraved": {}}
        with TemporaryDirectory() as tmp, patch.object(core, "verify", verify), redirect_stderr(StringIO()) as said:
            source_, package = Path(tmp) / "C.hence", Path(tmp) / "package"
            source_.write_text(source)
            try:
                out = core.build(source_, package, core.BLOCK, **options)["storage"]
                hints = json.loads((package / "hints.json").read_text())
                self.assertEqual({k: v for k, v in out.items() if k in ("parted", "stored")}, {k: hints[k] for k in ("parted", "stored") if k in hints})
            except core.Rejected as exc:
                out = exc.open[0]["goal"]
        self.assertEqual(answers, [], "fewer proofs than expected")
        return out, tried, said.getvalue()

    def test_an_open_proof_gives_the_fields_in_the_code_slots(self):
        out, tried, said = self.attempts(ALONE_OWNED, {"questions": core.QUESTIONS}, None)
        self.assertEqual(tried, [(False, True, False, core.QUESTIONS), (False, False, False, 0)])
        self.assertEqual(out, {"stored": {"fields": ["owner"], "methods": ["put(uint128)"], "questions": core.QUESTIONS}})
        self.assertIn(f"only the constructor writes (owner), since one path asks {core.QUESTIONS} hard questions. Each of them gets a slot now", said)
        out, tried, _ = self.attempts(ALONE_OWNED, {"goal": "first"}, {"goal": "second"})
        self.assertEqual((out, len(tried)), ("second", 2))

    def test_retry_moves_both_digits_together(self):
        source = (ROOT / "bench/studies/Epoch.hence").read_text()
        out, tried, _ = self.attempts(source, {}, None)
        self.assertEqual(len(tried), 2)
        self.assertEqual(list(map(sorted, self.engraved)), [["cutoff.hi", "cutoff.lo"], []])
        self.assertEqual(out["stored"]["fields"], ["cutoff.hi", "cutoff.lo"])

    def test_few_fields_leave_the_code_one_at_a_time(self):
        for n, (left, stored) in enumerate([(["first", "owner"], None), (["owner"], ["first"]), (["first"], ["owner"]), ([], ["first", "owner"])]):
            out, tried, _ = self.attempts(TWO_OWNED, *[{}] * n, None)
            self.assertEqual((sorted(self.engraved[-1]), out.get("stored", {}).get("fields")), (left, stored))
            self.assertEqual([(first, limit) for *_, first, limit in tried], [(False, core.QUESTIONS), *[(True, core.QUESTIONS)] * 2, (False, 0)][:n+1])
        with patch.object(core, "FEW", 1):
            self.attempts(TWO_OWNED, {}, None)
            self.assertEqual(list(map(sorted, self.engraved)), [["first", "owner"], []])

    def test_shared_slots_go_first_then_the_fields_in_the_code_then_both(self):
        most, reason = core.QUESTIONS, {"methods": ["put(uint128)"]}
        parted, stored = {"parted": reason | {"fields": [["last", "total"]]}}, {"stored": reason | {"fields": ["owner"]}}
        steps = [(True, True, False, most), (False, True, True, most), (True, False, True, most), (False, False, False, 0)]
        for n, kept in enumerate(({}, parted | {"apart": reason["methods"]}, stored, parted | stored | {"apart": reason["methods"]})):
            out, tried, said = self.attempts(OWNED, *[{}] * n, None)
            self.assertEqual((out, tried, said.count("a proof stays open")), (kept, steps[:n+1], n))
        self.assertEqual(self.attempts(OWNED, *[{}] * 3, {"goal": "last"})[:2], ("last", steps))

    def test_apart_leaves_only_the_fields_in_the_code(self):
        out, tried, _ = self.attempts(OWNED, {}, None, apart=True)
        self.assertEqual(tried, [(False, True, False, core.QUESTIONS), (False, False, False, 0)])
        self.assertEqual((out["asked"], out["stored"]["fields"]), (True, ["owner"]))

    def test_another_code_does_not_help_a_wrong_source(self):
        for row in {"example": {"calls": []}}, {"reason": "gas"}, {"contract": "Other"}:
            self.assertEqual(self.attempts(OWNED, row | {"goal": "first"})[0], "first")

    def test_the_option_gives_each_field_a_slot_at_once(self):
        self.assertEqual(self.build(SHARED, None, apart=True), ("apart", [False], ""))
        self.assertEqual(self.report["storage"], {"asked": True})
        self.assertEqual(self.build(SHARED, [{"goal": "first"}], apart=True), ("first", [False], ""))

    def test_the_option_holds_for_every_code_that_the_compiler_tries(self):
        tried, real = [], codegen.Build.__init__

        def started(build, *args, **more):
            real(build, *args, **more)
            tried.append(any(f.shift for p in build.places.values() for f in p.fields))
        with patch.object(codegen.Build, "__init__", started):
            for runs in None, 1, 10**6:
                for apart in False, True:
                    tried.clear()
                    self.assertEqual(self.build(CHOICES, None, runs=runs, apart=apart)[:2], ("apart", [False]) if apart else ("shared", [True]))
                    self.assertGreater(len(tried), 1)
                    self.assertEqual(any(tried), not apart)

    def test_a_path_with_hard_questions_ends_and_gives_each_field_a_slot(self):
        for kept in [], ["keeper"]:
            with self.subTest(kept=kept):
                self.hard(kept)

    def hard(self, kept):
        """This one asks Lean too, with a solver that finds every question hard. The last attempt has no limit, and the real solvers."""
        limits, real = [], core.check

        def check(*args, questions=0, **more):
            limits.append(questions)
            # the second code is proved with the real solvers
            with patch.object(core_solvers, "find", (lambda: str(silent)) if questions else find):
                return real(*args, questions=questions, **more)
        find, said = core_solvers.find, StringIO()
        with TemporaryDirectory() as tmp:
            source, package, silent = (Path(tmp) / x for x in ("Choices.hence", "package", "silent"))
            source.write_text(CHOICES if not kept else CHOICES.replace("free = 100", "free = 100 keeper = caller").replace(
                "  state who", "  state keeper: address\n  state who").replace("require", "require caller == keeper && "))
            silent.write_text(SILENT)
            silent.chmod(0o755)
            with patch.object(core, "check", check), patch.object(core, "QUESTIONS", 1), redirect_stderr(said):
                report = core.build(source, package, core.BLOCK)
            hints = json.loads((package / "hints.json").read_text())
        self.assertEqual(limits, [1, 1, 1, 0] if kept else [1, 0])
        self.assertEqual((report["status"], report["storage"]["shared"]), ("verified", []))
        self.assertNotIn("engraved", report)
        self.assertEqual(kept, ["keeper"] if "stored" in hints else [])
        for reason in ("parted", "stored") if kept else ("parted",):
            self.assertEqual(report["storage"][reason], hints[reason])
            self.assertEqual(hints[reason]["questions"], 1)
        self.assertEqual(said.getvalue().count("one path asks 1 hard questions"), len(limits) - 1)

    def test_both_codes_are_proved(self):
        """This one asks Lean. The package keeps the choice, and `verify` finds the places in it."""
        def run(action, package, *options):
            said = StringIO()
            with redirect_stdout(said):
                self.assertEqual(core.main([action, str(source), str(package), *options]), 0, said.getvalue())
            report = json.loads(said.getvalue())
            self.assertEqual(report["status"], "verified")
            return report, " ".join(core_explain.slots(report))
        with TemporaryDirectory() as tmp:
            source, one, two = (Path(tmp) / x for x in ("Shared.hence", "one", "two"))
            source.write_text(SHARED)
            together, apart = "Fields that share a slot: last, total.", "Each field has a slot of its own, because the build was told so with --apart."
            self.assertEqual(run("build", one)[1], together)
            self.assertEqual(run("build", two, "--apart")[1], apart)
            self.assertNotEqual(*((x / "runtime.hex").read_text() for x in (one, two)))
            report, said = run("verify", two)
            self.assertEqual((report["storage"]["shared"], said), ([], ""))
            with redirect_stderr(StringIO()) as said, self.assertRaises(SystemExit):
                core.main(["verify", str(source), str(two), "--apart"])
            self.assertIn("--apart is for build, the package keeps it", said.getvalue())

    def lengths(self, source):
        """What the compiler makes of a source where the chain has these limits, and the forms that it has tried."""
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "C.hence"
            path.write_text(source)
            program = upgrade.lower(json.loads(core.specification(path, "--version")), None)[0]
        real = codegen.composed

        def compiled(**limits):
            tried = []

            def composed(program, options, *rest):
                tried.append((options.fixed, options.packing))
                return real(program, options, *rest)
            with patch.multiple(codegen, composed=composed, **limits):
                out = codegen.compile(program)
            return out.creation, out.left, tried
        return compiled, lambda **options: real(program, codegen.Options(**options), None, None)

    def test_a_code_that_is_too_long_with_its_fields_leaves_them_in_the_storage(self):
        compiled, form = self.lengths(TABLES)
        code, slots, all_, none_, neither = form(), form(fixed=False), (True, True), (False, True), (False, False)
        words = 2 * 8 * 32      # the bytes of all values
        self.assertTrue(code.holes and not slots.holes)
        self.assertLess(len(slots.runtime), words)
        self.assertLess(words + 8, len(code.runtime))
        self.assertEqual(compiled(), (code.creation, (), [all_]))
        self.assertEqual(compiled(LIMIT=words - 1), (slots.creation, ("fixed",), [none_]))
        self.assertEqual(compiled(LIMIT=words + 8), (slots.creation, ("fixed",), [all_, none_]))
        with self.assertRaisesRegex(ir.TooLong, "at most 9 can be deployed"):
            compiled(LIMIT=9)
        # The two arguments count, too. If no form is short enough, nothing changes.
        whole = len(code.creation) + 64
        self.assertEqual(compiled(START=whole), (code.creation, (), [all_]))
        self.assertEqual(compiled(START=whole - 1), (slots.creation, ("fixed",), [all_, none_]))
        self.assertEqual(compiled(START=len(slots.creation) + 63), (code.creation, (), [all_, none_, neither]))

    def test_a_code_that_is_too_long_with_shared_slots_gives_each_field_its_own(self):
        compiled, form = self.lengths(SHARED)
        shared, apart = form(), form(packing=False)
        self.assertLess(len(apart.creation), len(shared.creation))
        self.assertEqual(compiled(), (shared.creation, (), [(True, True)]))
        self.assertEqual(compiled(START=len(shared.creation) - 1), (apart.creation, ("packing",), [(True, True), (True, False)]))

    def test_the_user_learns_that_the_code_was_too_long(self):
        compiled, form = self.lengths(TABLES)
        with patch.object(codegen, "LIMIT", 2 * 8 * 32 - 1):
            out, tried, said = self.attempts(TABLES, None)
        self.assertEqual((out, tried), ({"long": {"fields": ["one", "two"], "apart": False}}, [(False, False, False, 0)]))
        self.assertIn("C: Only the constructor could write one, two, and still they have slots. With them in the code".replace("C:", "Tables:"), said)
        with patch.object(codegen, "START", len(self.lengths(SHARED)[1]().creation) - 1):
            out, _, said = self.attempts(SHARED, None)
        self.assertEqual(out, {"long": {"fields": [], "apart": True}})
        self.assertIn("Where fields share a slot, the contract would be too long for the chain", said)
        rows = " ".join(core_explain.slots({"storage": {"shared": [], "long": {"fields": [f"x{i}" for i in range(1023)], "apart": False}}, "upgradeable": None, "upgrade": None}))
        self.assertIn("x7 and 1,015 more, and still they have slots", rows)

    def test_an_example_against_the_source_ends_the_build(self):
        out, tried, said = self.build(SHARED, [{}, {"goal": "wrong", "example": {"call": []}}])
        self.assertEqual((tried, said), ([True], ""))

    def test_other_places_help_only_a_proof(self):
        """A missing package, too much gas and a contract that is called need something else, so nothing is proved twice. A row
        without a reason of its own does not come from Lean."""
        for row in {"reason": None}, {"reason": "gas"}, {"reason": "unsupported"}, {"reason": "callee"}, {"contract": "Token"}:
            with self.subTest(row):
                self.assertEqual(self.build(SHARED, [{"goal": "first"} | row]), ("first", [True], ""))
        self.assertEqual(self.build(SHARED, [{"goal": "first", "reason": "layout"}], None)[1], [True, False])
        self.assertEqual(self.build(SHARED, [{"goal": "first", "reason": "gas"}, {}], None)[1], [True, False])

    def test_the_layout_does_not_depend_on_the_machine(self):
        self.assertEqual(self.build(SHARED, [{"goal": "first", "short": True}]), ("first", [True], ""))

    def test_the_refusal_is_about_the_last_code(self):
        self.assertEqual(self.build(SHARED, [{"goal": "first"}], [{"goal": "second"}])[:2], ("second", [True, False]))

    def test_a_contract_with_versions_keeps_a_slot_for_each_field(self):
        """The next version finds each field where the old one had it, whatever the compiler does with other contracts."""
        self.assertEqual(self.build(VERSIONED, None), ("apart", [False], ""))

    def test_the_next_version_reads_the_places_out_of_the_old_package(self):
        """It follows them where they are, and does not build on a package whose fields share a slot."""
        def slots(package):
            return {f["fields"][0]["name"]: f["slot"] for f in json.loads((package / "hints.json").read_text())["families"]}

        def following(change):
            with TemporaryDirectory() as tmp:
                old, new, one, two = (Path(tmp) / x for x in ("Versioned.hence", "Next.hence", "one", "two"))
                old.write_text(VERSIONED)
                new.write_text(NEXT)
                core.build(old, one, core.BLOCK)
                hints = json.loads((one / "hints.json").read_text())
                change({f["name"]: f for f in hints["families"]})
                (one / "hints.json").write_text(json.dumps(hints))
                core.build(new, two, core.BLOCK, [(old, one)])
                return slots(one), slots(two)

        def exchanged(old):
            old["keeper"]["slot"], old["open"]["slot"] = old["open"]["slot"], old["keeper"]["slot"]

        def shared(old):
            old["keeper"].update(slot=old["open"]["slot"], fields=[old["keeper"]["fields"][0] | {"shift": 1, "bits": 160}])

        real, core.verify = core.verify, lambda *_, **__: {"methods": [], "example": None, "storage": {}}
        try:
            places = []
            for change in (lambda old: None), exchanged:
                before, after = following(change)
                places.append(before)
                self.assertEqual({x: after[x] for x in before}, before)
                self.assertNotIn(after["count"], before.values())
            self.assertNotEqual(*places)
            with self.assertRaisesRegex(core.Rejected, "an upgrade of packed storage is not supported yet"):
                following(shared)
        finally:
            core.verify = real

    def test_the_fields_of_a_slot_are_the_same_in_every_run(self):
        """Python goes through a set in another order in each process."""
        runs = {subprocess.run([sys.executable, "-B", "-c", GROUPS], cwd=ROOT, env=os.environ | {"PYTHONHASHSEED": str(seed)}, text=True,
                               capture_output=True, check=True).stdout for seed in range(1, 7)}
        self.assertEqual([len(x.splitlines()) for x in runs], [1500])

    def test_the_report_names_the_fields_of_a_slot(self):
        at = lambda entry, field, shift: dict(entry=entry, field=field, shift=shift)
        self.assertEqual(core.together({"high": at(0, 0, 128), "alone": at(0, 1, 0), "low": at(0, 0, 0)}), [["low", "high"]])
        # What stands in the code, or behind it, has no slot to share.
        self.assertEqual(core.together({"low": at(0, 0, 0), "owner": {"code": [[40, 20]]}, "high": at(0, 0, 128), "start": {"behind": 0}}), [["low", "high"]])

    def test_the_report_says_why_no_slot_is_shared(self):
        said = lambda storage, **more: " ".join(core_explain.slots({"storage": storage, "upgradeable": None, "upgrade": None} | more))
        self.assertEqual(said({"shared": [["low", "high"]]}), "Fields that share a slot: low, high.")
        self.assertIn("a proof stays open: put(uint128)", said({"shared": [], "apart": ["put(uint128)"]}))
        long = said({"shared": [], "apart": ["put(uint128)"], "parted": {"fields": [["low", "high"]], "methods": ["put(uint128)"], "questions": 25}})
        self.assertIn("share a slot (low, high), a proof stays open: put(uint128). One path asks 25 hard questions.", long)
        self.assertIn("told so with --apart", said({"shared": [], "asked": True}))
        for key in ("upgradeable", "upgrade"):
            self.assertIn("an upgrade cannot take over shared slots yet", said({"shared": []}, **{key: {"method": "next()"}}))
        self.assertEqual(said({"shared": []}), "")
        kept = said({"shared": [["low", "high"]], "stored": {"fields": ["owner"], "methods": ["put(uint128)"], "questions": 96}})
        self.assertIn("Fields that share a slot: low, high. Only the constructor writes owner, and still they have slots.", kept)
        self.assertIn("a proof stays open: put(uint128). One path asks 96 hard questions.", kept)

    def test_a_limit_with_one_bit_too_many(self):
        self.assertEqual(self.build(LIMITS.format("UInt", "<= 2^128", "<= 2^128"), None), ("apart", [False], ""))
        [row] = self.report["storage"]["closer"]
        self.assertEqual(row, {"limits": [{"line": 3, "power": 128}, {"line": 4, "power": 128}], "slots": [["high", "low"]]})
        first, second = core_explain.closer(row)
        self.assertEqual(first, "The limit 2^128 in line 3 and line 4 takes 129 bits. With < in place of <=, high and low would fit one slot.")
        self.assertIn("refuse this one value more", second)

    def test_only_as_many_limits_as_needed_are_named(self):
        """129 and 128 bits are one too many, so one of the two limits is enough. The limit of `other` has nothing to do with it."""
        source = LIMITS.format("UInt", "<= 2^128", "<= 2^127").replace("  constructor", "  state other: UInt\n  invariant other <= 2^255\n  constructor")
        self.assertEqual(self.build(source, None), ("apart", [False], ""))
        self.assertEqual(self.report["storage"]["closer"], [{"limits": [{"line": 4, "power": 127}], "slots": [["high", "low"]]}])

    def test_no_hint_where_it_would_change_nothing(self):
        for limits, out in ((("< 2^128", "< 2^128"), "shared"), (("<= 2^100", "<= 2^100"), "shared"), (("<= 2^200", "<= 2^200"), "apart")):
            self.assertEqual(self.build(LIMITS.format("UInt", *limits), None)[0], out, limits)
            self.assertNotIn("closer", self.report["storage"], limits)

    def test_no_hint_if_a_field_would_only_change_its_neighbour(self):
        """`rate` shares a slot with `total` already. With 64 and 192 bits it could join `grown` instead, and there would be as many slots as before."""
        source = """contract Moves {
  state grown, rate, total: UInt
  invariant grown <= 2^192 && rate <= 2^64
  invariant total < 2^112
  external put(n: UInt) {
    require n < 2^64
    grown = n
    rate = n
    total = n
  }
}
"""
        self.assertEqual(self.build(source, None)[0], "shared")
        self.assertEqual(self.report["storage"], {})
        # Without `total` the same limits do keep the other two apart.
        alone = source.replace(", total", "").replace("  invariant total < 2^112\n", "").replace("    total = n\n", "")
        self.assertEqual(self.build(alone, None)[0], "apart")
        self.assertEqual([r["slots"] for r in self.report["storage"]["closer"]], [[["grown", "rate"]]])

    def test_no_hint_if_no_field_is_to_share_a_slot(self):
        self.assertEqual(self.build(LIMITS.format("UInt", "<= 2^128", "<= 2^128"), None, apart=True)[0], "apart")
        self.assertEqual(self.report["storage"], {"asked": True})

    def test_no_hint_beside_an_open_proof(self):
        """The proof did not manage shared words, so one more pair of fields helps nobody."""
        source = LIMITS.format("UInt", "<= 2^128", "<= 2^128").replace("  state high", "  state a, b: uint8\n  state high").replace("    high = n", "    a += 1\n    b += 1\n    high = n")
        self.assertEqual(self.build(source, [{}], None)[:2], ("apart", [True, False]))
        self.assertNotIn("closer", self.report["storage"])

    def test_without_shared_words_there_is_one_proof(self):
        self.assertEqual(self.build(ALONE, [{"goal": "first"}]), ("first", [False], ""))


if __name__ == "__main__":
    core_solvers.find()
    core.built("test_core_apart", *core.MODULES)
    unittest.main()
