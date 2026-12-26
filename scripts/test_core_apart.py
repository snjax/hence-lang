"""Fields share a storage word only if the proof is found like that.

    python3 -B scripts/test_core_apart.py

If a proof stays open and there is no example against the source, the driver gives each field a slot of its own and proves that
code. With --apart it does so at once. Here the proofs are replaced by answers, so the tests do not depend on what the prover can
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
from backend.core import codegen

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
    def build(self, source, *answers, **options):
        """What comes out, the storage of each code that was to be proved, and what the user was told."""
        tried, answers = [], list(answers)

        def verify(source, folder, *_, **__):
            places = json.loads((folder / "hints.json").read_text())["places"]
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

    def test_a_proof_with_shared_words_is_enough(self):
        self.assertEqual(self.build(SHARED, None), ("shared", [True], ""))
        self.assertEqual(self.report["storage"], {})

    def test_an_open_proof_gives_each_field_a_slot(self):
        out, tried, said = self.build(SHARED, [{}], None)
        self.assertEqual((out, tried), ("apart", [True, False]))
        self.assertIn("a slot of its own", said)
        self.assertEqual(self.report["storage"], {"apart": ["put(uint128)"]})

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
        self.assertIn("told so with --apart", said({"shared": [], "asked": True}))
        for key in ("upgradeable", "upgrade"):
            self.assertIn("an upgrade cannot take over shared slots yet", said({"shared": []}, **{key: {"method": "next()"}}))
        self.assertEqual(said({"shared": []}), "")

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
