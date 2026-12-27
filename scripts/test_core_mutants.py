#!/usr/bin/env python3
"""Controls of untrusted/core_mutants.py: a harmless change is equal, and a wrong proof is a hole.

    python3 -B scripts/test_core_mutants.py
"""
from collections import Counter
from contextlib import redirect_stdout
from dataclasses import replace
from functools import partial
import io
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "untrusted"), str(ROOT / "scripts"), str(ROOT)]
import core
import core_mutants
from backend.core.evm import OPS, disassemble

SOURCE = ROOT / "examples/auto/Allocation.hence"
CALLEES = ROOT / "tests/core/callees"
# Cancun instructions outside of the model by the number of their arguments, and instructions of the source in whose
# place they stand. ORIGIN, GASPRICE, COINBASE, NUMBER, PREVRANDAO, GASLIMIT, CHAINID, BASEFEE, BLOBBASEFEE. EXTCODEHASH,
# BLOCKHASH, BLOBHASH. SELFDESTRUCT, EXTCODECOPY, CREATE2, CALLCODE.
REFUSED = {0: (0x32, 0x3a, 0x41, 0x43, 0x44, 0x45, 0x46, 0x48, 0x4a), 1: (0x3f, 0x40, 0x49),
           "end": (0xff, 0x3c, 0xf5, 0xf2)}
PLACES = {0: ("caller", "callvalue", "calldatasize"), 1: ("calldataload", "iszero"), "end": ("sstore", "mstore")}
# Instructions of the model that no source of ours compiles to, each in a place where it changes what the code does, with the
# reason of the refusal. SDIV, SMOD, SIGNEXTEND, SAR, EXP, MSTORE8. ADDMOD costs more than the instruction in its place, and
# that is found first. Its wrong results are in test_core_instructions.py.
CHANGED = {0x05: ("shr", "condition"), 0x07: ("shr", "condition"), 0x0b: ("shr", "condition"), 0x1d: ("lt", "condition"),
           0x0a: ("eq", "condition"), 0x53: ("mstore", "condition"), 0x08: ("lt", "gas")}


def every(old, new):
    """All changes of one instruction into another, in the place of random ones."""
    return lambda code, places, rng: [(pc, old, new, bytes([OPS[new][0]])) for pc, name, _ in disassemble(code) if name == old and pc in places]


class Mutants(unittest.TestCase):
    def run_with(self, changes, *options, source=SOURCE):
        out = io.StringIO()
        with patch.object(core_mutants, "changes", changes), redirect_stdout(out), \
                patch.object(sys, "argv", ["core_mutants", str(source), "--calls", "2000", *options]):
            code = core_mutants.main()
        rows = out.getvalue().splitlines()
        return code, json.loads(rows[0]), json.loads(rows[-1])

    def test_a_harmless_change_is_equal(self):
        # The flags of different reasons to revert are 0 or 1, and only a zero sum counts as none.
        code, first, last = self.run_with(every("or", "add"))
        self.assertEqual(code, 0)
        self.assertGreaterEqual(last.get("equal", 0), 1)
        # The histories begin with the examples of the report and reach every method.
        self.assertTrue(all(first["successful"].values()), first)

    def test_a_wrong_proof_is_a_hole(self):
        real = core.check

        def credulous(main, others, limit, first, *rest, **more):
            """Builds the original as usual, and accepts every altered package."""
            return None if first else real(main, others, limit, first, *rest, **more)

        for options in (), ("--creation",):
            with self.subTest(options=options), patch.object(core, "check", credulous):
                code, _, last = self.run_with(every("return", "revert"), *options)
                self.assertEqual(code, 1)
                self.assertGreaterEqual(last.get("HOLE", 0), 1)

    def test_a_run_without_answers_fails(self):
        def late(main, others, limit, first, *rest, **more):
            raise TimeoutError("after 1 s")

        def elsewhere(main, others, limit, first, *rest, **more):
            raise core.Rejected("bytes", "the creation code does not install runtime.hex")

        real, stores = core.check, every("sstore", "tstore")
        for fault, word in ((late, "no answer"), (elsewhere, "rejected")):
            with self.subTest(word), patch.object(core, "check", lambda main, others, limit, first, *rest, **more:
                                                  (fault if first else real)(main, others, limit, first, *rest, **more)):
                code, _, last = self.run_with(stores)
                self.assertGreaterEqual(last["mutants"], 1)
                self.assertEqual((code, last.get(word)), (1, last["mutants"]))
        for reasons, faults in (Counter(condition=10, unsupported=8), 0), (Counter(condition=9, unsupported=9), 1), (Counter(condition=17, source=1), 1):
            self.assertEqual(len(core_mutants.little(24, Counter({"no answer": 6}), reasons)), faults, reasons)
        # Nothing to change is no success either.
        self.assertEqual(self.run_with(every("tstore", "sstore"))[0], 1)

    def test_a_library(self):
        real, shared = core.check, ROOT / "tests/core/small/SharedRoot.hence"

        def credulous(main, others, limit, first, *rest, **more):
            return None if first else real(main, others, limit, first, *rest, **more)

        for part in "asks", "answers":
            with self.subTest(part=part), patch.object(core, "check", credulous):
                code, first, last = self.run_with(every("return", "revert"), "--library", part, source=shared)
                self.assertEqual(code, 1)
                self.assertGreaterEqual(last.get("HOLE", 0), 1)
                self.assertTrue(all(first["successful"].values()), first)
        code, _, last = self.run_with(every("return", "revert"), "--library", "answers", source=shared)
        self.assertEqual((code, last.get("rejected")), (0, last["mutants"]))

    def test_one_method(self):
        method = "allocate(uint256,uint256)"
        code, _, last = self.run_with(every("or", "add"), "--only", method)
        self.assertEqual(code, 0)
        self.assertGreaterEqual(last.get("equal", 0), 1)
        # Code with calls is followed in another way than code without.
        code, made, last = self.run_with(every("iszero", "not"), "--callee", str(CALLEES / "Rates.hence"), "--only", "pledge(address,uint256)",
                                         source=CALLEES / "Desk.hence")
        self.assertEqual((code, last.get("rejected")), (0, last["mutants"]))
        # The examples lead there, although nothing was proved.
        self.assertGreaterEqual(made["successful"]["pledge(address,uint256)"], 1)
        self.assertGreaterEqual(last["mutants"], 1)
        # Here nothing is wrong with the paths that are checked, whatever the change is.
        with patch.object(core, "check", side_effect=RuntimeError("the certificate failed for no stated reason\n3 open conditions")):
            code, _, last = self.run_with(every("sstore", "tstore"), "--only", method)
        self.assertEqual(code, 1)
        self.assertGreaterEqual(last.get("HOLE", 0), 1)
        # Any other failure is none of the method.
        with patch.object(core, "check", side_effect=RuntimeError("the certificate failed for no stated reason\nunknown")), \
                self.assertRaises(RuntimeError):
            self.run_with(every("sstore", "tstore"), "--only", method)

    def test_some_paths_of_a_method(self):
        method, stores = "allocate(uint256,uint256)", every("sstore", "tstore")
        code, _, last = self.run_with(stores, "--only", method, "--paths", "success")
        self.assertEqual((code, last.get("rejected")), (0, last["mutants"]))
        self.assertGreaterEqual(last["mutants"], 1)
        # A call that reverts comes to no store, so this change is on no path that is checked. That is no success.
        code, _, last = self.run_with(stores, "--only", method, "--paths", "revert")
        self.assertEqual((code, last["mutants"]), (0, 0))
        code, _, last = self.run_with(lambda image, _, rng: stores(image, {pc for pc, *_ in disassemble(image)}, rng), "--only", method, "--paths", "revert")
        self.assertEqual((code, last.get("not checked")), (0, last["mutants"]))
        self.assertGreaterEqual(last["mutants"], 1)

    def test_only_mutants_that_the_engine_follows(self):
        method = "allocate(uint256,uint256)"

        def both(*args):
            return [*every("sstore", "tstore")(*args), *every("or", "add")(*args), *every("add", "sub")(*args)]

        code, _, last = self.run_with(both, "--only", method, "--supported")
        # A store in another place is no other computation. The rest is proved or rejected by a condition.
        self.assertEqual((code, last["skipped"].get("unsupported", 0)), (0, 0))
        self.assertGreaterEqual(last.get("equal", 0), 1)
        self.assertGreaterEqual(last.get("rejected", 0), 1)
        # The number of mutants is that of the checks and not that of the changes.
        code, _, less = self.run_with(both, "--only", method, "--supported", "--count", "1")
        self.assertEqual((code, less["mutants"]), (0, 1))
        self.assertGreater(last["mutants"], 1)

        def anywhere(image, _, rng):
            return both(image, {pc for pc, *_ in disassemble(image)}, rng)

        # What changes no chosen path does not count at all. With a slot for each field a sum is computed behind the last test.
        with patch.object(core, "build", partial(core.build, apart=True)):
            code, _, last = self.run_with(anywhere, "--only", method, "--paths", "revert", "--supported")
        self.assertEqual(code, 0)
        self.assertGreaterEqual(last["skipped"].get("not checked", 0), 1)
        self.assertNotIn("not checked", last)
        # In a shared slot the sums are part of a word that is computed before it. So a call that reverts comes to a wrong sum and
        # still does the right thing. The calls that succeed do not, and the tool says that somebody has to look.
        code, _, last = self.run_with(anywhere, "--only", method, "--paths", "revert", "--supported")
        self.assertEqual((code, last.get("HOLE", 0)), (1, 0))
        self.assertGreaterEqual(last.get("LOOK", 0), 1)

    def test_a_part_of_the_paths_decides_nothing(self):
        # Every path to the end is proved here, but the ones that revert are not checked.
        method, change = "allocate(uint256,uint256)", every("or", "add")
        for options, word in ((), "equal"), (("--paths", "success"), "equal so far"):
            code, _, last = self.run_with(change, "--only", method, *options)
            self.assertEqual(code, 0)
            self.assertGreaterEqual(last.get(word, 0), 1, last)
            self.assertNotIn("equal" if options else "equal so far", last)

    def test_the_original_passes_the_same_check(self):
        method, real, seen = "allocate(uint256,uint256)", core_mutants.restricted, []

        def noted(*args):
            check = real(*args)

            def one(main, others, before, idle=False):
                if not idle:
                    seen.append((main.runtime, before))
                return check(main, others, before, idle)
            return one

        with patch.object(core_mutants, "restricted", noted), patch.object(core_mutants, "told", lambda exc: "condition, somewhere"):
            code, _, last = self.run_with(every("add", "sub"), "--only", method)
            self.assertEqual((code, last["original"]), (0, "passes"))
            # The control does not leave out the paths that the first mutant has in common with the original.
            runtime = [r for r, before in seen if not before]
            self.assertEqual(len(runtime), 1)
            self.assertTrue(all(before == runtime[0] for r, before in seen if before))
            # With too little effort both are open, and that has to be seen.
            code, _, last = self.run_with(every("add", "sub"), "--only", method, "--effort", "1")
        self.assertEqual((code, last["original"]), (0, "open too, condition, somewhere"))

    def test_a_limit_of_the_block_time(self):
        # The sum is too large only at the end of all block times, so another comparison is wrong only there.
        later, real, times = ROOT / "tests/core/small/Later.hence", core_mutants.execute, []

        def noted(*call, **more):
            times.append(call[5] if len(call) > 5 else 1)
            return real(*call, **more)

        code, _, last = self.run_with(every("gt", "eq"), source=later)
        self.assertEqual((code, last["mutants"], last.get("equal", 0)), (0, 1, 0))
        # A compiler that knows the limit leaves the comparison out. Here only the proof and the calls know it.
        code, _, last = self.run_with(every("gt", "eq"), "--clock", "64", source=later)
        self.assertEqual((code, last["mutants"]), (1, 0))
        lower = core.upgrade.lower
        with patch.object(core.upgrade, "lower", lambda version, was=None, clock=None, **kw: lower(version, was, **kw)):
            with patch.object(core_mutants, "execute", noted):
                code, _, last = self.run_with(every("gt", "eq"), "--clock", "64", source=later)
            self.assertEqual((code, last["mutants"], last.get("equal", 0)), (0, 1, 1))
            # The calls come close to the limit and stay below it.
            self.assertTrue(2**64 - 10**8 <= max(times) < 2**64, max(times))
            code, _, last = self.run_with(every("gt", "lt"), "--clock", "64", source=later)
            self.assertEqual((code, last.get("rejected")), (0, 1))

    def test_a_field_in_the_code(self):
        """The constructor writes the sum of its arguments into the code, and `add` uses it. Each history has its own sum, and a
        mutant has to run with it. The place itself is changed by nobody."""
        source, seen, real = "contract Fee { state rate, n: UInt constructor(a: uint64, b: uint64) { rate = a + b } external add() { n = rate } }", [], core_mutants.changes

        def noted(code, places, rng):
            seen.append((code, places))
            return real(code, places, rng)

        with TemporaryDirectory(prefix="hence-field-") as tmp:
            path = Path(tmp) / "Fee.hence"
            path.write_text(source)
            made = core_mutants.Calls.__init__

            def kept(self, *args):
                made(self, *args)
                seen.append(self)

            with patch.object(core_mutants.Calls, "__init__", kept):
                code, first, last = self.run_with(noted, "--count", "12", source=path)
        calls, (runtime, places) = seen
        self.assertEqual((code, last["mutants"]), (0, 12))
        self.assertTrue(all(first["successful"].values()), first)
        # Every value that `add` has stored is the one in the code of its history, and there are several.
        found = {(result[3][slot], int.from_bytes(fields[0][1], "big")) for name, _, _, result, fields in calls.rows
                 if name == "add()" and result[0] == "returned" for slot in result[3] if type(slot) is int and slot >= 0}
        self.assertGreater(len(found), 1)
        self.assertTrue(all(a == b for a, b in found), found)
        at = {at for *_, fields in calls.rows for at, _ in fields}
        self.assertTrue(at and all(runtime[x - 1] in range(0x60, 0x80) and x - 1 not in places for x in at))
        # A mutant that loses the field differs, and one that is the original does not.
        self.assertIsNone(calls.differ(runtime))
        self.assertIsNotNone(calls.differ(bytes(runtime[:min(at) - 1]) + bytes([0x5b]) * (len(runtime) - min(at) + 1)))

    def test_a_lock_that_stays_closed_is_noticed(self):
        # PUSH1 1, PUSH0, TSTORE, STOP. The next call of the same transaction finds the word.
        closed, nothing = (core_mutants.execute(bytes.fromhex(x), {}, b"", 1, 0) for x in ("60015f5d00", "00"))
        self.assertEqual((closed[0], nothing[0]), ("returned", "returned"))
        self.assertNotEqual(closed, nothing)

    def test_a_callee_asks_the_contract(self):
        # Without an input the contract answers 7, and otherwise with what the callee says, which asks its caller.
        callee = 0x7E000000
        answer = "60205ff3"
        contract = bytes.fromhex("36600c57" + "60075f52" + answer + "5b60205f5f5f63" + f"{callee:08x}" + "5afa50" + answer)
        world = {(callee, core_mutants.CODE): bytes.fromhex("60205f5f5f335afa50" + answer)}
        self.assertEqual(core_mutants.execute(contract, world, b"1", 1, 0)[:2], ("returned", (7).to_bytes(32, "big")))

    def test_a_check_without_an_end(self):
        code, _, last = self.run_with(every("or", "add"), "--seconds", "1")
        self.assertEqual((code, last["no answer"]), (1, last["mutants"]))

    def test_a_record_that_changes_is_noticed(self):
        made = core_mutants.Calls.__init__

        def spoiled(self, *args):
            made(self, *args)
            row = next(r for r in self.rows if r[3][0] == "returned")
            row[3][3][core_mutants.ETHER] += 1

        with patch.object(core_mutants.Calls, "__init__", spoiled), self.assertRaisesRegex(SystemExit, "its own history"):
            self.run_with(every("or", "add"))

    def judge(self):
        """The code of the source and a function that says what the checker finds in other code with the same proof."""
        with TemporaryDirectory(prefix="hence-refused-") as tmp:
            package = Path(tmp) / "package"
            core.build(SOURCE, package, core.BLOCK)
            whole = core.member(SOURCE, package)

        def judge(runtime):
            creation = whole.creation[:whole.hints["creation"]["runtimeOffset"]] + runtime
            try:
                core.check(replace(whole, creation=creation, runtime=runtime), [], core.BLOCK, True)
            except core.Rejected as exc:
                return exc.reason
            return "verified"
        return whole.runtime, judge

    def test_instructions_that_the_model_refuses(self):
        """docs/trust.md lists them. Where the code can come to one, the package is rejected. In a constant such a byte is only data."""
        old, judge = self.judge()
        constants = b"".join(old[pc + 1:pc + 1 + int(name[4:])] for pc, name, _ in disassemble(old) if name.startswith("push"))
        self.assertTrue(set(constants) & {code for codes in REFUSED.values() for code in codes}, "this source does not show it")
        for count, codes in REFUSED.items():
            # The first instruction with as many arguments and one result, or none for SELFDESTRUCT and CALLCODE.
            pc = next(pc for pc, name, _ in disassemble(old) if name in PLACES[count])
            for code in codes:
                with self.subTest(code=hex(code)):
                    self.assertEqual(judge(old[:pc] + bytes([code]) + old[pc + 1:]), "unsupported")

    def test_instructions_that_change_the_code(self):
        """The model has these, so the package is rejected for what they do and not for the instruction."""
        old, judge = self.judge()
        for code, (place, reason) in CHANGED.items():
            pc = next(pc for pc, name, _ in disassemble(old) if name == place)
            with self.subTest(code=hex(code), place=place):
                self.assertEqual(judge(old[:pc] + bytes([code]) + old[pc + 1:]), reason)


if __name__ == "__main__":
    unittest.main()
