#!/usr/bin/env python3
"""Controls of untrusted/core_mutants.py: a harmless change is equal, and a wrong proof is a hole.

    python3 -B scripts/test_core_mutants.py
"""
from contextlib import redirect_stdout
from dataclasses import replace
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
# Cancun instructions outside of the model by the number of their arguments, and instructions of the source in whose
# place they stand. ORIGIN, GASPRICE, COINBASE, NUMBER, PREVRANDAO, GASLIMIT, CHAINID, BASEFEE, BLOBBASEFEE. EXTCODEHASH,
# BLOCKHASH, BLOBHASH. SDIV, SMOD, EXP, SIGNEXTEND, SAR. ADDMOD. MSTORE8, SELFDESTRUCT. EXTCODECOPY, CREATE2, CALLCODE.
REFUSED = {0: (0x32, 0x3a, 0x41, 0x43, 0x44, 0x45, 0x46, 0x48, 0x4a), 1: (0x3f, 0x40, 0x49), 2: (0x05, 0x07, 0x0a, 0x0b, 0x1d), 3: (0x08,),
           "end": (0x53, 0xff, 0x3c, 0xf5, 0xf2)}
PLACES = {0: ("caller", "callvalue", "calldatasize"), 1: ("calldataload", "iszero"), 2: ("shr", "lt", "or"), 3: ("dup3",), "end": ("sstore", "mstore")}


def every(old, new):
    """All changes of one instruction into another, in the place of random ones."""
    return lambda code, places, rng: [(pc, old, new, bytes([OPS[new][0]])) for pc, name, _ in disassemble(code) if name == old and pc in places]


class Mutants(unittest.TestCase):
    def run_with(self, changes, *options):
        out = io.StringIO()
        with patch.object(core_mutants, "changes", changes), redirect_stdout(out), \
                patch.object(sys, "argv", ["core_mutants", str(SOURCE), "--calls", "2000", *options]):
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

        def credulous(main, others, limit, first, *rest):
            """Builds the original as usual, and accepts every altered package."""
            return None if first else real(main, others, limit, first, *rest)

        for options in (), ("--creation",):
            with self.subTest(options=options), patch.object(core, "check", credulous):
                code, _, last = self.run_with(every("return", "revert"), *options)
                self.assertEqual(code, 1)
                self.assertGreaterEqual(last.get("HOLE", 0), 1)

    def test_a_record_that_changes_is_noticed(self):
        made = core_mutants.Calls.__init__

        def spoiled(self, *args):
            made(self, *args)
            row = next(r for r in self.rows if r[3][0] == "returned")
            row[3][3][core_mutants.ETHER] += 1

        with patch.object(core_mutants.Calls, "__init__", spoiled), self.assertRaisesRegex(SystemExit, "its own history"):
            self.run_with(every("or", "add"))

    def test_instructions_that_the_model_refuses(self):
        """docs/trust.md lists them. Where the code can come to one, the package is rejected. In a constant such a byte is only data."""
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
        old = whole.runtime
        constants = b"".join(old[pc + 1:pc + 1 + int(name[4:])] for pc, name, _ in disassemble(old) if name.startswith("push"))
        self.assertTrue(set(constants) & {code for codes in REFUSED.values() for code in codes}, "this source does not show it")
        for count, codes in REFUSED.items():
            # The first instruction with as many arguments and one result, or none for MSTORE8, CALLCODE and SELFDESTRUCT.
            pc = next(pc for pc, name, _ in disassemble(old) if name in PLACES[count])
            for code in codes:
                with self.subTest(code=hex(code)):
                    self.assertEqual(judge(old[:pc] + bytes([code]) + old[pc + 1:]), "unsupported")


if __name__ == "__main__":
    unittest.main()
