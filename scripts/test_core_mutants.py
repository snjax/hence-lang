#!/usr/bin/env python3
"""Controls of untrusted/core_mutants.py: a harmless change is equal, and a wrong proof is a hole.

    python3 -B scripts/test_core_mutants.py
"""
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "untrusted"), str(ROOT / "scripts"), str(ROOT)]
import core
import core_mutants
from backend.core.evm import OPS, disassemble

SOURCE = ROOT / "examples/auto/Allocation.hence"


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


if __name__ == "__main__":
    unittest.main()
