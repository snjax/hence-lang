#!/usr/bin/env python3
"""Controls of scripts/test_core_examples.py: if its comparison leaves something out, an altered image goes unnoticed and the
command says so. If one of its processes dies, the run ends with the names of what it did and of what nobody has begun.

    python3 -B untrusted/test_core_altered.py
"""
import os
from pathlib import Path
from random import Random
import signal
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "scripts"), str(ROOT / "untrusted")]
import core
import core_altered
import core_mutants
import test_core_examples as examples
from backend.core import chain


def work(item, kill):
    if item == kill:
        os.kill(os.getpid(), signal.SIGKILL)
    return -item


class Controls(unittest.TestCase):
    def test_packed_table(self):
        """Read and write the two widths in one word, even when the keys arrive out of order."""
        hints = {"families": [{"class": "scalar", "name": "held", "slot": 7, "fields": [
            {"name": "held.@1", "offset": 0, "bits": 64, "shift": 128},
            {"name": "held.@0", "offset": 0, "bits": 128, "shift": 0},
            {"name": "held.@2", "offset": 0, "bits": 64, "shift": 192}]}], "places": {}, "transient": []}
        field = {"group": "held", "keys": [["index", 3]], "name": "held", "value": "uint"}
        spec = examples.placed({"name": "Probe", "tables": [field], "methods": [], "invariants": []}, hints)
        world = examples.Expected(1, {})
        world.at[1] = table = examples.Contract(spec)
        a, b, c = 10**30, 10**18, 1
        table.state = {("held", (i,)): v for i, v in enumerate((a, b, c))}
        packed = {7: a | b << 128 | c << 192}
        self.assertEqual(world.storage(1), packed)
        solution = examples.Solution(spec, packed)
        self.assertEqual({key: solution[key] for key in table.state}, table.state)

    def test_blind(self):
        core.tactics("compiled")
        report, parts = examples.searched(ROOT / "examples/fixed/Token.hence", [])
        right = examples.Chain.differences
        for kind in None, "calls", "events", "storage":
            def differences(chain, receipt, said):
                return [x for x in right(chain, receipt, said) if not x.startswith(f"{kind} ")]
            with self.subTest(kind), chain.anvil() as node, patch.object(examples.Chain, "differences", differences):
                altered, blind, *_ = examples.noticed(node, report, parts[0], None, parts)
                self.assertGreater(altered, 0)
                self.assertEqual(bool(blind), kind is not None, blind)

    def test_endless(self):
        """Code that does not end may be only slower, so nobody says that it alters nothing."""
        core.tactics("compiled")
        report, parts = examples.searched(ROOT / "examples/fixed/Token.hence", [])
        first = parts[0]
        altered = core_altered.Altered(report, first)
        loop = bytes.fromhex("5b5f56").ljust(len(first.runtime), b"\0")      # JUMPDEST PUSH0 JUMP
        goal = next(g for g in altered.stories if g != "constructor")
        self.assertIsNone(altered.alters(goal, first.creation.replace(first.runtime, loop), loop))
        self.assertEqual(altered.alters(goal, first.creation, first.runtime), set())
        with patch.object(altered, "alters", lambda *_: None):
            found, unseen, endless = altered.changes(6)
        self.assertEqual((found, unseen), ([], 0))
        self.assertGreater(endless, 0)

    def test_modular_arithmetic(self):
        # Use (2^256 - 1, 2, 7). Truncating before the remainder changes both answers.
        top = 2**256 - 1
        for op, value, other in [(8, top + 2, 9), (9, top * 2, 8)]:
            for modulus in (7, 0):
                args = bytes([0x60, modulus, 0x60, 2, 0x7f]) + top.to_bytes(32, "big")
                code = args + bytes([op]) + bytes.fromhex("5f5260205ff3")
                status, data, *_ = core_mutants.execute(code, {}, b"", 1, 0)
                self.assertEqual(status, "returned")
                self.assertEqual(data, (value % modulus if modulus else 0).to_bytes(32, "big"))
                changes = core_mutants.changes(code, {len(args)}, Random(1))
                self.assertEqual([patch for *_, patch in changes], [bytes([other])])

    def test_long_hash(self):
        """The limit of the interpreter counts work. A hash of 64 KB in each round of a loop would take hours otherwise, and a
        hash of more memory than a call can pay for fails."""
        run = lambda code: core_mutants.execute(bytes.fromhex(code), {}, b"", 1, 0)[0]
        self.assertEqual(run("5b620100005f20505f56"), "unfinished")     # JUMPDEST, KECCAK256(0, 2^16), POP, JUMP to the start
        self.assertEqual(run("7f" + "ff" * 32 + "5f2000"), "failed")
        self.assertEqual(run("60405f2000"), "returned")

    def test_dead_worker(self):
        self.assertEqual(sorted(examples.spread(3, range(1, 8), work, None)), [(n, -n) for n in range(1, 8)])
        done = []
        with self.assertRaisesRegex(SystemExit, r"^A worker died at 3 \(exit code -9\)\. Not begun: 4, 5$"):
            for row in examples.spread(1, range(1, 6), work, 3):
                done.append(row)
        self.assertEqual(done, [(1, -1), (2, -2)])


if __name__ == "__main__":
    unittest.main(warnings="ignore")
