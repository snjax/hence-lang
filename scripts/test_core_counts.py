#!/usr/bin/env python3
"""Test programs that count must fail when they compare too little. Each gets one planted loss here.

    python3 -B scripts/test_core_counts.py

test_core_mutants.py and test_core_corpus.py do the same for their programs.
"""
from contextlib import redirect_stdout
import io
from pathlib import Path
import random
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / p) for p in ("untrusted", "scripts", "tests/core/machine", "tests/core/spec")] + [str(ROOT)]
import test_core_random
import test_model
import test_pools
from backend.core import chain, codegen


def printed(run, *args):
    out = io.StringIO()
    with redirect_stdout(out):
        code = run(*args)
    return code, out.getvalue()


class Model(unittest.TestCase):
    def test_a_model_that_refuses_everything(self):
        with patch.object(test_model, "model", lambda cases, others: [dict(exit="unsupported") for _ in cases]), \
                patch.object(sys, "argv", ["test_model.py", "--cases", "20"]):
            code, text = printed(test_model.main)
        self.assertTrue(code)
        self.assertIn("20 of 20", text)

    def test_one_opcode(self):
        ends = ["returned"] * 9 + ["unsupported"]
        for accepted, count in (test_model.INSIDE, 0), (test_model.INSIDE - {0x09}, 1), (test_model.INSIDE | {0x0a}, 1):
            self.assertEqual(len(printed(test_model.little, ends, accepted)[0]), count)


class Random(unittest.TestCase):
    def run_with(self, gas=None, call=None):
        real, calls = codegen.compile, chain.Pair.call

        def altered(*args, **kwargs):
            out = real(*args, **kwargs)
            for m in out.hints["methods"]:
                m["gas"]["max"] = gas(m["gas"]["max"])
            return out

        with patch.object(codegen, "compile", altered if gas else real), patch.object(chain.Pair, "call", call or calls):
            return printed(test_core_random.main, ["--seconds", "6"])

    def test_unaltered(self):
        code, text = self.run_with()
        self.assertFalse(code, text)

    def test_no_promise(self):
        code, text = self.run_with(gas=lambda n: None)
        self.assertTrue(code)
        self.assertIn("promises no gas", text)

    def test_ten_times_the_gas(self):
        code, text = self.run_with(gas=lambda n: 10 * n)
        self.assertTrue(code)
        self.assertIn("gas that the compiler promises", text)

    def test_every_call_reverts(self):
        real = chain.Pair.call
        code, text = self.run_with(call=lambda self, sender, to, data, value=0: real(self, sender, to, b"\xff" * 4, value))
        self.assertTrue(code)
        self.assertIn("calls succeed", text)


class Pools(unittest.TestCase):
    def test_a_specification_that_refuses(self):
        # The first deposit of a pool and the withdrawals at its end are no question, so a refusal ends the program already.
        real = test_pools.World.call
        for part, steps, names in (test_pools.three_pool, 160, ("exchange", "remove_liquidity_one_coin", "remove_liquidity_imbalance")), \
                (test_pools.uniswap, 320, ("ethToTokenSwapInput", "removeLiquidity", "tokenToTokenSwapOutput")):
            printed(part, steps, random.Random(1))
            for name in names:
                def call(self, caller, at, method, *args, name=name, **kwargs):
                    if method == name:
                        raise test_pools.Revert("planted")
                    return real(self, caller, at, method, *args, **kwargs)

                with self.subTest(name), patch.object(test_pools.World, "call", call), \
                        self.assertRaisesRegex(AssertionError, "too few succeed|refuses what the historical pool allowed"):
                    printed(part, steps, random.Random(1))


if __name__ == "__main__":
    unittest.main(warnings="ignore")
