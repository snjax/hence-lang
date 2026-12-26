#!/usr/bin/env python3
"""Test programs that count must fail when they compare too little. Each gets one planted loss here.

    python3 -B scripts/test_core_counts.py

test_core_mutants.py and test_core_corpus.py do the same for their programs.
"""
from contextlib import redirect_stdout
from copy import deepcopy
import io
import json
from pathlib import Path
import random
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / p) for p in ("untrusted", "scripts", "tests/core/machine", "tests/core/spec")] + [str(ROOT)]
import core_prices
import core_small
import test_core_callees
import test_core_malicious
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
        for accepted, count in (test_model.INSIDE, 0), (test_model.INSIDE - {0x09}, 1), (test_model.INSIDE | {0xff}, 1):       # MULMOD, SELFDESTRUCT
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
            # A number of programs and not a time: on a busy machine the first four alone would hide ten times the gas.
            return printed(test_core_random.main, ["--programs", "8"])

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


class Small(unittest.TestCase):
    SOURCE = ROOT / "tests/core/small/Enter.hence"

    def run_with(self, change=lambda report: None):
        real = core_small.outcome

        def outcome(*args):
            report = deepcopy(real(*args))
            change(report)
            return report

        with patch.object(core_small, "outcome", outcome), patch.object(core_small, "sources", lambda folder: {self.SOURCE: ("VERIFIED", None)}), \
                patch.object(sys, "argv", ["core_small.py"]), self.assertRaises(SystemExit) as end:
            out = io.StringIO()
            with redirect_stdout(out):
                core_small.main()
        return end.exception.code, out.getvalue()

    def test_a_reason_that_was_excluded(self):
        self.assertEqual(self.run_with()[0], 0)
        row = dict(kind="underflow", condition="planted", line=1, undecided=True, backwards=False)
        code, _ = self.run_with(lambda report: report["methods"][0]["reverts"].append(row))
        self.assertIn("planted", code)

    def test_what_is_stored(self):
        name = "tests/core/small/Enter.hence"
        with patch.dict(core_small.listed, {name: ["a", "b"]}, clear=True):
            for known, lost, new in ({name: ["a", "b"]}, False, False), ({name: ["a"]}, True, False), ({name: ["a", "b", "c"]}, False, True), \
                    ({name: ["a", "c"]}, True, True), ({}, True, False):
                self.assertEqual([bool(x) for x in core_small.unexpected(name, known)], [lost, new], known)
        with patch.dict(core_small.listed, {".work/few/Caps.hence": ["a"]}, clear=True):
            self.assertEqual(core_small.unexpected(".work/few/Caps.hence", {}), (None, None))
        # Every verified source has an entry, or calls that show its reasons.
        stored = json.loads((ROOT / "tests/core/listed.json").read_text()).keys() | core_small.core_reasons.stored().keys()
        for folder in "small", "formulas":
            for path, (mark, _) in core_small.sources(ROOT / "tests/core" / folder).items():
                if mark == "VERIFIED":
                    self.assertIn(str(path.relative_to(ROOT)), stored)


class Refused(unittest.TestCase):
    """A package that is refused for another fault says nothing about the one that was planted. Nothing is proved here."""

    def test_an_attack_that_does_not_fit_any_more(self):
        stored = test_core_malicious.stored()
        names = {(name, a.name) for name, attacks in test_core_malicious.SETS.items() for a in attacks if not a.harmless}
        self.assertEqual(stored.keys(), names)
        dull = next(a.name for a in test_core_malicious.SETS["Desk"] if stored.get(("Desk", a.name)) == "condition")
        for reason, wrong in ("condition", 0), ("unsupported", 1):
            def tried(source, honest, callees, attack, folder):
                if attack.harmless:
                    return None, []
                return reason if attack.name == dull else stored["Desk", attack.name], [dict(method="f()", path="success 2.1", goal="")]
            with patch.object(test_core_malicious, "package", lambda *_: (None, None, [])), patch.object(test_core_malicious, "tried", tried), \
                    patch.object(sys, "argv", ["test_core_malicious.py", "Desk"]):
                code, text = printed(test_core_malicious.main)
            self.assertEqual((code, f" {wrong} wrong" in text), (bool(wrong), True), text)


class Prices(unittest.TestCase):
    SOURCE = "examples/auto/Allocation.hence"

    def test_a_dearer_method(self):
        stored = json.loads(core_prices.STORE.read_text())
        self.assertEqual(stored.keys(), {*core_prices.milestones()})
        method = "allocate(uint256,uint256)"
        for factor, code, word in (1, False, "0 faults"), (.9, True, "DEARER"), (1.1, False, "cheaper"):
            with self.subTest(factor), TemporaryDirectory() as tmp:
                store = Path(tmp) / "prices.json"
                store.write_text(json.dumps({self.SOURCE: stored[self.SOURCE] | {method: int(factor * stored[self.SOURCE][method])}}))
                with patch.object(core_prices, "STORE", store):
                    got, text = printed(core_prices.main, ["--jobs", "2", self.SOURCE])
                self.assertEqual(got, code, text)
                self.assertIn(word, text)

    def test_a_promise_that_is_gone(self):
        for now, before, faults in (dict(f=None), dict(f=9), 1), (dict(f=9), dict(f=None), 0), (dict(f=9), None, 1), (dict(f=9), {}, 1), ({}, dict(f=9), 1):
            self.assertEqual(len(core_prices.compare("S", now, before)[0]), faults, (now, before))


if __name__ == "__main__":
    unittest.main(warnings="ignore")
