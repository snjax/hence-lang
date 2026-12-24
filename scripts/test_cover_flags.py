"""Check coverage policy and protocol dispatch without a Lean build."""
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

import hence_alpha as hence
import journal_budget
import protocol_package as package
from test_hence_replay import MARKET, POOL, SOURCE, THREE

TRUST = {"policy": "native", "sourceProofSHA256": "ab" * 32}
COVER = dict(required=1, covered=1, missing=[],
             targets=[dict(address="0x" + "10" * 20, direct=["0x12345678"], nested=[])])
CONFIG = (3, 8, ("(delta - 1)",), (1, 2, 3, 4, 5, 6))


class CoverFlags(unittest.TestCase):
    def test_reserve_diagnostics(self):
        journal_budget.diagnose("another failure")
        valid = "HENCE_RESERVE [58,40960,999,1000]"
        payer = f"0x{40960:040x}"
        with self.assertRaisesRegex(ValueError, f"short by 1 wei for {payer} at request index 58"):
            journal_budget.diagnose(valid)
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            journal_budget.diagnose(valid + "\n" + valid)
        for gap in ([], [0, -1, 0, 1], [0, 2**160, 0, 1], [0, 1, False, 1], [0, 1, 1, 1]):
            with self.subTest(gap=gap), self.assertRaisesRegex(ValueError, "invalid"):
                journal_budget.diagnose("HENCE_RESERVE " + json.dumps(gap))

    def setUp(self):
        self.enterContext(patch("lake_build.build", side_effect=AssertionError("unexpected Lean build")))
        self.work = Path(self.enterContext(TemporaryDirectory()))
        self.out = self.work / "package"

    def cli(self, *args, reject=None):
        err, out = StringIO(), StringIO()
        with (patch.object(sys, "argv", ["hence", *map(str, args)]),
              redirect_stderr(err), redirect_stdout(out)):
            if reject is None:
                hence.main()
            else:
                with self.assertRaises(SystemExit) as ex:
                    hence.main()
                self.assertNotEqual(ex.exception.code, 0)
                self.assertIn(reject, err.getvalue())
        return out.getvalue()

    def test_dispatch(self):
        for engine in ("market", "three-pool-linked"):
            with patch.object(package, "perform") as invoke:
                self.cli("build", "source", "package", "--engine", engine, "--trust", "native",
                         "--replay", "trace", "--cover")
            self.assertIs(invoke.call_args.args[0].cover, True)

    def test_policy(self):
        for command in ("build", "verify"):
            args = (command, SOURCE, self.out, "--engine")
            for engine in ("market", "three-pool-linked"):
                profile = (*args, engine, "--trust", "native")
                self.cli(*profile, "--paths", "paths.json", reject="--paths requires")
                self.cli(*profile, "--cover", "--qualify", reject="--qualify requires")
                for trust in ((), ("--trust", "z3")):
                    self.cli(*args, engine, "--cover", "--replay", MARKET, *trust,
                             reject="requires --trust native")
            for engine in ("market-slices", "market-factory", "three-pool", "fixed"):
                self.cli(*args, engine, "--cover", reject="--cover requires")
            self.cli(*args, "market", "--trust", "native", "--cover",
                     reject="--cover requires --trust native --replay")
            self.cli(*args, "market", "--cover", "--requests", "file", reject="--requests requires --replay")
            self.cli(*args, "market", "--cover", "--gas", reject="--gas requires")
            self.cli(*args, "three-pool-linked", "--trust", "native", "--cover",
                     reject="--cover requires --replay DIR or --requests")
            self.cli(*args, "three-pool-linked", "--cover", "--replay", POOL, "--compare",
                     reject="--compare requires")
        self.assertFalse(self.out.exists())

    def test_auto_paths(self):
        with patch.object(hence, "perform") as invoke:
            self.cli("build", package.ROOT / "examples/auto/LoanBook.hence", self.out,
                     "--engine", "auto", "--qualify", "--paths", "paths.json")
        args = invoke.call_args.args[0]
        self.assertEqual(args.cover, Path("paths.json"))
        self.assertTrue(args.gas)

    def test_market(self):
        calls = SOURCE / "Exchange.requests.json"
        args = (SOURCE, self.out, "--engine", "market", "--trust", "native", "--replay", MARKET)
        with (patch("market_fee.operands", return_value=((997, 1000, 0, 10**9, 0, 0, 0),) * 2),
              patch("verify_market.emit", return_value={"runtime.hex": b"test"}),
              patch("verify_market.load", return_value={"runtime.hex": b"test"}),
              patch("verify_market_history.certify") as cert):
            cert.return_value = (b"[]", {}, TRUST)
            self.cli("build", *args, "--cover", reject="Missing or incomplete protocol coverage")
            self.assertFalse(self.out.exists())
            cert.return_value = (b"[]", {"coverage": COVER}, TRUST)
            raw = self.cli("build", *args, "--requests", calls, "--compare", "--cover")
            opts = cert.call_args.kwargs
            self.assertTrue(opts["cover"] and opts["compare"] and opts["model"])
            self.assertNotEqual(opts["requests"], calls)
            self.assertEqual(opts["requests"].name, "requests.json")
            report = json.loads(raw.splitlines()[-1])
            self.assertEqual(report["coverage"], COVER)
            self.assertNotIn("coverage", report["replay"])
            cert.return_value = (b"[]", {}, TRUST)
            report = json.loads(self.cli("verify", *args).splitlines()[-1])
            self.assertNotIn("coverage", report)
            self.assertFalse(cert.call_args.kwargs["cover"])

    def test_three_pool(self):
        calls = self.work / "scenario.json"
        calls.write_text('{"deployments": [], "requests": []}')
        args = (THREE, self.out, "--engine", "three-pool-linked", "--trust", "native")
        history = SimpleNamespace()
        with (patch("verify_three_pool.parse_config", return_value=CONFIG),
              patch("verify_three_pool.scenario", return_value=(history, [])) as scenario,
              patch("verify_three_pool.prepare", return_value={"runtime.hex": b"test"}),
              patch("verify_three_pool.check_manifest"), patch("verify_three_pool.build_replay"),
              patch("verify_three_pool.replay", return_value=(b"[]", TRUST)) as replay,
              patch("verify_three_pool.replay_report", return_value={})):
            self.cli("build", *args, "--cover", "--requests", calls, reject="Missing or incomplete protocol coverage")
            self.assertFalse(self.out.exists())
            history.coverage = COVER
            raw = self.cli("build", *args, "--cover", "--requests", calls)
            self.assertIsNone(scenario.call_args.args[0])
            self.assertEqual(scenario.call_args.args[1].name, "requests.json")
            self.assertTrue(replay.call_args.kwargs["cover"])
            report = json.loads(raw.splitlines()[-1])
            self.assertEqual(report["coverage"], COVER)
            self.assertIn("scenario", report)
            report = json.loads(self.cli("verify", *args, "--cover", "--replay", POOL).splitlines()[-1])
            self.assertIn("replay", report)
            self.assertEqual(report["coverage"], COVER)
            report = json.loads(self.cli("verify", *args, "--replay", POOL).splitlines()[-1])
            self.assertNotIn("coverage", report)
            self.assertFalse(replay.call_args.kwargs["cover"])

    def test_specialization(self):
        run = Mock()
        calls = self.work / "requests.json"
        (self.work / "ThreePool.hence").write_bytes(b"modified")

        def config(raw):
            return (4, *CONFIG[1:]) if raw == b"modified" else CONFIG

        with (patch("pool_workspace.isolated") as isolated,
              patch("market_fee.operands", return_value=((990, 1000, 0, 10**9, 0, 0, 0), (997, 1000, 0, 10**9, 0, 0, 0))),
              patch("verify_three_pool.parse_config", side_effect=config)):
            isolated.return_value.__enter__.return_value = self.work, run
            for engine, trace, flag in (("market", MARKET, "--compare"), ("three-pool-linked", POOL, "--gas")):
                model = engine == "market"
                source = SOURCE if model else self.work
                payload = (dict(scope="Market.ModelDelivery", swapFee=dict(net=990, scale=1000), trust=TRUST,
                                initialPayment=dict(comparison=">=", amount=10**9, effectiveMinimum=10**9),
                                tokenSaleBounds=dict(minEth=">=", maxTokens="<="), ethInputPayout=">=")
                           if model else dict(scope="ThreePool.Linked", trust=TRUST))
                options = dict(model=model, trace=trace, compare=model, gas=not model, requests=calls)
                run.return_value = json.dumps(payload)
                with self.assertRaisesRegex(ValueError, "Missing or incomplete protocol coverage"):
                    package.replay(engine, source, self.out, True, cover=True, **options)
                package.replay(engine, source, self.out, True, **options)
                self.assertNotIn("--cover", run.call_args.args)
                run.return_value = json.dumps(dict(**payload, coverage=COVER))
                report = package.replay(engine, source, self.out, True, cover=True, **options)
                self.assertEqual(report["coverage"], COVER)
                argv = run.call_args.args
                self.assertIn("--cover", argv)
                self.assertIn(flag, argv)
                self.assertEqual(argv[argv.index("--requests") + 1], calls)
                self.assertEqual(argv[argv.index("--replay") + 1], trace)

    def test_factory_specialization(self):
        run = Mock()
        calls = self.work / "requests.json"
        base = "Market.ModelDelivery+AtomicFactory.AllCreates+FactoryHistory.Supports"
        selected = base + "+FactoryHistory.Selected"
        payload = dict(swapFee=dict(net=990, scale=1000), trust=TRUST, tokenSaleBounds=dict(minEth=">=", maxTokens="<="), ethInputPayout=">=",
                       initialPayment=dict(comparison=">=", amount=10**9, effectiveMinimum=10**9))

        def build(**opts):
            return package.replay("market-factory", SOURCE, self.out, True, **opts)

        with (patch("pool_workspace.isolated") as isolated,
              patch("market_fee.operands", return_value=((990, 1000, 0, 10**9, 0, 0, 0), (997, 1000, 0, 10**9, 0, 0, 0))) as fee):
            isolated.return_value.__enter__.return_value = self.work, run
            run.return_value = json.dumps(dict(**payload, scope=base))
            build(history=b"{}")
            self.assertIn("Factory.hence", fee.call_args.args[0])
            self.assertTrue(fee.call_args.kwargs["model"])
            self.assertEqual(isolated.call_args.args[0], "market")
            argv = run.call_args.args
            self.assertEqual(argv[argv.index("--engine") + 1], "market-factory")
            self.assertEqual(argv[argv.index("--history") + 1].read_bytes(), b"{}")
            with self.assertRaisesRegex(ValueError, "Unexpected specialized verifier result"):
                build(requests=calls)
            run.return_value = json.dumps(dict(**payload, scope=selected))
            build(requests=calls)
            self.assertNotIn("--cover", run.call_args.args)
            with self.assertRaisesRegex(ValueError, "Unexpected specialized verifier result"):
                build(requests=calls, cover=True)
            covered = dict(**payload, scope=selected + "+FactoryHistory.Covered")
            run.return_value = json.dumps(covered)
            with self.assertRaisesRegex(ValueError, "Missing or incomplete protocol coverage"):
                build(requests=calls, cover=True)
            run.return_value = json.dumps(dict(**covered, coverage=COVER))
            self.assertEqual(build(requests=calls, cover=True)["coverage"], COVER)
            argv = run.call_args.args
            self.assertIn("--cover", argv)
            self.assertEqual(argv[argv.index("--requests") + 1], calls)

    def test_incomplete(self):
        for changes in (dict(required=0, covered=0), dict(covered=True), dict(required=2),
                        dict(missing=["selector"]), dict(targets=[])):
            with self.assertRaisesRegex(ValueError, "Missing or incomplete"):
                package.require_coverage(COVER | changes)


if __name__ == "__main__":
    unittest.main()
