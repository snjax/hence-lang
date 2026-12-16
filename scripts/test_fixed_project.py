"""Exercise the manifest path and optionally replay the complete joint certificate."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

import fixed_project as project

ROOT = project.views.fixed.ROOT
EXAMPLES = ROOT / "examples/fixed"
MARKET = EXAMPLES / "Market.json"
CHECKS = EXAMPLES / "MarketChecks.json"
GUIDED = EXAMPLES / "MarketGuided.json"
POOL = EXAMPLES / "Pool.json"


class TestProject(unittest.TestCase):
    def test_history(self):
        plan = project.read(GUIDED)
        observed = plan.history
        self.assertTrue(plan.guided)
        self.assertEqual(list(map(len, observed.requests)), [41, 130])
        self.assertEqual((observed.rows, observed.nested), (63, 112))
        self.assertEqual(observed.counts, dict(coinX=60, coinY=51, shares=19, market=41))
        forecasts = {}
        result = project.generation_options(plan, 1, forecasts)["workload"]({})
        self.assertEqual(result, forecasts[1])
        self.assertEqual(sum(result["call_weights"].values()), 130)
        self.assertEqual(result["expected_calls"], 43)
        rows = [(0, 0, bytes.fromhex(data)) for data in
                ("ab", "", "a9059cbb", "a9059cbb" + "00"*64, "23b872dd" + "00"*95 + "01")]
        methods = dict(transfer=(0xa9059cbb, 2, False), transferFrom=(0x23b872dd, 3, False))
        self.assertEqual(project.fixed_project_history.forecast(rows, 2, methods), dict(
            expected_calls=3, zero_transfer_percent=50,
            call_weights={"0xab000000": 1, "0x00000000": 1, "transfer": 2, "transferFrom": 1}))

    def test_history_bad_inputs(self):
        spec = json.loads(GUIDED.read_bytes())
        for name in ("client", "rules", "providers", "peerScope"):
            spec[name] = str(EXAMPLES / spec[name])
        source = EXAMPLES / spec["history"]["file"]
        rows = list(map(json.loads, source.read_bytes().splitlines()))
        child = next(row["children"][0] for row in rows if row["children"])
        with TemporaryDirectory() as tmp:
            path, log = Path(tmp) / "project.json", Path(tmp) / "calls.jsonl"
            spec["history"]["file"] = str(log)
            path.write_text(json.dumps(spec))
            for item, key, bad in ((rows[0], "ok", False), (rows[1], "to", rows[0]["to"]),
                                   (rows[2], "index", 4), (child, "from", rows[0]["from"]),
                                   (child, "type", "DELEGATECALL"), (child, "children", [{}]),
                                   (child, "value", True), (child, "input", "0xf")):
                old = item.get(key)
                item[key] = bad
                log.write_text("\n".join(map(json.dumps, rows)))
                with self.assertRaises(ValueError):
                    project.read(path)
                if old is None:
                    del item[key]
                else:
                    item[key] = old
            log.write_bytes(source.read_bytes())
            self.assertTrue(project.read(path).guided)
            spec["optimization"]["client"]["expectedCalls"] = 1
            path.write_text(json.dumps(spec))
            with self.assertRaisesRegex(ValueError, "conflicts"):
                project.read(path)

    def test_roles(self):
        plan = project.read(MARKET)
        self.assertEqual(plan.roles, dict.fromkeys(["coinX", "coinY", "shares"], "provider1"))
        self.assertEqual(plan.paths, [EXAMPLES / "LiquidityMarket.lean", EXAMPLES / "Token.lean"])
        self.assertIsNone(plan.requests)
        self.assertEqual(len(plan.peer_requests), 8)
        self.assertTrue(project.read(POOL).requests)

    def test_named(self):
        spec = {"client": "LiquidityMarket.lean", "rules": str(EXAMPLES / "LiquidityMarket.peers.rules"),
                "providers": {"shares": "Token.lean", "coinY": "Credits.lean", "coinX": "Token.lean"}}
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "local.json"
            path.write_text(json.dumps(spec))
            self.assertEqual(project.read(path).indices, [1, 2, 1])
            for invalid in ({"trust": "native"}, {"providers": {"coinX": "Token.lean"}},
                            {"client": 1}, {"peerScope": None}):
                path.write_text(json.dumps(spec | invalid))
                with self.assertRaises(ValueError):
                    project.read(path)
            path.write_text('{"client": 1, "client": 2}')
            with self.assertRaisesRegex(ValueError, "Duplicate JSON key"):
                project.read(path)

    def test_existing_output(self):
        with TemporaryDirectory() as tmp:
            with self.assertRaises(FileExistsError):
                project.run("build", MARKET, Path(tmp), "native")
            with self.assertRaises(ValueError):
                project.run("verify", MARKET, Path(tmp) / "missing", "native")

    def test_optimization(self):
        self.assertTrue(project.read(EXAMPLES / "MarketShared.json").profiles["client"]["share_payments"])
        plan = project.read(EXAMPLES / "MarketProfiled.json")
        self.assertFalse(plan.profiles["providers"]["guarded"])
        self.assertEqual(sum(plan.profiles["providers"]["call_weights"].values()), 47)
        pairs = project.profiles({"providers": {"compactPairs": True}})
        self.assertTrue(pairs["providers"]["compact_pairs"])
        for bad in ({"client": {"directEntry": True}}, {"client": {"expectedCalls": False}},
                    {"providers": {"compactPairs": 1}}, {"client": {"compactPairs": True}},
                    {"providers": {"callWeights": {"ignored": -1}}},
                    {"providers": {"zeroTransferPercent": 5}},
                    {"providers": {"directEntry": 1}}, {"client": {"sharePayments": 1}},
                    {"providers": {"sharePayments": True}}, {"trust": "z3"}):
            with self.assertRaises(ValueError):
                project.profiles(bad)

    def test_checks(self):
        plan = project.read(CHECKS)
        self.assertEqual(set(plan.checks), {"owners", "four-keys"})
        self.assertEqual(len(plan.checks["four-keys"]["peer_requests"]), 6)
        self.assertEqual(plan.checks["owners"]["rules"], plan.rules)
        self.assertEqual(project.obligations(**plan.checks["owners"])["peerAllowances"],
                         json.loads((EXAMPLES / "Market.allowances.json").read_bytes())["allowances"])
        spec = {k: str(EXAMPLES / v) for k, v in json.loads(MARKET.read_bytes()).items()}
        override = {"peerScope": str(EXAMPLES / "Market.allowances.json")}
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "test.json"
            for bad in ({}, [], {"../x": override}, {"empty": {}}, {"other": {"optimization": {}}},
                        {"duplicate": {"rules": spec["rules"]}}, {"a": override, "b": override}):
                path.write_text(json.dumps(spec | {"checks": bad}))
                with self.assertRaises(ValueError):
                    project.read(path)


def reject_short_scope(tmp):
    spec = json.loads(GUIDED.read_bytes())
    for field in ("client", "providers", "rules"):
        spec[field] = str(EXAMPLES / spec[field])
    spec["history"]["file"] = str(EXAMPLES / spec["history"]["file"])
    spec["peerScope"] = str(EXAMPLES / "LiquidityToken.scope.json")
    source, out = tmp / "missing.json", tmp / "bad"
    source.write_text(json.dumps(spec))
    result = subprocess.run([sys.executable, "-B", "scripts/fem.py", "build", source, out,
                             "--engine", "project", "--trust", "native"], cwd=ROOT,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if not result.returncode or out.exists() or "history exceeds allowance scope" not in result.stdout:
        raise AssertionError(result.stdout[-2000:])
    print("Lean rejected the incomplete allowance scope and published no project.")


def replay(package, tmp, anvil, source):
    def run(name, *params):
        subprocess.run([sys.executable, "-B", "scripts/" + name + ".py", *params], cwd=ROOT, check=True)

    if package is None:
        package = tmp / "original"
        run("fem", "build", source, package, "--engine", "project", "--trust", "native")
    run("fem", "verify", source, package, "--engine", "project", "--trust", "native")
    manifest = json.loads((package / "project.json").read_bytes())
    assert manifest["roles"] == project.read(MARKET).roles
    assert set(manifest["images"]) == {"client", "provider1"}
    cert = (package / "Linked.lean").read_bytes()
    audit = json.loads((package / "Linked.lean.trust.json").read_bytes())
    assert audit["theorem"] == "FormalEVM.Request.delivered"
    assert audit["sourceProofSHA256"] == sha256(cert).hexdigest()
    assert {a["provider"] for a in audit["additional"]} == {"native_decide"}
    assert b"Batch.Asset.MixedCheckedStock " in cert
    assert cert.count(b"Batch.Asset.MixedTripleHistory ") == 3
    assert cert.count(b"Batch.Asset.MixedHistory ") == 2
    if source == GUIDED:
        history = manifest["history"]
        assert history["nested"] == 112 and history["transactions"] == 63
        assert b"Batch.PairScope.Contains " in cert and b"theorem observedScope1" in cert
        assert history["forecasts"]["provider1"]["expected_calls"] == 43
        assert sum(history["forecasts"]["provider1"]["call_weights"].values()) == 130
    if source == CHECKS:
        assert manifest["checks"]["four-keys"]["peerScopeRequests"] == 6
        assert len(manifest["checks"]["owners"]["peerAllowances"]) == 5
        for name in ("owners", "four-keys"):
            path = package / "checks" / (name + ".lean")
            report = json.loads(path.with_suffix(".lean.trust.json").read_bytes())
            assert report["sourceProofSHA256"] == sha256(path.read_bytes()).hexdigest()
            assert report["theorem"] == audit["theorem"]
            assert (b"theorem scopeKeys1" in path.read_bytes()) == (name == "owners")
    candidate = tmp / "copy"
    shutil.copytree(package, candidate)
    for file in sorted(package.rglob("*")):
        if file.is_file():
            changed = candidate / file.relative_to(package)
            changed.write_bytes(file.read_bytes() + b" ")
            with unittest.TestCase().assertRaisesRegex(ValueError, "differs from independent rebuild"):
                project.compare(package, candidate)
            shutil.copyfile(file, changed)
    if anvil:
        run("test_liquidity_interleave", package / "client", package / "provider1", "--check-scope", EXAMPLES)
    print("Joint bytecode, scope and trust replay passed. Changes to every project file were rejected.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--checks", action="store_true")
    mode.add_argument("--guided", action="store_true")
    mode.add_argument("--short-scope", action="store_true")
    parser.add_argument("--package", type=Path)
    parser.add_argument("--anvil", action="store_true")
    args = parser.parse_args()
    if not unittest.main(argv=[sys.argv[0]], exit=False).result.wasSuccessful():
        sys.exit(1)
    if args.short_scope:
        with TemporaryDirectory() as tmp:
            reject_short_scope(Path(tmp))
    if args.linked or args.checks or args.guided or args.anvil or args.package:
        with TemporaryDirectory() as tmp:
            source = GUIDED if args.guided else CHECKS if args.checks else MARKET
            replay(args.package.absolute() if args.package else None, Path(tmp), args.anvil, source)
