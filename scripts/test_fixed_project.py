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
POOL = EXAMPLES / "Pool.json"


class TestProject(unittest.TestCase):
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
        plan = project.read(EXAMPLES / "MarketProfiled.json")
        self.assertFalse(plan.profiles["providers"]["guarded"])
        self.assertEqual(sum(plan.profiles["providers"]["call_weights"].values()), 47)
        for bad in ({"client": {"directEntry": True}}, {"client": {"expectedCalls": False}},
                    {"providers": {"callWeights": {"ignored": -1}}},
                    {"providers": {"zeroTransferPercent": 5}},
                    {"providers": {"directEntry": 1}}, {"trust": "z3"}):
            with self.assertRaises(ValueError):
                project.profiles(bad)


def replay(package, tmp, anvil):
    def run(name, *params):
        subprocess.run([sys.executable, "-B", "scripts/" + name + ".py", *params], cwd=ROOT, check=True)

    if package is None:
        package = tmp / "original"
        run("fem", "build", MARKET, package, "--engine", "project", "--trust", "native")
    run("fem", "verify", MARKET, package, "--engine", "project", "--trust", "native")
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
    parser.add_argument("--package", type=Path)
    parser.add_argument("--anvil", action="store_true")
    args = parser.parse_args()
    if not unittest.main(argv=[sys.argv[0]], exit=False).result.wasSuccessful():
        sys.exit(1)
    if args.linked or args.anvil or args.package:
        with TemporaryDirectory() as tmp:
            replay(args.package.absolute() if args.package else None, Path(tmp), args.anvil)
