"""Test the measurement of Core packages with a solc build in place of the engine's output."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest import mock

import core_packages
from core_packages import core_local, core_pools, core_suite, run

DRIVER = '''
import json
from pathlib import Path
import sys

sys.path.insert(0, {tools!r})
from core_report import entry, report

action, source, package = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3])
image = lambda name: bytes.fromhex((package / (name + ".hex")).read_text())
if {reject}:
    print(json.dumps(dict(status="rejected", reason="condition", open=[])))
    raise SystemExit(3)
rows = [entry(name, gas, {calls}) for name, gas in (("constructor", 1_000_000), ("available()", 5_000), ("allocate(uint256,uint256)", {gas}))]
print(json.dumps(report(source.read_bytes(), image("creation"), image("runtime"), 2**24, rows[0], rows[1:])))
'''


class Measurement(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        run.toolchain.activate()
        cls.root = Path(cls.enterClassContext(TemporaryDirectory()))
        cls.package = cls.root / "package"
        cls.package.mkdir()
        cls.image = next(image for image, labels in core_local.references("Allocation").items()
                         if any(x.startswith("solc") and x.endswith("/derived") for x in labels))
        for name, code in zip(("creation", "runtime"), cls.image):
            (cls.package / f"{name}.hex").write_text(code.hex())
        (cls.package / "source.hence").write_bytes((core_packages.ROOT / core_packages.SOURCES["allocation"]).read_bytes())
        (cls.package / "abi.json").write_text("[]")

    def driver(self, **faults):
        return DRIVER.format(**{"tools": str(core_packages.ROOT / "untrusted"), "calls": 0, "reject": False, "gas": 60_000, **faults})

    def measure(self, gas=60_000, verified=True, **faults):
        (self.package / "hints.json").write_text(json.dumps(dict(places={}, methods=[
            dict(signature="available()", gas=dict(max=5_000)),
            dict(signature="allocate(uint256,uint256)", gas=dict(max=gas))])))
        driver = self.root / "driver.py"
        driver.write_text(self.driver(gas=gas, **faults))
        return core_packages.measure({"allocation": self.package}, verified, (sys.executable, "-B", str(driver)))

    def test_report(self):
        for verified in (True, False):
            report = self.measure(verified=verified)
            self.assertIs(report["verified"], verified)
            result = report["workloads"]["allocation"]["calls"]
            self.assertEqual(result["competitors"].keys(), {"solc", "solar", "lithe"})
            # The package is one of the references, so solc cannot be more expensive.
            self.assertTrue(all(row["core_minus_best"] >= 0 for row in result["competitors"]["solc"].values()))
            for name, row in result["bounds"].items():
                if name != "constructor":
                    self.assertLess(0, row["largest_measured"])
                    self.assertLessEqual(row["largest_measured"], row["bound"])
            rows = report["comparison"]
            self.assertEqual(sum(map(len, rows.values())), 9)
            self.assertTrue(all(r["core_minus_best"] > 0 for r in rows["losses"]))
            self.assertEqual(report["references"], {})

    def test_table(self):
        """The table shows a loss as a loss, and says when nothing was verified."""
        for core, last, warned in (1100, "| +100 (+10.0 %) |", True), (900, "| −100 (−10.0 %) |", False):
            rows = {m: dict(gas=1000) for m in ("deployment", "calls", "total")}
            each = {"deployment": dict(core=core, solc=core - 1000), "swap": dict(core=core, solc=core - 1200, solar=core - 1000), "same": dict(core=5, solc=0)}
            item = dict(deployment=core, calls=core, count=2, each=each, competitors=dict.fromkeys(("solc", "solar", "lithe"), rows))
            text = core_packages.table(dict(verified=not warned, commit="a" * 40, workloads={"pool": {"calls": item}}))
            self.assertEqual(text.count(last), 2)
            self.assertIn("| 3pool, 2 calls |", text)
            self.assertEqual("No package was verified" in text, warned)
            self.assertIn("**900**" if core == 900 else "| 1,100 | **1,000**", text)
            # The cheapest reference of each call counts, and an equal price is neither a gain nor a loss.
            self.assertIn("| 0 of 2 | 1 of 2 | – | +100 (+10.0 %) in `swap` |" if warned else "| 1 of 2 | 0 of 2 | −100 (−10.0 %) in `swap` | – |", text)
        create = "createExchange(address)"
        alone = dict(deployment=1, calls=2, count=1, competitors={}, each=dict(createExchange=dict(core=2)), bounds={create: dict(bound=7, largest_measured=6)})
        text = core_packages.table(dict(verified=True, commit=f"{'b' * 40} with changes 12", workloads={"factory": {"calls": alone}}))
        self.assertIn("| Uniswap V1 factory, 1 calls | 2 | – | – | – | – |", text)
        self.assertIn("used 6 of it, and its bound is 7.", text)
        self.assertIn("`bbbbbbbbb with changes 12`", text)

    def test_pages(self):
        """Only the current gas table changes. Old release notes are archived."""
        self.assertNotIn("BETA.1.md", core_packages.PAGES)
        page = self.root / "page.md"
        for name in core_packages.PAGES:
            old = (core_packages.ROOT / name).read_text()
            page.write_text(old)
            core_packages.write("| new |\n", page)
            before, rest = old.split("<!-- gas-table -->")
            self.assertEqual(page.read_text(), f"{before}<!-- gas-table -->\n\n| new |\n\n<!-- /gas-table -->{rest.split('<!-- /gas-table -->')[1]}")
        page.write_text("no marks")
        with self.assertRaisesRegex(core_suite.Failure, "no place"):
            core_packages.write("", page)

    def test_measured_package_digest(self):
        # The same contract can be proved with two layouts at the same commit.
        # CI needs the digest of the one that actually provided the image.
        source = core_packages.SOURCES["allocation"]
        stores = [mock.Mock(folder=self.root / name, rows={source: dict(folder="one", report=dict(name=name))})
                  for name in ("packed", "apart")]
        for store, digest in zip(stores, ("0a" * 8, "0b" * 8)):
            store.digest.return_value = digest
        for first, second in (stores, stores[::-1]):
            args = ["core_packages.py", "--build", "allocation", "--packages", str(first.folder), "--packages", str(second.folder)]
            out = self.root / f"{first.folder.name}.json"
            with (mock.patch.object(sys, "argv", [*args, "--out", str(out)]),
                  mock.patch.object(core_suite, "Packages", side_effect=[first, second]),
                  mock.patch.object(core_packages, "measure", return_value={}) as measure,
                  mock.patch("builtins.print") as printed):
                core_packages.main()
            self.assertEqual(measure.call_args.args[0], dict(allocation=first.folder / "one"))
            self.assertEqual(json.loads(out.read_text())["packages"], dict(allocation=first.digest()))
            printed.assert_any_call(f"Measured allocation from packages {first.digest()}.", file=sys.stderr, flush=True)

    def test_stored_packages(self):
        """What the suite has verified is not built again, and the rest is, after its callees."""
        built = []

        def accept(driver, action, source, folder, *options):
            built.append((source.name, options))
            return dict(name=source.name)

        key = "examples/fixed/Token.hence"
        store = mock.Mock(folder=Path("/store"), rows={key: dict(folder="token", report=dict(name="stored"))})
        with mock.patch.object(core_suite, "accept", accept):
            made = core_packages.make(["token", "pool"], self.root, [store])
        self.assertEqual([name for name, _ in built], ["CurveLP.hence", "ThreePool.hence"])
        folder, others, report, digest = made["pool"]
        self.assertIsNone(digest)
        self.assertEqual(report, dict(name="ThreePool.hence"))
        self.assertEqual({name: str(path) for name, _, path in others}["Token"], "/store/token")
        self.assertEqual(made["token"][0], Path("/store/token"))
        self.assertTrue(all("--clock" not in options for _, options in built))
        # A package verified for a shorter clock cannot fill either use of Token.
        store.rows = {key + " --clock 64": store.rows[key]}
        built.clear()
        with mock.patch.object(core_suite, "accept", accept):
            core_packages.make(["token", "pool"], self.root, [store])
        self.assertEqual([name for name, _ in built], ["Token.hence", "CurveLP.hence", "ThreePool.hence"])
        # The gas is that of the layout which the milestone proves.
        for name, options in built:
            source = next(x for x in core_packages.CASES if x.endswith(f"/{name}"))
            self.assertEqual("--apart" in options, core_packages.CASES[source].get("apart", False), name)
            self.assertEqual("--no-estimates" in options, not core_packages.CASES[source].get("estimates", True), name)

    def test_a_stored_report_replaces_the_verifier(self):
        report = json.loads(subprocess.run([sys.executable, "-B", "-c", self.driver(), "verify", self.package / "source.hence", self.package],
                                           capture_output=True, check=True, text=True).stdout)
        folder, source = self.package, core_packages.SOURCES["allocation"]
        (folder / "ir.json").write_text("{}")
        with mock.patch.object(core_suite, "accept", side_effect=AssertionError):
            self.assertEqual(core_packages.package(folder, source, report)[2]["constructor"], 1_000_000)
            for status in ("rejected", "partial"):
                with self.assertRaisesRegex(core_suite.Failure, "cannot certify"):
                    core_packages.package(folder, source, dict(report, status=status))
            with self.assertRaisesRegex(core_suite.Failure, "clock"):
                core_packages.package(folder, source, dict(report, clock=32))
            with self.assertRaisesRegex(core_suite.Failure, "report names a different runtime"):
                core_packages.package(folder, source, dict(report, runtimeSha256="0"))

    def test_unequal_references_are_named(self):
        """A reference that does less than the specification says so in its source, and the report repeats it."""
        for workload, limit in ("exchange", "2^122"), ("pool", "2^56"):
            source = {"exchange": "Exchange", "pool": "ThreePool"}[workload]
            self.assertIn(limit, (core_suite.ROOT / f"bench/core/{source}.sol").read_text())
            with mock.patch.object(core_packages, workload, lambda *_: {}):
                self.assertIn(limit, core_packages.measure({workload: Path()}, False)["references"][workload])

    def test_a_bound_that_is_too_low(self):
        for verified in (True, False):
            with self.assertRaisesRegex(core_suite.Failure, "gives another result with"):
                self.measure(gas=20_000, verified=verified)

    def test_only_verified_packages_without_calls(self):
        with self.assertRaisesRegex(core_suite.Failure, "rejected a valid input"):
            self.measure(reject=True)
        with self.assertRaisesRegex(core_suite.Failure, "no external calls"):
            self.measure(calls=1)


class Writes(unittest.TestCase):
    target = "0x" + "11"*20

    def test_accesses(self):
        import core_gas
        def step(pc, op, gas, depth=1):
            return dict(pc=pc, op=op, gas=gas, depth=depth, stack=["0x0001"])
        steps = [step(9, "SLOAD", 9000), step(10, "CALL", 6900), step(9, "SSTORE", 3800, 2),
                 step(11, "SLOAD", 1500), step(12, "TSTORE", 1400), step(13, "SSTORE", 1300),
                 step(14, "SLOAD", 10)]
        self.assertEqual(core_gas.accesses(steps), [
            dict(pc=9, op="SLOAD", slot="0x1", cold=True), dict(pc=10, op="CALL"),
            dict(pc=11, op="SLOAD", slot="0x1", cold=False), dict(pc=12, op="TSTORE", slot="0x1"),
            dict(pc=13, op="SSTORE", slot="0x1"), dict(pc=14, op="SLOAD", slot="0x1")])
        self.assertEqual(core_gas.accesses([]), [])

    def store(self, slot, value, depth=1):
        return dict(op="SSTORE", depth=depth, stack=[hex(value), hex(slot)])

    def classify(self, steps, status="0x1"):
        import core_gas
        rpc = mock.Mock()
        initial, final = {1: 10, 2: 20}, {1: 10, 2: 15}
        def read(method, target, slot, height):
            self.assertEqual((method, target), ("eth_getStorageAt", self.target))
            data = {"0x8": initial, "0x9": final}[height]
            return hex(data[int(slot, 16)])
        rpc.call.side_effect = read
        return core_gas.unchanged(rpc, dict(blockNumber="0x9", status=status), self.target, steps)

    def test_same_restored_and_updated(self):
        ops = [self.store(1, 10), self.store(1, 6), self.store(1, 6), self.store(2, 15), self.store(1, 10)]
        self.assertEqual(self.classify(ops), dict(stores=5, same={"0x1": 2}, restored={"0x1": 2}))
        self.assertIsNone(self.classify(ops, "0x0"))
        self.assertIsNone(self.classify(ops[:-1]))

    def test_nested_writes(self):
        other = "0x" + "22"*20
        def nested(op, target):
            return [dict(op=op, depth=1, stack=[target, "0x0"]), self.store(1, 9, 2), self.store(1, 10)]
        self.assertEqual(self.classify(nested("CALL", other)), dict(stores=1, same={"0x1": 1}, restored={}))
        for op, target in (("CALL", self.target), ("CALLCODE", other), ("DELEGATECALL", other)):
            self.assertIsNone(self.classify(nested(op, target)))


class Budget(unittest.TestCase):
    def setUp(self):
        self.pool = json.loads(core_packages.POOL_BUDGET.read_text())
        for key in ("all", "busy"):
            self.pool[key].update(deployment=self.pool["calls"]["deployment"], creationSha256="another build")
        self.report = dict(verified=True, workloads=dict(pool=self.pool))

    def test_no_substitution(self):
        core_packages.check_gas(self.report)
        with self.assertRaisesRegex(core_suite.Failure, "verified package"):
            core_packages.check_gas(dict(self.report, verified=False))
        with self.assertRaisesRegex(core_suite.Failure, "both 3pool histories"):
            core_packages.check_gas(dict(self.report, workloads={}))
        for key in ("all", "busy"):
            for field, reason in (("historySha256", "requests or results"), ("creationSha256", "different bytecode")):
                with mock.patch.dict(self.pool[key], {field: "different"}), self.assertRaisesRegex(core_suite.Failure, reason):
                    core_packages.check_gas(self.report)

    def test_independent_limits(self):
        for key in ("calls", "all", "busy"):
            with mock.patch.dict(self.pool[key], {"calls": self.pool[key]["calls"] + 1}), self.assertRaisesRegex(core_suite.Failure, "exceeds"):
                core_packages.check_gas(self.report)
        for key in ("calls", "all", "busy"):
            self.pool[key]["deployment"] += 1
        with self.assertRaisesRegex(core_suite.Failure, "deployment.*exceeds"):
            core_packages.check_gas(self.report)

    def test_requests_and_answers_but_no_prices_in_digest(self):
        trial = object.__new__(core_pools.Trial)
        trial.watched, trial.rows = [], [("trade", True, "0x", [], [], [], [], (1, "alice", "pool", "0x01", 0))]
        digest = trial.history_digest()
        trial.gas = {"trade": 23000}
        self.assertEqual(trial.history_digest(), digest)
        for i, changed in ((7, (1, "alice", "pool", "0x02", 0)), (2, "0x01"), (3, ["event"]), (5, ["balance"])):
            row = list(trial.rows[0])
            row[i] = changed
            with mock.patch.object(trial, "rows", [row]):
                self.assertNotEqual(trial.history_digest(), digest)


class Pools(unittest.TestCase):
    """The market and the pool, with a reference in place of the engine's output."""
    LABELS = "solc/viaIR/200", "solar/gas/200", "lithe/prague"

    @classmethod
    def setUpClass(cls):
        run.toolchain.activate()
        cls.root = Path(cls.enterClassContext(TemporaryDirectory()))
        cls.images = {}
        for workload, (_, name) in core_pools.HISTORIES.items():
            if name is None:
                continue
            images, _ = core_pools.references(name)
            cls.images[workload] = [(init, labels) for init, labels in images if set(labels) & set(cls.LABELS)]

    def measure(self, workload, image=None, gas=10**7, runtime=None):
        images = self.images[workload]
        method = {"exchange": "ethToTokenSwapInput(uint256,uint256)", "pool": "exchange(int128,int128,uint256,uint256)"}[workload]
        given = image or images[0][0], runtime, {method: gas}
        with (mock.patch.object(core_pools, "references", lambda _: (images, None)),
              mock.patch.object(core_packages, "package", lambda *_: given)):
            report = core_packages.measure({workload: self.root}, False)
            data = report["workloads"][workload]
            if workload == "pool":
                self.assertEqual([data[k]["count"] for k in ("calls", "all", "busy")], [30, 39, 100])
                self.assertEqual(data["all"]["refused"], 9)
                self.assertEqual(data["busy"]["refused"], 0)
                self.assertGreater(data["all"]["calls"], data["calls"]["calls"])
                self.assertEqual(core_packages.table(report).count("3pool, deployment"), 1)
                budget = json.loads(core_packages.POOL_BUDGET.read_text())
                for key in ("all", "busy"):
                    self.assertEqual(data[key]["historySha256"], budget[key]["historySha256"])
            return data["calls"], method

    def test_other_code(self):
        with self.assertRaisesRegex(core_suite.Failure, "other code than the package states"):
            self.measure("exchange", runtime=b"\0")

    def test_all_references_agree(self):
        for workload in self.images:
            result, method = self.measure(workload)
            self.assertEqual(result["competitors"].keys(), {"solc", "solar", "lithe"})
            # The package is the solc image itself.
            self.assertEqual({row["core_minus_best"] for row in result["competitors"]["solc"].values()}, {0})
            self.assertLess(5_000, result["bounds"][method]["largest_measured"])
            self.assertGreater(len(result["each"]), 25)

    def test_a_bound_that_is_too_low(self):
        for workload in self.images:
            with self.assertRaisesRegex(core_suite.Failure, "its bound is 5000"):
                self.measure(workload, gas=5_000)

    def test_another_price(self):
        """An image with a different fee or rounding does not pass for the same contract."""
        for workload, name, before, after in (("exchange", "Exchange", "uint256 net = 997 * sold;", "uint256 net = 998 * sold;"),
                                              ("pool", "ThreePool", "if (!up) --d;", "")):
            source = (core_pools.FOLDER / f"{name}.sol").read_text()
            self.assertEqual(source.count(before), 1)
            (self.root / f"{name}.sol").write_text(source.replace(before, after))
            settings = {"evmVersion": "cancun", "viaIR": True, "optimizer": {"enabled": True, "runs": 200},
                        "outputSelection": {"*": {"*": ["evm.bytecode.object", "evm.deployedBytecode.object", "evm.methodIdentifiers"]}}}
            changed = bytes.fromhex(run.toolchain.compile_json("solc", name, settings, self.root)[0])
            with self.assertRaisesRegex(core_suite.Failure, "instead of|gives another"):
                self.measure(workload, image=changed)

    def test_own_gas(self):
        """A frame does not pay for the frames below it, and a call to an account without code has no steps."""
        def step(depth, gas, op="ADD", cost=3):
            return dict(depth=depth, gas=gas, op=op, gasCost=cost)

        steps = [step(1, 1000), step(1, 997, "CALL", 600), step(2, 500), step(2, 497, "STOP", 0), step(1, 894, "CALL", 100),
                 step(1, 794, "STOP", 0)]
        tree = dict(to="0xA", input="0x01", calls=[dict(to="0xB", input="0x02"), dict(to="0xC", input="0x")])
        self.assertEqual(core_pools.own_gas(steps, tree), (206, [("0xa", "0x01", 203), ("0xb", "0x02", 3)]))

    def test_a_creation_pays_for_its_code(self):
        """The deposit has no step of its own. It belongs to the created contract, unless the creation fails."""
        def steps(left):
            return [dict(depth=d, gas=g, op=op, gasCost=c) for d, g, op, c in (
                (1, 100_000, "CREATE", 32_000), (2, 60_000, "ADD", 3), (2, 59_997, "RETURN", 0), (1, left, "STOP", 0))]

        child = dict(type="CREATE", to="0xB", input="0x02", output="0x6000")
        tree = dict(to="0xA", input="0x01", calls=[child])
        self.assertEqual(core_pools.own_gas(steps(67_597), tree), (32_403, [("0xa", "0x01", 32_000), ("0xb", "0x02", 403)]))
        child["error"] = "execution reverted"
        self.assertEqual(core_pools.own_gas(steps(67_997), tree), (32_003, [("0xa", "0x01", 32_000), ("0xb", "0x02", 3)]))

    FACTORY = """// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;
contract Market {
    address public tokenAddress;
    address public factoryAddress = msg.sender;
    constructor(address token) { tokenAddress = token; }
}
contract Factory {
    uint256 public tokenCount;
    mapping(address => address) public getExchange;
    mapping(address => address) public getToken;
    mapping(uint256 => address) public getTokenWithId;
    function createExchange(address token) external returns (address market) {
        require(token != address(0) && getExchange[token] == address(0));
        market = address(new Market(token));
        (getExchange[token], getToken[market], getTokenWithId[++tokenCount]) = (market, token, token);
    }
}
"""

    def test_factory(self):
        """No reference stands next to the factory, so its history must find a wrong result by itself."""
        run.toolchain.activate()
        settings = {"evmVersion": "cancun", "optimizer": {"enabled": True, "runs": 200},
                    "outputSelection": {"*": {"*": ["evm.bytecode.object", "evm.deployedBytecode.object", "evm.methodIdentifiers"]}}}

        def measure(source, bound):
            with TemporaryDirectory() as tmp:
                (Path(tmp) / "Factory.sol").write_text(source)
                init = bytes.fromhex(run.toolchain.compile_json("solc", "Factory", settings, Path(tmp))[0])
                with mock.patch.object(core_packages, "package", lambda *_: (init, None, {"createExchange(address)": bound})):
                    return core_packages.measure({"factory": Path(tmp)}, False)["workloads"]["factory"]["calls"]

        result = measure(self.FACTORY, 10**6)
        self.assertEqual(result["competitors"], {})
        # The price of the market belongs to the market: this is less than the 32,000 of CREATE and five new slots.
        self.assertLess(result["bounds"]["createExchange(address)"]["largest_measured"], 170_000)
        with self.assertRaisesRegex(core_suite.Failure, "its bound is 5000"):
            measure(self.FACTORY, 5_000)
        for before, after, message in (("market, token, token)", "market, token, market)", "getTokenWithId"),
                                       (" && getExchange[token] == address(0)", "", "a second market"),
                                       ("factoryAddress = msg.sender", "factoryAddress", "factoryAddress")):
            self.assertEqual(self.FACTORY.count(before), 1)
            with self.assertRaisesRegex(core_suite.Failure, message):
                measure(self.FACTORY.replace(before, after), 10**6)


if __name__ == "__main__":
    unittest.main()
