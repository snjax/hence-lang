"""Test the measurement of Core packages with a solc build in place of the engine's output."""
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest import mock

import core_packages
from core_packages import auto_compare, core_pools, core_suite, run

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
        with run.chain.anvil() as rpc:
            _, variants = auto_compare.images(rpc, "Allocation")
        cls.image, cls.labels = next((image, labels) for _, _, image, labels in variants
                                     if any(x.startswith("derived/solc") for x in labels))
        for name, code in zip(("creation", "runtime"), cls.image):
            (cls.package / f"{name}.hex").write_text(code.hex())
        (cls.package / "source.hence").write_bytes((core_packages.ROOT / core_packages.SOURCES["allocation"]).read_bytes())
        (cls.package / "abi.json").write_text("[]")

    def measure(self, gas=60_000, verified=True, **faults):
        (self.package / "hints.json").write_text(json.dumps(dict(methods=[
            dict(signature="available()", gas=dict(max=5_000)),
            dict(signature="allocate(uint256,uint256)", gas=dict(max=gas))])))
        driver = self.root / "driver.py"
        driver.write_text(DRIVER.format(**{"tools": str(core_packages.ROOT / "untrusted"), "calls": 0, "reject": False, "gas": gas, **faults}))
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
        for core, last, warned in (110, "+10 |", True), (90, "-10 |", False):
            rows = {m: dict(gas=100) for m in ("deployment", "calls", "total")}
            item = dict(deployment=core, calls=core, total=core, competitors=dict.fromkeys(("solc", "solar", "lithe"), rows))
            text = core_packages.table(dict(verified=not warned, references={"pool": "less"}, workloads={"pool": {"calls": item}}))
            self.assertEqual(text.count(last), 3)
            self.assertEqual("were not verified" in text, warned)
            self.assertIn("**90**" if core == 90 else "| 110 | **100**", text)
            self.assertIn("pool: less", text)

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


class Pools(unittest.TestCase):
    """The market and the pool, with a reference in place of the engine's output."""
    LABELS = "solc/viaIR/200", "solar/gas/200", "lithe/prague"

    @classmethod
    def setUpClass(cls):
        run.toolchain.activate()
        cls.root = Path(cls.enterClassContext(TemporaryDirectory()))
        cls.images = {}
        for workload, (_, name) in core_pools.HISTORIES.items():
            images, _ = core_pools.references(name)
            cls.images[workload] = [(init, labels) for init, labels in images if set(labels) & set(cls.LABELS)]

    def measure(self, workload, image=None, gas=10**7, runtime=None):
        images = self.images[workload]
        method = {"exchange": "ethToTokenSwapInput(uint256,uint256)", "pool": "exchange(int128,int128,uint256,uint256)"}[workload]
        given = image or images[0][0], runtime, None, {method: gas}
        with (mock.patch.object(core_pools, "references", lambda _: (images, None)),
              mock.patch.object(core_packages, "package", lambda *_: given)):
            return core_packages.measure({workload: self.root}, False)["workloads"][workload]["calls"], method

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


if __name__ == "__main__":
    unittest.main()
