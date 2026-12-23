"""Test the measurement of Core packages with a solc build in place of the engine's output."""
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

import core_packages
from core_packages import auto_compare, core_suite, run

DRIVER = '''
from hashlib import sha256
import json
from pathlib import Path
import sys

action, source, package = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3])
image = lambda name: sha256(bytes.fromhex((package / (name + ".hex")).read_text())).hexdigest()
entry = lambda name, gas: dict(signature=name, gas=gas, calls={calls}, reverts=[])
if {reject}:
    print(json.dumps(dict(status="rejected", reason="condition", open=[])))
    raise SystemExit(3)
print(json.dumps(dict(schema="hence.core.report.v1", status="verified", theorem="Package.verified",
    sourceSha256=sha256(source.read_bytes()).hexdigest(), creationSha256=image("creation"),
    runtimeSha256=image("runtime"), blockGasLimit=30_000_000, constructor=entry("constructor", 1_000_000),
    methods=[entry("available()", 5_000), entry("allocate(uint256,uint256)", {gas})],
    storage=dict(queries="q", bound="q^2 / 2^161"), callees=[], premises=[], axioms=[], native=[], solvers=[])))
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
        driver.write_text(DRIVER.format(**{"calls": 0, "reject": False, "gas": gas, **faults}))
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

    def test_a_bound_that_is_too_low(self):
        for verified in (True, False):
            with self.assertRaisesRegex(core_suite.Failure, "gives another result with"):
                self.measure(gas=20_000, verified=verified)

    def test_only_verified_packages_without_calls(self):
        with self.assertRaisesRegex(core_suite.Failure, "rejected a valid input"):
            self.measure(reject=True)
        with self.assertRaisesRegex(core_suite.Failure, "no external calls"):
            self.measure(calls=1)


if __name__ == "__main__":
    unittest.main()
