"""Check the Core gate against honest and faulty stand-ins for the engine."""
import contextlib
import copy
import io
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import beta_ci
import core_suite

# Accepts exactly the bytes it once built from a source. FAULT selects one defect.
ENGINE = '''
from hashlib import sha256
import json
from pathlib import Path
import sys

FAULT, STORE, METHODS = {fault!r}, Path({store!r}), {methods!r}
action, source, package, _, limit = sys.argv[1:]
source, package, limit = Path(source).read_bytes(), Path(package), int(limit)
digest = lambda data: sha256(data).hexdigest()

def finish(code, **data):
    if FAULT == "contradiction" and code == 3:
        data["status"] = "verified"
    print(json.dumps(data))
    raise SystemExit(code)

def reject(reason):
    if FAULT == "crash":
        raise SystemExit(1)
    if FAULT == "unsupported":
        reason = "unsupported"
    if FAULT != "accept-all":
        finish(3, status="rejected", reason=reason, open=[])

if b"invariant" not in source:
    reject("condition")
runtime = bytes.fromhex("60551755")
creation = b"\\x5f\\x5f" + runtime
if action == "build":
    package.mkdir()
    (package / "source.hence").write_bytes(source)
    (package / "creation.hex").write_text("0x" + creation.hex())
    (package / "runtime.hex").write_text("0x" + runtime.hex())
    (package / "abi.json").write_text("[]")
    (package / "hints.json").write_text('{{"blocks": []}}')
    STORE.write_text(digest(source))
else:
    read = lambda name: bytes.fromhex((package / name).read_text().strip()[2:])
    if json.loads((package / "hints.json").read_text()) == {{}}:
        reject("hints")
    if digest(source) != STORE.read_text():
        reject("condition")
    if (read("creation.hex"), read("runtime.hex")) != (creation, runtime):
        reject("bytes")
    creation, runtime = read("creation.hex"), read("runtime.hex")
gas = 40_000_000 if FAULT == "expensive" else 50_000
if limit < gas and FAULT != "expensive":
    reject("gas")
rows = [dict(signature=name, gas=gas, reverts=[dict(kind=k, condition="stated", line=1) for k in kinds + ["abi"]])
        for name, kinds in METHODS.items()]
if FAULT == "extra-revert":
    rows[1]["reverts"].append(dict(kind="require", condition="registry is full", line=None))
if FAULT == "moved" and action == "verify":
    rows[1]["gas"] += 1
finish(0, schema="hence.core.report.v1", status="verified", theorem="Package.verified",
       sourceSha256=digest(source), creationSha256=digest(creation), runtimeSha256=digest(runtime),
       blockGasLimit=limit, constructor=rows[0], methods=rows[1:],
       storage=dict(queries="q", bound="q^2 / 2^161"),
       premises=["LP.Separate keys"] if FAULT == "premise" else [],
       axioms=["sorryAx"] if FAULT == "axiom" else ["propext"], native=[], solvers=[])
'''
SOURCE = "invariant total = supply\nlimit -= amount\n"


class Gate(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.enterContext(patch.object(core_suite, "ROOT", self.root))
        self.enterContext(contextlib.redirect_stdout(io.StringIO()))
        (self.root / ".work").mkdir()
        (self.root / "Sample.hence").write_text(SOURCE)
        self.case = dict(source="Sample.hence", methods={"constructor": [], "spend(uint256)": ["debit"]},
                         edits=[dict(name="credit", expect="stale", replace=["-=", "+="]),
                                dict(name="no invariant", expect="refused", replace=["invariant total", "total"])],
                         opcodes=[["SSTORE", "POP"], ["OR", "XOR"]])
        self.data = dict(blockGasLimit=30_000_000,
                         milestones=[dict(id="sample", title="Sample", ready=True, cases=[self.case])])

    def engine(self, fault=None):
        path = self.root / "engine.py"
        path.write_text(ENGINE.format(fault=fault, store=str(self.root / "store"), methods=self.case["methods"]))
        return sys.executable, "-B", str(path)

    def test_honest_engine(self):
        core_suite.run(self.data, driver=self.engine())
        self.assertEqual(list((self.root / ".work").iterdir()), [])

    def test_faulty_engines(self):
        for fault, message in {
            "accept-all": "was accepted", "crash": "ended with an error", "contradiction": "contradicts",
            "unsupported": "before its fault was checked", "expensive": "no gas bound",
            "extra-revert": "reverts for", "moved": "reports differ", "premise": "open premises",
            "axiom": "unexpected axioms",
        }.items():
            with self.subTest(fault=fault), self.assertRaisesRegex(core_suite.Failure, message):
                core_suite.run(self.data, driver=self.engine(fault))

    def test_gas_target(self):
        self.case["gasBelow"] = {"comment": "baseline", "spend(uint256)": 50_001}
        core_suite.run(self.data, driver=self.engine())
        self.case["gasBelow"]["spend(uint256)"] = 50_000
        with self.assertRaisesRegex(core_suite.Failure, "the target is below 50000"):
            core_suite.run(self.data, driver=self.engine())

    def test_missing_engine(self):
        with self.assertRaisesRegex(core_suite.Failure, "ended with an error"):
            core_suite.run(self.data, driver=(sys.executable, "-B", str(self.root / "absent.py")))

    def test_pending_milestone_blocks_release(self):
        self.data["milestones"].append(dict(id="later", title="Later", ready=False, cases=[]))
        with self.assertRaisesRegex(core_suite.Failure, "gate stays closed"):
            core_suite.run(self.data, driver=self.engine())
        core_suite.run(self.data, ready_only=True, driver=self.engine())

    def test_manifest(self):
        path = self.root / "milestones.json"

        def check(change=None):
            data = copy.deepcopy(self.data)
            if change:
                change(data["milestones"][0], data["milestones"][0]["cases"][0])
            path.write_text(json.dumps(data))
            return core_suite.load(path)

        check()
        for change in (lambda m, c: m.update(cases=[]), lambda m, c: m.update(ready="yes"),
                       lambda m, c: c["methods"].pop("constructor"),
                       lambda m, c: c["methods"].update(spend=["registry"]),
                       lambda m, c: c.update(gasBelow={"absent()": 1}),
                       lambda m, c: c["edits"].pop(0),
                       lambda m, c: c["edits"][0].update(replace=["absent", "other"]),
                       lambda m, c: c["edits"][0].update(replace=["amount", "amount"]),
                       lambda m, c: c.update(opcodes=[["OR", "OR"]])):
            with self.assertRaises(core_suite.Failure):
                check(change)

    def test_opcode_replacement_skips_data(self):
        self.assertEqual(core_suite.swap(bytes.fromhex("6055556155555555"), "SSTORE", "POP"),
                         bytes.fromhex("6055506155555050"))


class Repository(unittest.TestCase):
    def test_checked_in_manifest(self):
        data = core_suite.load()
        self.assertEqual([row["id"] for row in data["milestones"]],
                         ["limits", "token", "slice", "three-pool", "uniswap-v1"])
        self.assertEqual(data["blockGasLimit"], 30_000_000)

    def test_release_runs_the_strict_mode(self):
        self.assertEqual(beta_ci.SUITES["core"], [(*beta_ci.PY, "untrusted/core_suite.py")])


if __name__ == "__main__":
    unittest.main()
