"""Check the Core gate against honest and faulty stand-ins for the engine."""
import contextlib
import copy
import io
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import beta_ci
import core_suite

# Compiles a source to one block per method and accepts exactly those bytes.
# FAULT selects one defect. ACCEPT = n accepts the input that should be the nth rejection.
ENGINE = '''
from hashlib import sha256
import json
from pathlib import Path
import sys

FAULT, ACCEPT, STORE, METHODS = {fault!r}, {accept!r}, Path({store!r}), {methods!r}
action, source, package, _, limit = sys.argv[1:]
source, package, limit = Path(source).read_text(), Path(package), int(limit)
NAMES = [name for name in METHODS if name != "constructor"]
GAS = 40_000_000 if FAULT == "expensive" else 50_000
START, SIZE = 4, 16  # length of the dispatcher and of one method
digest = lambda data: sha256(data).hexdigest()

def finish(code, **data):
    if FAULT == "contradiction" and code == 3:
        data["status"] = "verified"
    print(json.dumps(data))
    raise SystemExit(code)

def reject(reason, method=None):
    count = int(STORE.read_text()) + 1 if STORE.exists() else 1
    STORE.write_text(str(count))
    if FAULT == "crash":
        raise SystemExit(1)
    if FAULT in ("unsupported", "hints"):
        reason = FAULT
    if FAULT == "wrong-method" and method in NAMES:
        method = NAMES[NAMES.index(method) - 1]
    if count != ACCEPT:
        finish(3, status="rejected", reason=reason,
               open=[] if FAULT == "silent" else [dict(method=method, goal="implied by the source", line=1)])

def compile(source):
    """JUMPDEST, PUSH9 with a hash of the method's source line, then PUSH0 SLOAD OR SSTORE STOP."""
    runtime = bytes.fromhex("5f355000")
    for name in NAMES:
        line, = (x for x in source.splitlines() if x.startswith(name.split("(")[0] + ":"))
        if FAULT == "drops-require":
            line = line.replace("require n != 7, ", "")
        runtime += bytes.fromhex("5b68") + sha256(line.encode()).digest()[:9] + bytes.fromhex("5f54175500")
    return bytes.fromhex("6001600255") + runtime, runtime

if "invariant" not in source:
    reject("condition")
creation, runtime = compile(source)
if action == "build":
    package.mkdir()
    (package / "source.hence").write_text(source)
    (package / "creation.hex").write_text("0x" + creation.hex())
    (package / "runtime.hex").write_text("0x" + runtime.hex())
    (package / "abi.json").write_text("[]")
    image = lambda code: dict(size=len(code), sha256=digest(code))
    (package / "hints.json").write_text(json.dumps(dict(runtime=image(runtime), creation=image(creation), methods=[
        dict(signature=name, entry=START + SIZE * i, gas=dict(max=GAS, segments=[dict(gas=GAS)]))
        for i, name in enumerate(NAMES)])))
else:
    expected = creation, runtime
    creation, runtime = (bytes.fromhex((package / f).read_text().strip()[2:]) for f in ("creation.hex", "runtime.hex"))
    hints = json.loads((package / "hints.json").read_text())
    if not hints:
        reject("hints")
    elif [hints[k]["sha256"] for k in ("creation", "runtime")] != [digest(creation), digest(runtime)]:
        raise SystemExit("the suite left stale hints")
    elif not creation.endswith(runtime):
        reject("bytes")
    elif creation[:5] != expected[0][:5]:
        reject("condition", "constructor")
    elif runtime != expected[1]:
        first = next(i for i, (a, b) in enumerate(zip(runtime, expected[1])) if a != b)
        reject("condition", None if first < START else NAMES[(first - START) // SIZE])
    for row in hints.get("methods", ()):
        if row["gas"]["max"] < GAS:
            reject("gas", row["signature"])
if limit < GAS and FAULT != "expensive":
    reject("gas", NAMES[0])
rows = [dict(signature=name, gas=GAS, reverts=[dict(kind=k, condition="stated", line=1) for k in kinds + ["abi"]])
        for name, kinds in METHODS.items()]
if FAULT == "extra-revert":
    rows[1]["reverts"].append(dict(kind="require", condition="registry is full", line=None))
if FAULT == "moved" and action == "verify":
    rows[1]["gas"] += 1
if FAULT == "cheap":
    rows[1]["gas"] = 100
finish(0, schema="hence.core.report.v1", status="verified", theorem="Package.verified",
       sourceSha256=digest(source.encode()), creationSha256=digest(creation), runtimeSha256=digest(runtime),
       blockGasLimit=limit, constructor=rows[0], methods=rows[1:],
       storage=dict(queries="q", bound="q^2 / 2^161"),
       premises=["LP.Separate keys"] if FAULT == "premise" else [],
       axioms=["sorryAx"] if FAULT == "axiom" else ["propext"], native=[], solvers=[])
'''
SOURCE = "invariant total = supply\nspend: limit -= amount\ngive: limit += amount\n"


class Gate(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.enterContext(patch.object(core_suite, "ROOT", self.root))
        self.log = self.enterContext(contextlib.redirect_stdout(io.StringIO()))
        (self.root / ".work").mkdir()
        (self.root / "Sample.hence").write_text(SOURCE)
        self.case = dict(source="Sample.hence",
                         methods={"constructor": [], "spend(uint256)": ["debit"], "give(uint256)": []},
                         gasFloor={"comment": "storage", "spend(uint256)": 5000, "give(uint256)": 5000},
                         edits=[dict(name="credit", expect="stale", replace=["-=", "+="]),
                                dict(name="refuse 7", expect="undeclared", method="give(uint256)",
                                     replace=["give: ", "give: require n != 7, "]),
                                dict(name="no invariant", expect="refused", replace=["invariant total", "total"])],
                         opcodes=[["SSTORE", "TSTORE"], ["OR", "XOR"]])
        self.data = dict(blockGasLimit=30_000_000,
                         milestones=[dict(id="sample", title="Sample", ready=True, cases=[self.case])])

    def engine(self, fault=None, accept=None):
        path, store = self.root / "engine.py", self.root / "store"
        store.unlink(missing_ok=True)
        path.write_text(ENGINE.format(fault=fault, accept=accept, store=str(store), methods=self.case["methods"]))
        return sys.executable, "-B", str(path)

    def test_honest_engine(self):
        core_suite.run(self.data, driver=self.engine())
        self.assertEqual(list((self.root / ".work").iterdir()), [])

    def test_every_control_must_be_rejected(self):
        """Wrongly accept each control in turn."""
        core_suite.run(self.data, driver=self.engine())
        names = re.findall(r"^Rejected '(.*)' \(", self.log.getvalue(), re.M)
        methods = "constructor", "spend(uint256)", "give(uint256)"
        self.assertEqual(sorted(names), sorted([
            "credit", "refuse 7", "no invariant", "SSTORE replaced by TSTORE", "OR replaced by XOR",
            "runtime only stops", "runtime only reverts", "runtime only is invalid",
            *(f"{m} {word}" for m in methods for word in ("reverts", "is invalid")),
            *(f"{m} claims too little gas" for m in methods[1:]),
            "block gas limit below a stated bound", "runtime differs from the installed code", "missing hints"]))
        for i, name in enumerate(names, 1):
            with self.subTest(name), self.assertRaises(core_suite.Failure) as failure:
                core_suite.run(self.data, driver=self.engine(accept=i))
            self.assertEqual(str(failure.exception), f"negative control '{name}' was accepted")

    def test_faulty_engines(self):
        for fault, message in {
            "crash": "ended with an error", "contradiction": "contradicts",
            "unsupported": "before its fault was checked", "hints": "before its fault was checked",
            "silent": "without an open condition", "wrong-method": "without an open condition",
            "drops-require": "did not change the code", "expensive": "no gas bound", "cheap": "storage alone costs",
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
                       lambda m, c: m.update(missing=["a migration check"]),
                       lambda m, c: c["methods"].pop("constructor"),
                       lambda m, c: c["methods"].update(spend=["registry"]),
                       lambda m, c: c.update(gasBelow={"absent()": 1}),
                       lambda m, c: c.update(gasFloor={"comment": "none"}),
                       lambda m, c: c.update(gasFloor={"constructor": 1}),
                       lambda m, c: c["edits"].pop(0), lambda m, c: c["edits"].pop(1),
                       lambda m, c: c["edits"][1].update(method="absent()"),
                       lambda m, c: c["edits"][0].update(replace=["absent", "other"]),
                       lambda m, c: c["edits"][0].update(replace=["amount", "amount"]),
                       lambda m, c: c.update(opcodes=[["OR", "OR"]])):
            with self.assertRaises(core_suite.Failure):
                check(change)

    def test_patch_keeps_the_other_blocks(self):
        # JUMPDEST, PUSH2 5b5b, POP, STOP, JUMPDEST, STOP
        code = bytes.fromhex("5b615b5b50005b00")
        for entry, body, expected in ((0, core_suite.INVALID, "5bfefefe50005b00"),
                                      (0, core_suite.REVERT, "5b5f5ffd50005b00"),
                                      (1, core_suite.INVALID, "5bfefefe50005b00")):
            self.assertEqual(core_suite.patch(code, entry, body), bytes.fromhex(expected))
        for entry, message in ((2, "not an instruction"), (4, "too short"), (6, "too short")):
            with self.assertRaisesRegex(core_suite.Failure, message):
                core_suite.patch(code, entry, core_suite.REVERT)

    def test_opcode_replacement_skips_data(self):
        self.assertEqual(core_suite.swap(bytes.fromhex("6055556155555555"), "SSTORE", "POP"),
                         bytes.fromhex("6055506155555050"))


class Repository(unittest.TestCase):
    def test_checked_in_manifest(self):
        data = core_suite.load()
        self.assertEqual([row["id"] for row in data["milestones"]],
                         ["limits", "token", "slice", "three-pool", "uniswap-v1", "external", "libraries",
                          "upgrade", "reentrancy", "property", "gas"])
        self.assertEqual(data["blockGasLimit"], 30_000_000)

    def test_release_runs_the_strict_mode(self):
        self.assertEqual(beta_ci.SUITES["core"], [(*beta_ci.PY, "untrusted/core_suite.py")])


if __name__ == "__main__":
    unittest.main()
