"""Check the Core gate against honest and faulty stand-ins for the engine.

With --lean also the tests that ask Lean for the reasons of a specification. They need the compiled modules of
Hence.Core.Spec, which the first job of the CI does not have.
"""
import contextlib
import copy
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
import unittest
from unittest.mock import patch

import beta_ci
import core_cases
import core_reasons
import core_small
import core_suite

LEAN = "--lean" in sys.argv

# Compiles a source to one block per method and accepts exactly those bytes.
# FAULT selects one defect. ACCEPT = n accepts the input that should be the nth rejection.
ENGINE = '''
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, {tools!r})
from core_report import entry, report

FAULT, ACCEPT, STORE, METHODS = {fault!r}, {accept!r}, Path({store!r}), {methods!r}
parser = argparse.ArgumentParser()
parser.add_argument("action", choices=["build", "verify"])
parser.add_argument("source", type=Path)
parser.add_argument("package", type=Path)
parser.add_argument("--block-gas-limit", type=int, required=True)
parser.add_argument("--clock", type=int)
parser.add_argument("--callee", type=Path, nargs=2, action="append", default=[])
parser.add_argument("--first", action="store_true")
parser.add_argument("--tactics")
parser.add_argument("--runs", type=int)
parser.add_argument("--apart", action="store_true")
parser.add_argument("--no-estimates", action="store_true")
parser.add_argument("--library", type=lambda x: int(x, 16))
parser.add_argument("--since", type=Path)
parser.add_argument("--only")
parser.add_argument("--part")
args = parser.parse_args()
short = args.since or args.only or args.part
if short and FAULT == "whole-only":
    raise SystemExit("the options for the short way were used")
if args.only and args.only not in METHODS[args.source.read_text().splitlines()[0].removeprefix("contract ")]:
    raise SystemExit("unknown method")
source, package, limit = args.source.read_text(), args.package, args.block_gas_limit
GAS = 40_000_000 if FAULT == "expensive" else 50_000
START, SIZE = 4, 20  # length of the dispatcher and of one method
LIBRARY = bytes.fromhex("5f35600101")
digest = lambda data: sha256(data).hexdigest()

def values(source, key):
    return [x.removeprefix(key + " ") for x in source.splitlines() if x.startswith(key + " ")]

name, = values(source, "contract")
KINDS = METHODS[name]
NAMES = [m for m in KINDS if m != "constructor"]
blind = False

def finish(code, **data):
    if FAULT == "contradiction" and code == 3:
        data["status"] = "verified"
    print(json.dumps(data))
    raise SystemExit(code)

def reject(reason, method=None, **more):
    global blind
    if ACCEPT is not None and not blind:
        count = int(STORE.read_text()) + 1 if STORE.exists() else 1
        STORE.write_text(str(count))
        blind = count == ACCEPT
    if blind or short and FAULT in ("nothing-open", "theorem"):
        return
    if FAULT == "elsewhere" and args.only:
        method = next(m for m in NAMES if m != args.only)
    if FAULT == "crash":
        raise SystemExit(1)
    if FAULT in ("unsupported", "hints"):
        reason = FAULT
    if FAULT == "wrong-method" and method in NAMES:
        method = NAMES[NAMES.index(method) - 1]
    finish(3, status="rejected", reason=reason,
           open=[] if FAULT == "silent" else [dict(method=method, goal="implied by the source", line=1, **more)])

def read(package):
    return [bytes.fromhex((package / f).read_text().strip()[2:]) for f in ("creation.hex", "runtime.hex")]

def compile(source, created, choice=b""):
    """JUMPDEST, PUSH9 with a hash of the method's source line, PUSH0 SLOAD OR, a call or padding, SSTORE STOP."""
    runtime = bytes.fromhex("5f355000")
    for method, kinds in METHODS[values(source, "contract")[0]].items():
        if method != "constructor":
            line, = (x for x in source.splitlines() if x.startswith(method.split("(")[0] + ":"))
            if FAULT == "drops-require":
                line = line.replace("require n != 7, ", "")
            runtime += bytes.fromhex("5b68") + sha256(line.encode()).digest()[:9] + bytes.fromhex(
                "5f5417" + ("f1600057" if "external-call" in kinds else "5b5b5b5b") + "5500")
    runtime += b"".join(created) + choice
    return bytes.fromhex("6001600255") + runtime, runtime

# Rebuild every callee from its source. The last one in the list may need the ones before it.
known, bound = {{}}, []
for path, folder in args.callee:
    text = path.read_text()
    contract, = values(text, "contract")
    known[contract] = compile(text, [known[c][0] for c in values(text, "creates")])
    images = read(folder)
    bound.append(dict(contract=contract, sourceSha256=digest(text.encode()),
                      creationSha256=digest(images[0]), runtimeSha256=digest(images[1])))
    if tuple(images) != known[contract]:
        reject("callee")
missing = {{*values(source, "calls"), *values(source, "creates")}} - known.keys()
if missing:
    reject("callee")
if "invariant" not in source:
    reject("condition")
saved = json.loads((package / "hints.json").read_text()) if args.action == "verify" else {{}}
runs, place = (saved.get("runs"), int(saved["placement"]["address"], 16) if "placement" in saved else None) if saved else (args.runs, args.library)
if FAULT == "deaf":
    runs = None
# The end of the code depends on the options: a number, or the address of the library with a call and its check.
choice = b"" if runs is None else bytes([0x5b] * runs)
if place is not None:
    choice += bytes.fromhex("73") + place.to_bytes(20) + bytes.fromhex("fa600057")
creation, runtime = compile(source, [known[c][0] for c in values(source, "creates") if c in known], choice)
if FAULT == "crowded" and args.action == "build" and not args.apart:
    raise SystemExit("this contract is only proved with a slot for each field")
if args.action == "build":
    package.mkdir()
    if place is not None:
        (package / "library").mkdir()
        for k in ("creation", "runtime"):
            (package / f"library/{{k}}.hex").write_text("0x" + LIBRARY.hex())
        (package / "library/source.hence").write_text("contract Shared")
        (package / "library/hints.json").write_text(json.dumps(dict(
            name="Shared", methods=[dict(signature="solve(uint256)")],
            requires=[dict(signature="solve(uint256)", law=[] if FAULT == "whole-domain" else [["<", ["arg", 0], 2**200]])],
            **{{k: dict(size=len(LIBRARY), sha256=digest(LIBRARY)) for k in ("creation", "runtime")}})))
    (package / "source.hence").write_text(source)
    (package / "creation.hex").write_text("0x" + creation.hex())
    (package / "runtime.hex").write_text("0x" + runtime.hex())
    (package / "abi.json").write_text("[]")
    image = lambda code: dict(size=len(code), sha256=digest(code))
    calls = [dict(pc=START + SIZE * i + 14) for i, m in enumerate(NAMES) if "external-call" in KINDS[m] and FAULT != "no-calls"]
    (package / "hints.json").write_text(json.dumps(dict(runtime=image(runtime), creation=image(creation), fail=0, calls=calls, methods=[
        dict(signature=m, entry=START + SIZE * i, gas=dict(max=GAS, calls=0, paths=1)) for i, m in enumerate(NAMES)],
        **(dict(runs=runs) if runs is not None else {{}}),
        **(dict(placement=dict(address=f"{{place:#042x}}")) if place is not None else {{}}))))
    if place is not None:
        hints = json.loads((package / "hints.json").read_text())
        hints["calls"].append(dict(pc=len(runtime) - 4))
        (package / "hints.json").write_text(json.dumps(hints))
else:
    expected = creation, runtime
    creation, runtime = read(package)
    hints = json.loads((package / "hints.json").read_text())
    if not hints:
        reject("hints")
    elif [hints[k]["sha256"] for k in ("creation", "runtime")] != [digest(creation), digest(runtime)]:
        raise SystemExit("the suite left stale hints")
    elif not creation.endswith(runtime):
        reject("bytes")
    elif creation[:5] != expected[0][:5] and not short:
        reject("condition", "constructor")
    elif runtime != expected[1] and not missing:
        differ = [i for i, (a, b) in enumerate(zip(runtime, expected[1])) if a != b]
        if args.since:
            # A path that the other version has as well is left out, also if it is wrong.
            old = bytes.fromhex((args.since / "runtime.hex").read_text().strip()[2:])
            differ = [i for i in differ if runtime[i] != old[i]]
        if args.only:
            differ = [i for i in differ if START <= i and NAMES[min((i - START) // SIZE, len(NAMES) - 1)] == args.only]
        if short and not differ:
            finish(4, status="partial")
        first = differ[0]
        # The code of a created contract follows the methods. Blame the last one for it.
        reject("condition", None if first < START else NAMES[min((first - START) // SIZE, len(NAMES) - 1)])
    if (package / "abi.json").read_text() != "[]":
        reject("bytes")
    if place is not None:
        if not (package / "library").exists():
            reject("callee")
        elif [digest(bytes.fromhex((package / f"library/{{k}}.hex").read_text().strip()[2:])) for k in ("creation", "runtime")] != [
                hints["placement"][k]["sha256"] if k in hints["placement"] else digest(LIBRARY) for k in ("creation", "runtime")]:
            raise SystemExit("the suite left stale hints for the library")
        elif "runtime" in hints["placement"]:
            # an open condition of the library, or of the contract that asks it
            reject("callee", "solve(uint256)", contract="Sample" if FAULT == "blames-caller" else "Shared")
    for row in hints.get("methods", ()):
        if row["gas"]["max"] < GAS:
            reject("gas", row["signature"])
if limit < GAS + 53_000 and FAULT != "expensive":
    reject("gas", NAMES[0])
if short and FAULT != "theorem":
    finish(4, status="partial")
rows = [entry(m, GAS, 0 if FAULT == "uncounted" else kinds.count("external-call"), [dict(kind=k, condition="stated", line=1) for k in kinds + ["abi"]])
        for m, kinds in KINDS.items()]
if FAULT == "no-call":
    for row in rows:
        row.pop("example", None)
if FAULT == "extra-revert":
    rows[1]["reverts"].append(dict(kind="require", condition="registry is full", line=None))
if FAULT == "moved" and args.action == "verify":
    rows[1]["gas"] += 1
if FAULT == "cheap":
    rows[1]["gas"] = 100
premises = [dict(zip(("assumption", "method", "condition"), x.split(": ")), contract=source.split("contract ")[-1].split()[0], line=1 + source.splitlines().index("assumption " + x)) for x in values(source, "assumption")]
if FAULT == "unplaced-premise":
    premises = [{{k: v for k, v in x.items() if k != "line"}} for x in premises]
if FAULT == "premise":
    premises.append(dict(assumption="Separate", method="", condition="separate keys"))
if FAULT == "hidden-premise":
    premises = premises[1:]
libraries = [dict(contract="Sample", name="Shared", address=f"{{place:#042x}}", sourceSha256=digest(b"contract Shared"),
                  creationSha256=digest(LIBRARY), runtimeSha256=digest(LIBRARY), calls=1, bounds="" if FAULT == "unlimited-library" else "stated",
                  depth="stated", methods=[dict(signature="solve(uint256)", gas=9, bounds=["a < 2^200"])])] if place is not None else []
deployment = [dict(contract="Sample", callee="Shared", condition="stated") for _ in libraries]
if libraries and FAULT in ("whole-domain", "hidden-bound"):
    libraries[0]["methods"][0]["bounds"] = []
if libraries and FAULT == "missing-bounds":
    del libraries[0]["methods"][0]["bounds"]
if FAULT == "unbound-library":
    libraries = []
if FAULT == "unexplained-library":
    deployment = []
if FAULT == "unbound":
    bound = bound[1:]
asks = dict(asks=dict(signature="spend(uint256)", arguments=[1]) if FAULT != "silent-library" else None) if libraries else {{}}
changed = dict({{"narrow": dict(histories="transactions"), "empty": dict(example=None), "any-creation": dict(creations=""),
                 "no-clock": dict(clock=None), "axiom": dict(axioms=["sorryAx"]), "unexplained": dict(uncalled=None)}}.get(FAULT, dict(example=dict(arguments=[], value=0, time=0, sender=1) | asks)))
said = report(source.encode(), creation, runtime, limit, rows[0], rows[1:], clock=args.clock, callees=bound, premises=premises,
              libraries=libraries, deployment=deployment, solvers=["an answer for " + args.action],
              tactics=None if FAULT == "unnamed-tactics" and args.action == "verify" else args.tactics or "compiled") | changed
if args.apart:
    said["storage"]["asked"] = True
finish(0, **said)
'''
# Proves a claim if the source credits `give` and the claim says so.
PROVER = '''
import argparse, json, re
from hashlib import sha256
from pathlib import Path
FAULT = {fault!r}
parser = argparse.ArgumentParser()
parser.add_argument("source", type=Path)
parser.add_argument("--json", action="store_true")
parser.add_argument("--package", type=Path)
parser.add_argument("--block-gas-limit", type=int)
parser.add_argument("--clock", type=int)
parser.add_argument("--tactics")
args = parser.parse_args()
path = args.source
limits = dict(blockGasLimit=args.block_gas_limit + (FAULT == "more-gas"), clock=64 if FAULT == "timed" else args.clock) if args.package else {{}}
hashes = {{f"{{k}}Sha256": sha256(bytes.fromhex((args.package / f"{{k}}.hex").read_text().strip()[2:])).hexdigest()
          for k in ("creation", "runtime")}} if args.package and FAULT != "unbound" else None
claims = path.read_text()
source = (path.parent / re.match('import "(.*)"', claims)[1]).read_text()
good = FAULT == "gullible" or "limit += amount" in claims and "give: limit += amount" in source
print(json.dumps([dict(name="Grows", contract="Sample", claims=[], status="proved" if good else "open", open=[] if good else [1],
                       assumptions=[dict(name="Kind", method="ask()", condition="x > 0")] if FAULT == "premise" else [],
                       **(dict(package=hashes | limits) if hashes else {{}}))]))
raise SystemExit(3 * (not good))
'''
SOURCE = "contract Sample\ninvariant total = supply\nspend: limit -= amount\ngive: limit += amount\n"
COIN = "contract Coin\ninvariant sum = supply\nmove: balance -= amount\n"
SHOP = "contract Shop\ncalls Coin\ncreates Sample\nassumption Positive: price(): price > 0\ninvariant open\nsell: pay\nopen: create\n"
STALE = dict(name="other", expect="stale", replace=["invariant", "new invariant"])


class Gate(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.enterContext(patch.object(core_suite, "ROOT", self.root))
        self.commit = self.enterContext(patch.object(core_suite, "revision", return_value="one commit"))
        self.log = self.enterContext(contextlib.redirect_stdout(io.StringIO()))
        (self.root / ".work").mkdir()
        for name, text in dict(Sample=SOURCE, Coin=COIN, Shop=SHOP).items():
            (self.root / f"{name}.hence").write_text(text)
        self.case = dict(source="Sample.hence",
                         methods={"constructor": [], "spend(uint256)": ["debit"], "give(uint256)": []},
                         gasFloor={"comment": "storage", "spend(uint256)": 5000, "give(uint256)": 5000},
                         edits=[dict(name="credit", expect="stale", replace=["-=", "+="]),
                                dict(name="refuse 7", expect="undeclared", method="give(uint256)",
                                     replace=["give: ", "give: require n != 7, "]),
                                dict(name="no invariant", expect="refused", replace=["invariant total", "total"])],
                         opcodes=[["SSTORE", "TSTORE"], ["OR", "XOR"]])
        self.data = dict(blockGasLimit=2**24,
                         milestones=[dict(id="sample", title="Sample", ready=True, cases=[self.case])])

    def engine(self, fault=None, accept=None):
        path, store = self.root / "engine.py", self.root / "store"
        store.unlink(missing_ok=True)
        methods = {Path(c["source"]).stem: c["methods"] for m in self.data["milestones"] for c in m["cases"]}
        path.write_text(ENGINE.format(tools=str(Path(__file__).parent), fault=fault, accept=accept, store=str(store), methods=methods))
        return sys.executable, "-B", str(path)

    def add_shop(self):
        """A contract that calls one verified contract, creates another and trusts a third."""
        coin = dict(source="Coin.hence", methods={"constructor": [], "move(uint256)": ["debit"]},
                    gasFloor={"move(uint256)": 5000}, opcodes=[],
                    edits=[dict(name="credit", expect="stale", replace=["-=", "+="])])
        shop = dict(source="Shop.hence", callees={"Coin": "Coin.hence", "Sample": "Sample.hence"},
                    creates={"Sample": "open()"}, premises=[dict(assumption="Positive", method="price()", condition="price > 0")],
                    methods={"constructor": [], "sell(uint256)": ["external-call"], "open()": []},
                    gasFloor={"sell(uint256)": 5000}, opcodes=[],
                    edits=[dict(name="give away", expect="stale", replace=["pay", "free"])])
        self.data["milestones"].append(dict(id="shop", title="Shop", ready=True, cases=[coin, shop]))
        return shop

    def run_suite(self, fault=None, accept=None, **kwargs):
        # One job keeps the order of the controls, which ACCEPT counts.
        core_suite.run(self.data, driver=self.engine(fault, accept), **{"jobs": 1, **kwargs})

    def rejected(self):
        return re.findall(r"^Rejected '(.*)' \(", self.log.getvalue(), re.M)

    def test_honest_engine(self):
        self.run_suite()
        self.assertEqual(list((self.root / ".work").iterdir()), [])

    def every_control(self, expected, **kwargs):
        """Wrongly accept each control in turn."""
        self.run_suite(accept=0, **kwargs)
        names = self.rejected()
        self.assertEqual(sorted(names), sorted(expected))
        for i, name in enumerate(names, 1):
            with self.subTest(name), self.assertRaises(core_suite.Failure) as failure:
                self.run_suite(accept=i, **kwargs)
            self.assertEqual(str(failure.exception), f"negative control '{name}' was accepted")

    def common(self, *methods):
        return ["runtime only stops", "runtime only reverts", "runtime only is invalid",
                *(f"{m} {word}" for m in methods for word in ("reverts", "is invalid")),
                "gas limit below a stated bound", "runtime differs from the installed code", "missing hints",
                "abi.json lists another function"]

    def sample_controls(self):
        methods = "constructor", "spend(uint256)", "give(uint256)"
        return [*self.common(*methods), "credit", "refuse 7", "no invariant", "SSTORE replaced by TSTORE",
                "OR replaced by XOR", *(f"{m} claims too little gas" for m in methods[1:])]

    def test_every_control_must_be_rejected(self):
        self.every_control(self.sample_controls())

    def test_every_callee_control_must_be_rejected(self):
        self.add_shop()
        self.data["milestones"][-1]["cases"].reverse()
        # Leave out the controls of Coin, a case of its own.
        with patch.object(core_suite, "run_case", side_effect=lambda case, *args, run=core_suite.run_case, **more:
                          run(case, *args, **more) if case["source"] == "Shop.hence" else ([], 0)):
            self.every_control([
                *self.common("constructor", "sell(uint256)", "open()"), "give away", "sell(uint256) claims too little gas",
                "failed call 1 is ignored",
                *(f"created Sample {word}" for word in ("reverts", "is invalid")),
                *(f"callee {name} {fault}" for name in ("Coin", "Sample")
                  for fault in ("is missing", "reverts", "differs from its source"))], only="shop")

    def long_case(self):
        self.case["long"], self.case["edits"][0]["method"] = True, "spend(uint256)"

    def test_a_long_contract_proves_only_what_a_control_changes(self):
        self.run_suite("whole-only")
        names = self.rejected()
        self.long_case()
        self.run_suite()
        said = self.log.getvalue()
        self.assertEqual(self.rejected(), names * 2)
        for name, way in {"credit": "spend(uint256)", "refuse 7": "give(uint256)", "SSTORE replaced by TSTORE": "changed paths",
                          "spend(uint256) reverts": "changed paths", "give(uint256) claims too little gas": "changed paths"}.items():
            self.assertRegex(said, rf"Rejected '{re.escape(name)}' \(\w+, short way: {re.escape(way)}\)")
        # The constructor has no short way, and the first check never takes one.
        self.assertIn("Rejected 'constructor reverts' (condition)", said)
        full = re.search(r"Sample.hence is a long contract: (\d+) of (\d+) checks prove only what they change. All others run in full: (.*)", said)
        self.assertEqual(full[3], "the package, no invariant, constructor reverts, constructor is invalid, gas limit below a stated bound, "
                                  "runtime differs from the installed code, missing hints, abi.json lists another function")
        self.assertEqual(int(full[2]) - int(full[1]), 8)

    def test_the_list_of_controls(self):
        """It works for a milestone that is not ready, runs no control and says what each of them alters."""
        self.long_case()
        self.add_shop()
        self.run_suite()
        expected, told = self.rejected(), len(self.log.getvalue())
        self.data["milestones"][0]["ready"] = False
        for name in ("sample", "shop"):
            self.run_suite(only=name, listing=True)
        said = self.log.getvalue()[told:]
        self.assertNotIn("Rejected", said)
        self.assertNotIn("+ verify", said)
        rows = [m[1] for m in re.finditer(r"^ *\d+  (?:short|full )  (.*?)(?:  \| .*)?$", said, re.M)]
        self.assertEqual([x for x in rows if x != "the package"], expected)
        self.assertRegex(said, r"short  spend\(uint256\) reverts  \| \d+ bytes of the runtime from 5 to \d+\n")
        self.assertRegex(said, r"full   constructor is invalid  \| 2 bytes of the creation code from 0 to 1\n")
        self.assertRegex(said, r"short  refuse 7  \| another contract with (\d+) instead of \1 bytes\n")
        self.assertRegex(said, r"sample has \d+ checks. None of them ran. This decides about no milestone.")
        self.assertEqual(list((self.root / ".work").iterdir()), [])

    def test_a_control_alone(self):
        self.long_case()
        self.data["milestones"][0]["ready"] = False
        self.run_suite(only="sample", listing="refuse 7")
        self.assertEqual(self.rejected(), ["refuse 7"])
        self.assertRegex(self.log.getvalue(), r"sample has \d+ checks. 1 of them ran. This decides about no milestone.")
        with self.assertRaisesRegex(core_suite.Failure, "no control of sample has 'nobody' in its name"):
            self.run_suite(only="sample", listing="nobody")
        with self.assertRaisesRegex(core_suite.Failure, "'refuse 7' was accepted"):
            self.run_suite("nothing-open", only="sample", listing="refuse 7")
        # An edit that does not reach the code is found without a proof of the control.
        self.case["edits"][1]["name"] = "same code"
        with self.assertRaisesRegex(core_suite.Failure, "'same code' did not change the code"):
            self.run_suite("drops-require", only="sample", listing=True)

    def test_every_control_of_a_long_contract_must_be_rejected(self):
        self.long_case()
        self.every_control(self.sample_controls())

    def test_faults_of_the_short_way(self):
        self.long_case()
        for fault, message in {"nothing-open": "was accepted", "theorem": "was accepted", "elsewhere": "without an open condition"}.items():
            with self.subTest(fault), self.assertRaisesRegex(core_suite.Failure, message):
                self.run_suite(fault)
        # The changed contract is compiled and one method of it proved. This is no theorem either.
        self.case["edits"][0], self.case["edits"][1] = self.case["edits"][1], self.case["edits"][0]
        with self.assertRaisesRegex(core_suite.Failure, "still speaks of a theorem"):
            self.run_suite("theorem")

    def test_parallel_controls(self):
        self.add_shop()
        self.run_suite()
        names = self.rejected()
        self.log.seek(0)
        self.log.truncate()
        self.run_suite(jobs=4)
        self.assertCountEqual(self.rejected(), names)
        # The failure of one control must stop the gate, also between others that pass.
        with self.assertRaisesRegex(core_suite.Failure, "without an open condition"):
            self.run_suite("wrong-method", jobs=4)

        started = []

        def task(n):
            started.append(n)
            if n == 1:
                raise core_suite.Failure("second")
            time.sleep(0.01)

        with self.assertRaisesRegex(core_suite.Failure, "second"):
            core_suite.parallel([lambda n=n: task(n) for n in range(200)], 1)
        self.assertLess(len(started), 200)

    def test_one_milestone(self):
        self.add_shop()
        self.data["milestones"][0]["ready"] = False
        self.run_suite(only="shop")
        self.assertNotIn("refuse 7", self.rejected())
        for name, message in (("sample", "gate stays closed"), ("absent", "unknown milestone")):
            with self.assertRaisesRegex(core_suite.Failure, message):
                self.run_suite(only=name)

    def long_milestone(self):
        self.add_shop()
        self.case["variants"] = [dict(runs=1), dict(runs=2, library=f"{7:#042x}")]
        self.data["milestones"][0]["cases"].append(self.data["milestones"].pop()["cases"][0])

    def test_parts_of_other_processes(self):
        """Parts run on their own. Each must list the checks in the same order, whatever its hash seed is."""
        code = ("import test_core_suite as t; g = t.Gate('test_parts'); g.setUp(); g.long_milestone(); "
                "g.run_suite(only='sample', part=(1, 1000)); text = g.log.getvalue(); g.doCleanups(); print(text)")
        said = {re.search(r"^Part 1/1000 .*, list \w{16}\.", subprocess.run(
            [sys.executable, "-B", "-c", code], cwd=Path(__file__).parent, env={**os.environ, "PYTHONHASHSEED": str(seed)},
            capture_output=True, text=True, check=True).stdout, re.M)[0] for seed in range(6)}
        self.assertEqual(len(said), 1, said)

    def test_parts(self):
        """The parts of a milestone cover each of its checks once, and none of them says that it passed."""
        self.long_milestone()
        real, seen = core_suite.parallel, []
        # The first check of each package prints nothing, so count the calls as well.
        with patch.object(core_suite, "parallel", lambda tasks, jobs: (seen.append(len(tasks)), real(tasks, jobs))):
            def run(**kwargs):
                self.log.seek(0)
                self.log.truncate()
                seen.clear()
                self.run_suite(only="sample", **kwargs)
                return self.rejected(), sum(seen), self.log.getvalue()

            names, count, said = run()
            self.assertIn("Passed sample", said)
            for total in 1, 3, count + 1:
                found, ran = [], 0
                for k in range(1, total + 1):
                    some, n, said = run(part=(k, total))
                    self.assertNotIn("Passed", said)
                    self.assertIn(f"Part {k}/{total} of sample: {n} of {count} checks succeeded", said)
                    found, ran = found + some, ran + n
                self.assertEqual((sorted(found), ran), (sorted(names), count))
        for options in (["--part", "1/2"], ["--ready", "--part", "1/2"], *(["--milestone", "token", "--part", x] for x in ("0/2", "3/2", "2", "1/0")),
                        *(["--first", "--part", x] for x in ("1/1", "1/11", "4/3"))):
            with (self.subTest(options), patch.object(sys, "argv", ["core_suite", *options]), contextlib.redirect_stderr(io.StringIO()) as said,
                  self.assertRaises(SystemExit)):
                core_suite.main()
            self.assertIn("--part takes K/N", said.getvalue())
        for options in (["--packages", "x"], ["--milestone", "token", "--packages", "x"], ["--milestone", "token", "--build"], ["--ready", "--build", "--packages", "x"],
                        ["--milestone", "token", "--build", "--packages", "x", "--part", "1/2"], ["--first", "--packages", "x", "--part", "1/3"]):
            with (self.subTest(options), patch.object(sys, "argv", ["core_suite", *options]), contextlib.redirect_stderr(io.StringIO()) as said,
                  self.assertRaises(SystemExit)):
                core_suite.main()
            self.assertIn("--packages needs --milestone", said.getvalue())

    def builds(self):
        """The unaltered sources that were built, in the order of the log."""
        return re.findall(r"^\+ .* build " + re.escape(str(self.root)) + r"/(\w+\.hence) \S+/built-\w+/package ", self.log.getvalue(), re.M)

    def said(self, **kwargs):
        self.log.seek(0)
        self.log.truncate()
        self.run_suite(only="sample", **kwargs)
        return self.log.getvalue()

    def family(self):
        """One milestone with a contract and its two callees, each a case of its own."""
        self.add_shop()
        self.data["milestones"][0]["cases"] += self.data["milestones"].pop()["cases"]

    def test_a_run_builds_each_source_once(self):
        """A contract with a case of its own is not built again as a callee."""
        self.family()
        self.run_suite()
        self.assertEqual(sorted(self.builds()), ["Coin.hence", "Sample.hence", "Shop.hence"])
        self.log.seek(0)
        self.log.truncate()
        # Several cases at a time wait for the package that one of them builds.
        self.run_suite(first=True, jobs=3)
        self.assertEqual(sorted(self.builds()), ["Coin.hence", "Sample.hence", "Shop.hence"])
        # Another limit of block times is another theorem.
        self.data["milestones"][0]["cases"][-1]["clock"] = 40
        self.log.seek(0)
        self.log.truncate()
        self.run_suite(first=True)
        self.assertEqual(sorted(self.builds()), ["Coin.hence", "Coin.hence", "Sample.hence", "Sample.hence", "Shop.hence"])

    def test_the_complete_proof_of_a_long_contract_is_a_part_of_its_own(self):
        """Part 1 has nothing else, the other parts have the rest, and together they have each check once."""
        self.long_milestone()
        whole = [self.said(part=(1, 1))]
        self.case["long"] = True
        whole.append(self.said(part=(1, 1)))
        for total in (2, 3, 5):
            texts = [self.said(part=(k, total)) for k in range(1, total + 1)]
            found = [re.search(r"^Part \S+ of sample: (\d+) of (\d+) checks succeeded, list (\w{16})\.", x, re.M).groups() for x in texts]
            with self.subTest(total):
                self.assertEqual(len({x[1:] for x in found}), 1, "the parts divide different lists")
                self.assertEqual(found[0][0], "1")
                self.assertEqual(sum(int(x[0]) for x in found), int(found[0][1]))
                self.assertNotIn("Rejected", texts[0])
                rejected = [re.findall(r"^Rejected '(.*?)'", x, re.M) for x in texts[1:]]
                self.assertCountEqual(sum(rejected, []), re.findall(r"^Rejected '(.*?)'", whole[1], re.M))
                counts = [int(x[0]) for x in found[1:]]
                self.assertLessEqual(max(counts) - min(counts), 2, "the rest is divided unevenly")
        for n in range(1, 9):
            for apart in (False, True):
                for i in range(40):
                    for full in (False, True):
                        self.assertEqual(sum(core_suite.belongs((k, n), i, full, apart) for k in range(1, n + 1)), 1)

    def test_stored_packages(self):
        """The parts take the packages of one call. Together they have every check, and none of them builds an unaltered source."""
        self.family()
        self.said()
        names, store = self.rejected(), self.root / "stored"
        text = self.said(packages=store, build=True)
        self.assertEqual(sorted(self.builds()), ["Coin.hence", "Sample.hence", "Shop.hence"])
        made, = re.findall(r"^Packages of sample: 3 built and verified, digest (\w{16})\. ", text, re.M)
        self.assertNotIn("Passed", text)
        before, found, lists = core_suite.content(store), [], set()
        for k in 1, 2, 3:
            text = self.said(packages=store, part=(k, 3))
            self.assertEqual(self.builds(), [])
            found += self.rejected()
            lists |= set(re.findall(rf"^Part {k}/3 of sample: .*, list (\w{{16}})\. Packages (\w{{16}})\. Only all", text, re.M))
        self.assertEqual(sorted(found), sorted(names))
        self.assertEqual({p for _, p in lists}, {made})
        self.assertEqual(len(lists), 1)
        self.assertEqual(core_suite.content(store), before, "a part has changed the stored packages")
        with self.assertRaisesRegex(core_suite.Failure, "is not empty"):
            self.said(packages=store, build=True)
        # Without shared packages a part says so.
        self.assertRegex(self.said(part=(2, 1000)), r"list \w{16}\. Packages built by this part\. Only all")

    def test_no_packages_after_a_failure(self):
        """If one source is not proved, the call fails, and no part can use what the others have left."""
        self.family()
        (self.root / "Coin.hence").write_text(COIN.replace("invariant", "note"))
        store = self.root / "stored"
        with self.assertRaisesRegex(core_suite.Failure, "build rejected a valid input: condition"):
            self.said(packages=store, build=True)
        with self.assertRaisesRegex(core_suite.Failure, "holds no packages"):
            self.said(packages=store, part=(1, 2))

    def stored(self):
        """Packages of one call, with functions that change their list and that expect a part to fail."""
        store = self.root / "stored"
        good, = re.findall(r"digest (\w{16})", self.said(packages=store, build=True))
        whole = json.loads((store / "packages.json").read_text())

        def fails(message, part=(2, 1000)):
            with self.assertRaisesRegex(core_suite.Failure, message):
                self.said(packages=store, part=part)

        def listed(change):
            data = json.loads(json.dumps(whole))
            change(data)
            (store / "packages.json").write_text(json.dumps(data))

        return store, store / whole["packages"]["Sample.hence"]["folder"], good, fails, listed

    def test_wrong_stored_packages(self):
        """Every part notices a package that differs from the list, from its source or from the limits, and one that is missing."""
        self.family()
        store, folder, _, fails, listed = self.stored()
        for name in "runtime.hex", "creation.hex", "source.hence", "hints.json", "abi.json":
            with self.subTest(name):
                old = (folder / name).read_text()
                (folder / name).write_text(old + " ")
                fails("Sample.hence is not the one that was built")
                (folder / name).write_text(old)
        (folder / "other").write_text("")
        fails("Sample.hence is not the one that was built")
        (folder / "other").unlink()
        self.said(packages=store, part=(2, 1000))
        listed(lambda data: data["packages"].pop("Coin.hence"))
        fails("lack Coin.hence")
        listed(lambda data: data.update(blockGasLimit=2**23))
        fails("another block gas limit")
        listed(lambda data: None)
        # Another commit can have another engine.
        self.commit.return_value = "another commit"
        fails("verified at one commit, this is another commit")
        self.commit.return_value = "one commit"
        source = self.root / "Sample.hence"
        source.write_text(SOURCE + "\n")
        fails("Sample.hence has another source")
        source.write_text(SOURCE)
        (store / "packages.json").unlink()
        fails("holds no packages")

    def test_forged_stored_packages(self):
        """If the list was changed too, the parts show another digest, and the one that verifies the package again fails."""
        store, folder, good, fails, listed = self.stored()

        def update(**row):
            listed(lambda data: data["packages"]["Sample.hence"].update(row))

        # Images, hints and the list agree with each other, but not with the source.
        old = {name: (folder / name).read_text() for name in ("creation.hex", "runtime.hex", "hints.json")}
        creation, runtime = (core_suite.read_hex(folder / f"{k}.hex") for k in ("creation", "runtime"))
        other = runtime.replace(bytes.fromhex("5b5b5b5b5500"), bytes.fromhex("5b5b5b5a5500"), 1)
        self.assertNotEqual(other, runtime)
        core_suite.write_image(folder, runtime=other, creation=creation.replace(runtime, other))
        update(files=core_suite.content(folder))
        text = self.said(packages=store, part=(1000, 1000))
        self.assertRegex(text, r"Packages \w{16}\. ")
        self.assertNotIn(good, text)
        fails("verify rejected a valid input", (1, 1000))
        for name, text in old.items():
            (folder / name).write_text(text)

        # The second verification is compared with the report of build.
        report = json.loads((store / "packages.json").read_text())["packages"]["Sample.hence"]["report"]
        update(report=report | {"storage": dict(queries="1", bound="0")})
        self.assertNotIn(good, self.said(packages=store, part=(1000, 1000)))
        fails("reports differ", (1, 1000))
        # Without a change the same part passes.
        listed(lambda data: None)
        self.said(packages=store, part=(1, 1000))

    def test_first(self):
        """The unaltered sources of the ready milestones, and nothing that has to be rejected. A long contract goes in parts."""
        self.add_shop()

        def said(fault=None, **kwargs):
            self.log.seek(0)
            self.log.truncate()
            self.run_suite(fault, first=True, **kwargs)
            text = self.log.getvalue()
            self.assertEqual(self.rejected(), [])
            self.assertNotIn("Passed", text)
            return re.findall(r"^(Verified|Nothing is open in part \S+ of the paths of) \S+, milestone (\w+)", text, re.M), text

        found, text = said()
        self.assertEqual(found, [("Verified", x) for x in ("sample", "shop", "shop")])
        self.assertIn("3 sources, without the controls", text)
        with self.assertRaisesRegex(core_suite.Failure, "no ready milestone has a long contract"):
            said(part=(1, 3))
        with self.assertRaises(core_suite.Failure):
            said("extra-revert")
        self.case["long"] = True
        found, text = said(jobs=4)
        self.assertEqual(found, [("Verified", "shop")] * 2)
        self.assertRegex(text, r"Left out: \S+, a long contract")
        found, text = said(part=(2, 3))
        self.assertEqual(found, [("Nothing is open in part 2/3 of the paths of", "sample")])
        self.assertNotIn("Left out", text)
        with self.assertRaisesRegex(core_suite.Failure, "still speaks of a theorem"):
            said("theorem", part=(1, 3))
        found, text = said(without=["shop"], part=(1, 3))
        self.assertEqual(found, [("Nothing is open in part 1/3 of the paths of", "sample")])
        self.assertIn("Left out: milestone shop", text)
        for options, message in ((dict(without=["sample"], part=(1, 3)), "no ready milestone has a long contract"), (dict(without=["shops"]), "unknown milestone shops")):
            with self.assertRaisesRegex(core_suite.Failure, message):
                said(**options)
        with (patch.object(sys, "argv", ["core_suite", "--milestone", "token", "--without", "gas"]), contextlib.redirect_stderr(io.StringIO()) as told,
              self.assertRaises(SystemExit)):
            core_suite.main()
        self.assertIn("--without belongs to --first", told.getvalue())
        self.data["milestones"][0]["ready"] = False
        found, text = said()
        self.assertEqual(found, [("Verified", "shop")] * 2)

    def test_variants(self):
        self.case["variants"] = [dict(runs=1), dict(runs=2, library=f"{7:#042x}")]
        methods = "constructor", "spend(uint256)", "give(uint256)"
        self.every_control([
            *self.common(*methods), "credit", "refuse 7", "no invariant", "SSTORE replaced by TSTORE",
            "OR replaced by XOR", *(f"{m} claims too little gas" for m in methods[1:]),
            "credit, runs 1", f"credit, runs 2, library {7:#042x}",
            *(f"library {x}" for x in ("stops", "reverts", "is invalid", "subtracts instead of adding",
                                       "at another address", "is missing")), "failed library call 1 is ignored"])
        self.run_suite("whole-domain")
        for fault, message in (("hidden-bound", "bounds"), ("missing-bounds", "bounds"),
                               ("deaf", "did not change the code"), ("unbound-library", "report binds the libraries"),
                               ("unlimited-library", "how far the library was proved"), ("silent-library", "in which the library answers"),
                               ("unexplained-library", "needs of the account of the library"), ("blames-caller", "for a fault in")):
            with self.subTest(fault), self.assertRaisesRegex(core_suite.Failure, message):
                self.run_suite(fault)

    def test_properties(self):
        (self.root / "Claims.hence").write_text('import "Sample.hence"\nproperty Grows of Sample { limit += amount }\n')
        self.case["edits"].append(dict(name="debit twice", expect="stale", replace=["give: limit +=", "give: limit -="]))
        self.case["properties"] = dict(source="Claims.hence", broken=["debit twice"],
                                       false=[dict(name="it falls", replace=["+=", "-="])])

        def suite(fault):
            (self.root / "prover.py").write_text(PROVER.format(fault=fault))
            with patch.object(core_suite, "PROVER", (sys.executable, "-B", str(self.root / "prover.py"))):
                self.run_suite()

        suite(None)
        self.assertLessEqual({"it falls", "property after 'debit twice'"}, set(self.rejected()))
        for fault, message in (("gullible", "'it falls' was accepted"), ("premise", "under other premises"),
                               ("unbound", "not proved for the bytes"), ("more-gas", "not proved for the bytes"),
                               ("timed", "not proved for the bytes")):
            with self.subTest(fault), self.assertRaisesRegex(core_suite.Failure, message):
                suite(fault)
        (self.root / "Claims.hence").write_text('import "Coin.hence"\nproperty Grows of Coin { limit += amount }\n')
        path = self.root / "milestones.json"
        path.write_text(json.dumps(self.data))
        with self.assertRaisesRegex(core_suite.Failure, "is about another source"):
            core_suite.load(path)

    def test_callees_and_premises(self):
        shop = self.add_shop()
        for fault, message in {"premise": "has the premises", "hidden-premise": "has the premises", "unplaced-premise": "does not declare",
                               "unbound": "binds different callees", "no-calls": "no check of an external call",
                               "uncounted": "does not count its calls"}.items():
            with self.subTest(fault=fault), self.assertRaisesRegex(core_suite.Failure, message):
                self.run_suite(fault, only="shop")
        shop["creates"] = {"Coin": "open()"}
        with self.assertRaisesRegex(core_suite.Failure, "creation code of Coin"):
            self.run_suite(only="shop")

    def test_faulty_engines(self):
        for fault, message in {
            "crash": "ended with an error", "contradiction": "contradicts",
            "unsupported": "before its fault was checked", "hints": "before its fault was checked",
            "silent": "without an open condition", "wrong-method": "without an open condition",
            "drops-require": "did not change the code", "expensive": "no gas bound", "cheap": "storage alone costs",
            "extra-revert": "reverts for", "moved": "reports differ", "premise": "has the premises",
            "axiom": "unexpected axioms", "narrow": "covers only these histories: transactions",
            "empty": "so the theorem may be empty", "any-creation": "which creations the theorem covers",
            "no-call": "does not say whether a call", "unexplained": "does not explain why the example",
            "unnamed-tactics": "how the tactics ran",
        }.items():
            with self.subTest(fault=fault), self.assertRaisesRegex(core_suite.Failure, message):
                self.run_suite(fault)

    def test_same_theorem(self):
        """Counters in the names of native evaluations do not matter, their number and all else does.
        Why no fields share a slot, only build knows."""
        ax = "_private._stdin.0._native.native_decide.ax"
        said = dict(theorem="Certificate.verified", tactics="compiled", solvers=["q1"], axioms=["propext"],
                    storage=dict(shared=[], asked=True, apart=["pay()"]),
                    native=[f"{ax}_164_64", f"{ax}_3", "Certificate.spec.parsed._native.native_decide.ax_1_1"])
        again = dict(said, tactics="interpreted", solvers=["q2", "q3"], storage=dict(shared=[]),
                     native=[f"{ax}_164_69", f"{ax}_4", "Certificate.spec.parsed._native.native_decide.ax_1_1"])
        self.assertTrue(core_suite.same(said, again))
        # A build may suggest tighter limits that would allow packing. The package still
        # proves the original bounds and layout, which verify must reproduce.
        closer = [dict(limits=[dict(line=3, power=128), dict(line=4, power=128)], slots=[["high", "low"]])]
        suggested = dict(said, storage=dict(shared=[], closer=closer))
        self.assertTrue(core_suite.same(suggested, again))
        self.assertFalse(core_suite.same(suggested, dict(again, storage=dict(shared=closer[0]["slots"]))))
        self.assertFalse(core_suite.same(suggested, dict(again, storage=dict(shared=[], bound="changed"))))
        for change in (dict(native=again["native"][:2]), dict(native=again["native"] + [f"{ax}_5"]),
                       dict(native=again["native"][:2] + ["Certificate.other._native.native_decide.ax_1_1"]),
                       dict(axioms=["propext", "sorryAx"]), dict(theorem="Certificate.member"),
                       dict(storage=dict(shared=[["last", "total"]]))):
            with self.subTest(change=change):
                self.assertFalse(core_suite.same(said, dict(again, **change)))

    def test_gas_target(self):
        self.case["gasBelow"] = {"comment": "baseline", "spend(uint256)": 50_001}
        self.run_suite()
        self.case["gasBelow"]["spend(uint256)"] = 50_000
        with self.assertRaisesRegex(core_suite.Failure, "the target is below 50000"):
            self.run_suite()

    def test_a_slot_for_each_field(self):
        """The option goes to every build of the case. Only build says that it was used, and that is no difference."""
        self.case["apart"] = True
        self.run_suite("crowded")
        del self.case["apart"]
        with self.assertRaisesRegex(core_suite.Failure, "build ended with an error"):
            self.run_suite("crowded")

    def test_clock(self):
        self.case["clock"] = 64
        self.run_suite()
        with self.assertRaisesRegex(core_suite.Failure, "block times to None bits, expected 64"):
            self.run_suite("no-clock")

    def test_imports(self):
        files = {"main.hence": '// Main\n import "lib/b.hence"\nimport "a.hence" // twice\n\ncontract Main\nimport "c"\n',
                 "a.hence": "contract A\n", "lib/b.hence": 'import "../a.hence"\ncontract B\n',
                 "loop.hence": 'import "loop.hence"\n', "root.hence": 'import "/a.hence"\n'}
        (self.root / "lib").mkdir()
        for name, text in files.items():
            (self.root / name).write_text(text)
        self.assertEqual(core_suite.joined(self.root / "main.hence"),
                         'contract A\n\n\ncontract B\n\n// Main\n\n\n\ncontract Main\nimport "c"\n')
        for name in "loop.hence", "root.hence":
            with self.assertRaisesRegex(core_suite.Failure, "circular or absolute"):
                core_suite.joined(self.root / name)

    def test_what_two_runs_may_differ_in(self):
        said = {"theorem": "t", "axioms": ["propext"], "native": ["ax_1"], "solvers": ["q_1"], "tactics": "compiled", "storage": {"shared": []}}
        self.assertTrue(core_suite.same(said, said | {"native": ["ax_2"], "solvers": ["q_2", "q_3"], "tactics": "interpreted"}))
        for key, value in (("theorem", "u"), ("axioms", ["propext", "other"])):
            self.assertFalse(core_suite.same(said, said | {key: value}))

    def test_expected_reverts(self):
        listed = {"constructor": {"abi"}, "spend(uint256)": {"abi", "debit", "undefined"}, "give(uint256)": {"debit"}}
        reason = [dict(kind="undefined", because="total > 0"), dict(kind="debit", methods=["give"], because="nothing is taken")]
        case = dict(self.case, impossible=reason)
        self.assertEqual(core_cases.compare(case, listed), [("spend(uint256)", "debit")])
        for change in (dict(impossible=reason[:1]), dict(impossible=reason[1:]),
                       dict(impossible=[*reason, dict(kind="require", because="no condition")]),
                       dict(impossible=[reason[0], dict(reason[1], methods=["give", "spend"])]),
                       dict(impossible=[*reason, reason[0]]),
                       dict(methods={**self.case["methods"], "give(uint256)": ["require"]}),
                       dict(methods={"constructor": []})):
            with self.subTest(change), self.assertRaises(core_suite.Failure):
                core_cases.compare(case | change, listed)

    def test_a_reason_that_is_called_impossible(self):
        """A random call finds it if it can happen after all, also one that only a late block time makes possible."""
        spec = json.loads((Path(__file__).resolve().parents[1] / "tests/core/spec/Token.json").read_text())
        honest = {"transfer(address,uint256)": ["debit"], "balanceOf(address)": []}
        self.assertIsNone(core_cases.doubt((spec, honest, None, 1, 0)))
        self.assertRegex(core_cases.doubt((spec, honest | {"transfer(address,uint256)": []}, None, 20, 0)),
                         r"^transfer\(address,uint256\) fails for debit, which the case calls impossible, after ")
        late = dict(name="late", signature="late()", view=True, payable=False, inputs=[], outputs=[{"abi": "uint256", "type": "uint"}],
                    body=[{"op": "return", "line": 1, "values": [["add", ["ctx", "time"], 2**64]]}])
        spec["methods"].append(late)
        self.assertIsNone(core_cases.doubt((spec, {"late()": []}, 64, 1, 0)))
        self.assertIn("late() fails for result-width", core_cases.doubt((spec, {"late()": []}, None, 20, 0)))

    @unittest.skipUnless(LEAN, "needs --lean")
    def test_reasons_with_a_call(self):
        source = "tests/core/small/Halved.hence"
        calls = core_reasons.stored()[source]
        debit, total = sorted(calls["reasons"])
        self.assertEqual(core_reasons.replay(source, calls), [])
        # One unit too many for the holder is not too many for the total, and nobody shows a reason without a failure.
        for args in calls["reasons"][debit]["call"]["args"], [0]:
            changed = copy.deepcopy(calls)
            changed["reasons"][total]["call"]["args"] = args
            self.assertEqual(core_reasons.replay(source, changed), [f"{source}: the call does not show '{total}'"])

        def report(*labels, late=(), moments=()):
            rows = [dict(line=int(x.split("line ")[1].split(",")[0]), kind=x.split(", ")[2].split(":")[0], condition=x.split(": ", 1)[1],
                         undecided=True, backwards=x in late) for x in labels]
            rows.append(dict(line=None, kind="abi", condition="ether is sent", undecided=False, backwards=False))
            return dict(constructor=dict(reverts=[]), methods=[dict(signature="take(uint256)", reverts=rows)], moments=list(moments))

        self.assertIsNone(core_reasons.compare(source, report(debit, total)))
        self.assertIn("leaves out what can occur", core_reasons.compare(source, report(debit)))
        width = "take(uint256), line 17, result-width: 2 * n does not fit uint256 in result"
        self.assertIn("no call is known", core_reasons.compare(source, report(debit, total, width)))
        self.assertIsNone(core_reasons.compare("examples/core/Pot.hence", report(width)))
        # Nobody knows whether this reason can occur. It counts neither as lost nor as shown.
        with patch.object(core_reasons, "stored", lambda: {source: calls | {"unknown": {width: "nobody has tried"}}}):
            self.assertIsNone(core_reasons.compare(source, report(debit, total, width)))
            self.assertIsNone(core_reasons.compare(source, report(debit, total)))
            self.assertIn("leaves out what can occur", core_reasons.compare(source, report(debit, width)))
        # The stored call has a field above the block time only if the report names this field.
        table, _, n = calls["reasons"][debit]["call"]["state"][0]
        self.assertGreater(n, calls["reasons"][debit]["call"]["ctx"]["time"])
        self.assertIsNone(core_reasons.compare(source, report(debit, total, late=[debit], moments=[table])))
        self.assertIn("block times never decrease", core_reasons.compare(source, report(debit, total, late=[debit])))

    @unittest.skipUnless(LEAN, "needs --lean")
    def test_which_part_of_a_line_has_failed(self):
        """The reasons that are true where a call fails, and no others of this line."""
        with TemporaryDirectory() as tmp:
            source = Path(tmp) / "Parts.hence"
            source.write_text("""contract Parts {
  entity Holder(who: address) { units: uint64 }
  state start, end, total: uint256
  invariant sum(Holder.units) == total
  external view part() = if now < end then (now - start) / (end - start) else 0
  external put(n: UInt, m: UInt) {
    require n > 0 require m > 0
    Holder(caller).units = ?
    total += n
  }
  external two(n: UInt, m: UInt) { total -= n Holder(caller).units -= m }
}
""")
            spec, rows = core_reasons.read(source)

        def why(name, args=(), time=0, **state):
            state = {("Holder.units" if k == "units" else k, (0,) if k == "units" else ()): v for k, v in state.items()}
            call = dict(state=state, ctx=dict(sender=0, self=7, value=0, balance=0, time=time), args=list(args), answers=[])
            name = next(k for k in rows if k.startswith(name))
            return {label.split(": ", 1)[1].split(" when ")[0] for label in core_reasons.shown(spec, rows, name, call)}

        before, order, zero = ("now < start, so the difference is undefined", "end < start, so the difference is undefined",
                               "end - start == 0, so the quotient is undefined")
        self.assertEqual(why("part", time=3, start=5, end=9), {before})
        self.assertEqual(why("part", time=3, start=5, end=4), {before, order})
        self.assertEqual(why("part", time=9, start=5, end=4), set())
        self.assertNotIn(zero, why("part", time=3, start=5, end=5))
        self.assertEqual(why("put", (0, 0)), {"n <= 0"})
        self.assertEqual(why("put", (1, 0)), {"m <= 0"})
        self.assertEqual(why("put", (2**64, 1)), {"no value of Holder(caller).units satisfies the invariants"})
        self.assertEqual(why("two", (1, 1)), {"total at entry does not cover all debits, here n",
                                              "Holder(caller).units at entry does not cover all debits, here m"})
        self.assertEqual(why("two", (1, 2), units=1, total=1), {"Holder(caller).units at entry does not cover all debits, here m"})

    @unittest.skipUnless(LEAN, "needs --lean")
    def test_every_failure_has_a_reason(self):
        """The lists are complete, and the theorem says so. If a call fails without a reason, the interpreter is wrong."""
        for name in ("tests/core/small/NextY", "tests/core/small/Jar", "tests/core/small/Drawings", "tests/core/small/Written",
                     "tests/core/unseen/adapted/WrappedEther", "examples/core/uniswap/Exchange", "examples/core/ThreePool"):
            spec, rows = core_reasons.read(f"{name}.hence")
            failed = 0
            for method in rows:
                draw, entry = core_reasons.reach.Draw(spec, 1, 64), core_reasons.reach.entry(spec, method)
                for _ in range(200):
                    if call := draw.call(entry):
                        end, run = core_reasons.reach.start(spec, entry, call, draw.reply, draw.guest)
                        failed += end[0] == "fail"
                        self.assertTrue(end[0] != "fail" or core_reasons.reach.blamed(rows[method][1], end, run), (name, method, end, call))
            self.assertGreater(failed, 10, name)

    def test_missing_engine(self):
        with self.assertRaisesRegex(core_suite.Failure, "ended with an error"):
            core_suite.run(self.data, driver=(sys.executable, "-B", str(self.root / "absent.py")))

    def test_pending_milestone_blocks_release(self):
        self.data["milestones"].append(dict(id="later", title="Later", ready=False, cases=[]))
        with self.assertRaisesRegex(core_suite.Failure, "gate stays closed"):
            self.run_suite()
        self.run_suite(ready_only=True)

    def test_small_sources_are_marked(self):
        marks = core_small.sources().values()
        self.assertEqual({mark for mark, _ in marks}, {"VERIFIED", "OPEN", "REFUSED"})
        self.assertTrue(all((mark == "REFUSED") == (reason is not None) for mark, reason in marks))
        formulas = {mark for mark, _ in core_small.sources(core_small.ROOT / "tests/core/formulas").values()}
        self.assertTrue({"VERIFIED"} <= formulas <= {"VERIFIED", "OPEN", "REFUSED"}, formulas)
        with TemporaryDirectory() as tmp, patch.object(core_small, "ROOT", Path(tmp)):
            small = Path(tmp, "tests/core/small")
            small.mkdir(parents=True)
            (small / "A.hence").write_text("// VERIFIED\ncontract A {}\n")
            (small / "B.hence").write_text("contract B {}\n")
            (small / "C.hence").write_text("// VERIFIED\ncontract C {}\n")
            Path(tmp, ".work").mkdir()
            # The run names B and goes on with C, but it does not pass.
            with (patch.object(core_small, "attempt", return_value=(True, None, "verified")), patch.object(sys, "argv", ["core_small"]),
                  contextlib.redirect_stdout(io.StringIO()) as said, self.assertRaisesRegex(SystemExit, "^unmarked: B$")):
                core_small.main()
            self.assertEqual([x.split()[0] for x in said.getvalue().splitlines()], ["B", "A", "C"])
            # Two parts have every source once, and only the part with B fails.
            for part, names, fault in ("1/2", ["A", "C"], "^0$"), ("2/2", ["B"], "^unmarked: B$"):
                with (patch.object(core_small, "attempt", return_value=(True, None, "verified")), patch.object(sys, "argv", ["core_small", "--part", part]),
                      contextlib.redirect_stdout(io.StringIO()) as said, self.assertRaisesRegex(SystemExit, fault)):
                    core_small.main()
                self.assertEqual([x.split()[0] for x in said.getvalue().splitlines()], names)
            # A part that does not exist or has no source is a mistake in the call, and no success.
            for part in "0/2", "3/2", "4/4", "2", "1/0", "":
                with (self.subTest(part), patch.object(sys, "argv", ["core_small", "--part", part]),
                      contextlib.redirect_stderr(io.StringIO()), self.assertRaisesRegex(SystemExit, "^2$")):
                    core_small.main()

    def test_lines_of_premises(self):
        with TemporaryDirectory() as tmp:
            source, base = Path(tmp, "Shop.hence"), Path(tmp, "Base.hence")
            source.write_text("contract Shop {\n  assumption Positive of Feed { price() > 0 }\n}\n")
            base.write_text("contract Base {\n\n  assumption Positive of Feed { price() > 0 }\n}\n")
            row = dict(assumption="Positive", method="price()", condition="0 < price()")
            check = lambda **more: core_suite.check_premises([row | dict(contract="Shop") | more], [row], {"Shop": source})
            check(line=2)
            check(line=3, file=str(base))
            for more in {}, dict(line=3), dict(line=2, contract="Other"), dict(line=2, file=str(base)), dict(line=2, file="none"), *(
                    dict(line=x) for x in (0, 1, 4, "2", True, None)):
                with self.subTest(more), self.assertRaisesRegex(core_suite.Failure, "does not declare the assumption Positive"):
                    check(**more)
            with self.assertRaisesRegex(core_suite.Failure, "has the premises"):
                check(line=2, condition="0 <= price()")

    def test_fields_without_a_slot(self):
        with TemporaryDirectory() as tmp:
            source = Path(tmp, "Till.hence")
            source.write_text("contract Till {\n  state a, b, sum: UInt\n  invariant a + b == sum\n}\n")
            row = dict(contract="Till", table="b", line=3, condition="a + b == sum")
            check = lambda **more: core_suite.check_computed([row | more], {"Till": source}, {"Till": {"a": {}, "sum": {}}})
            check()
            for line in 0, 1, 2, 4, 5, "3", True, None:
                with self.assertRaisesRegex(core_suite.Failure, "is no invariant about b"):
                    check(line=line)
            for more, message in (dict(contract="Shop"), "is no invariant about b"), (dict(table="c"), "is no invariant about c"), (
                    dict(condition=""), "does not say what determines b"), (dict(table="a"), "a computed, but it has a slot"):
                with self.assertRaisesRegex(core_suite.Failure, message):
                    check(**more)

    def test_missing_solver(self):
        said = {"status": "rejected", "reason": "condition", "open": [{"method": None, "goal": "x < y"}]}
        self.assertEqual(core_suite.outcome("verify", 3, json.dumps(said)), said)
        # Hence/Core/Tactic/Solver.lean writes this next to a goal that stays open.
        said["open"].append({"method": None, "goal": "no proof\nZ3 was needed and did not start with `python3 scripts/solver_server.py`"})
        with self.assertRaisesRegex(core_suite.Failure, "rejected without Z3"):
            core_suite.outcome("verify", 3, json.dumps(said))
        self.assertIn("Z3 was needed and did not start", (Path(__file__).resolve().parents[1] / "Hence/Core/Tactic/Solver.lean").read_text())

    def test_small_sources_do_what_their_marks_say(self):
        # The verdict of the engine, and whether a source with this mark may have it.
        verified, wrong, other = (True, None, ""), (False, "condition", ""), (False, "layout", "")
        cases = ("VERIFIED", verified, True), ("VERIFIED", wrong, False), ("REFUSED condition", wrong, True), \
                ("REFUSED condition", verified, False), ("REFUSED condition", other, False), \
                ("REFUSED condition", (False, None, "no answer"), False)
        for mark, verdict, good in cases:
            with self.subTest(mark=mark, verdict=verdict), TemporaryDirectory() as tmp, \
                    patch.object(core_small, "ROOT", Path(tmp)), patch.object(sys, "argv", ["core_small.py"]), \
                    patch.object(core_small, "attempt", lambda source, seconds: verdict), \
                    contextlib.redirect_stdout(io.StringIO()):
                small = Path(tmp, "tests/core/small")
                small.mkdir(parents=True)
                (small / "A.hence").write_text(f"// {mark}\ncontract A {{}}\n")
                with self.assertRaises(SystemExit) as end:
                    core_small.main()
                self.assertEqual(end.exception.code == 0, good)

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
                       lambda m, c: m.update(ready=False, missing="a migration check"),
                       lambda m, c: m.update(ready=False, missing=[]),
                       lambda m, c: c.update(impossible=[{"kind": "debit", "because": ""}]),
                       lambda m, c: c.update(impossible=[{"kind": "gas", "because": "never"}]),
                       lambda m, c: c.update(clock=0),
                       lambda m, c: c["methods"].pop("constructor"),
                       lambda m, c: c["methods"].update(spend=["registry"]),
                       lambda m, c: c.update(gasBelow={"absent()": 1}),
                       lambda m, c: c.update(gasFloor={"comment": "none"}),
                       lambda m, c: c.update(gasFloor={"constructor": 1}),
                       lambda m, c: c["edits"].pop(0), lambda m, c: c["edits"].pop(1),
                       lambda m, c: c["edits"][1].update(method="absent()"),
                       lambda m, c: c["edits"][0].update(replace=["absent", "other"]),
                       lambda m, c: c["edits"][0].update(replace=["amount", "amount"]),
                       lambda m, c: m["cases"].append(c), lambda m, c: c.update(callees={"Coin": "Coin.hence"}),
                       lambda m, c: c.update(callees={"Sample": "Sample.hence"}),
                       lambda m, c: c.update(creates={"Coin": "give(uint256)"}),
                       lambda m, c: c.update(premises=[{"endpoint": "Oracle"}]),
                       lambda m, c: c.update(long="yes"), lambda m, c: c.update(apart="yes"),
                       lambda m, c: c.update(estimates="yes"),
                       # The edit under "stale" does not say in which method the bytes are wrong now.
                       lambda m, c: c.update(long=True),
                       lambda m, c: (c.update(long=True, upgradeable={}), c["edits"][0].update(method="spend(uint256)")),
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

    def test_an_altered_image_keeps_the_places_of_the_constructor(self):
        """The checker wants the data of a PUSH at each of them. Otherwise it refuses the code without following it."""
        # JUMPDEST, CALLER, PUSH2 0000, EQ, STOP, JUMPDEST, PUSH1 00, STOP
        code = bytes.fromhex("5b33610000" "1400" "5b600000")
        hints = {"places": {"owner": {"code": [[3, 2]]}, "rate": {"code": [[9, 1, 7]]}, "total": {"entry": 0, "field": 0}}}
        pushes = core_suite.filled(hints)
        self.assertEqual(pushes, {2, 8})
        self.assertEqual(core_suite.filled({}), set())
        for body, expected in (core_suite.STOP, "00fe610000fefe5b6000fe"), (b"\x5f\xfd", "5ffd610000fefe5b6000fe"):
            self.assertEqual(core_suite.whole(code, body, pushes), bytes.fromhex(expected))
        with self.assertRaisesRegex(core_suite.Failure, "into the first 3 bytes"):
            core_suite.whole(code, core_suite.REVERT, pushes)
        for entry, body, expected in ((0, core_suite.STOP, "5b00610000" "1400" "5b600000"),      # there is room before the place
                                      (0, core_suite.REVERT[1:], "5b336100005ffd" "5b600000"),   # the body comes behind it
                                      (7, core_suite.STOP, "5b33610000" "1400" "5b600000")):
            self.assertEqual(core_suite.patch(code, entry, body, pushes).hex(), expected)
        with self.assertRaisesRegex(core_suite.Failure, "too short"):
            core_suite.patch(code, 0, core_suite.REVERT, pushes)
        # JUMPDEST, STOP, PUSH1 00, STOP, STOP, STOP
        with self.assertRaisesRegex(core_suite.Failure, "ends before the field"):
            core_suite.patch(bytes.fromhex("5b006000000000"), 0, core_suite.REVERT, {2})

    def test_a_store_can_hit_the_lock(self):
        """Only then an altered store explains a call that comes while other methods are open."""
        lock = {"slot": 0}
        # PUSH0 SSTORE, then PUSH1 01 SSTORE, then PUSH1 5f SSTORE
        for code, hit in ("5f55", True), ("600155", False), ("605f55", False), ("5f5d", False):
            self.assertEqual(core_suite.overwritten(bytes.fromhex(code), lock), hit)
        self.assertFalse(core_suite.overwritten(bytes.fromhex("5f55"), None))
        self.assertFalse(core_suite.overwritten(bytes.fromhex("5f55"), {"slot": 1}))

    def test_an_image_with_the_same_code_is_the_same_package(self):
        """All altered packages come from write_image. If it spoiled them itself, they would be rejected without their fault."""
        # STOP, JUMPDEST, STOP, JUMPDEST
        code, start = bytes.fromhex("005b005b"), b"\xf3"
        folder = self.root / "image"
        folder.mkdir()
        hints = dict(methods=[dict(signature="f()", entry=1, gas=dict(max=70))], cuts=[dict(id="a", pc=1, law=[["<", 1, 2]]), dict(id="b", pc=3)],
                     loops=[dict(cut="b", price=9)], layout=dict(entries=[1]), creation=dict(runtimeOffset=1), runtime={})
        for name, image in dict(creation=start + code, runtime=code).items():
            core_suite.write_hex(folder / f"{name}.hex", image)
            hints[name] |= dict(size=len(image), sha256=sha256(image).hexdigest())
        (folder / "hints.json").write_text(json.dumps(hints))

        def written(runtime, spare=0):
            core_suite.write_image(folder, spare, creation=start + runtime, runtime=runtime)
            self.assertEqual([core_suite.read_hex(folder / f"{k}.hex") for k in ("creation", "runtime")], [start + runtime, runtime])
            return json.loads((folder / "hints.json").read_text())

        self.assertEqual(written(code), hints)
        # Another byte changes the two hashes, and a head that is gone takes its loop along.
        for other, left in (bytes.fromhex("015b005b"), hints), (bytes.fromhex("005b0000"), hints | dict(cuts=hints["cuts"][:1], loops=[])):
            self.assertEqual(written(other), left | dict(
                creation=dict(runtimeOffset=1, size=5, sha256=sha256(start + other).hexdigest()), runtime=dict(size=4, sha256=sha256(other).hexdigest())))
        self.assertEqual(written(code, 3)["methods"], [dict(signature="f()", entry=1, gas=dict(max=73))])

    def test_an_empty_image_keeps_the_jump_destinations(self):
        """The hints of a loop name one. If it is gone, the checker refuses the hints and never sees the code."""
        # JUMPDEST, PUSH2 5b5b, POP, STOP, JUMPDEST, STOP
        code = bytes.fromhex("5b615b5b50005b00")
        for body, expected in (core_suite.STOP, "00fefefefefe5bfe"), (core_suite.REVERT, "5f5ffdfefefe5bfe"):
            self.assertEqual(core_suite.whole(code, body), bytes.fromhex(expected))

    def test_images_with_a_wrong_lock(self):
        # test the lock, take it for a window, put the old value back, release it
        code = bytes.fromhex("5f5c80600757" "60025f5d" "805f5d" "5f5f5d00")
        sites = [{"pc": 1, "op": "tload"}, {"pc": 9, "op": "tstore", "value": 2},
                 {"pc": 12, "op": "tstore", "value": "entry"}, {"pc": 15, "op": "tstore", "value": 0}]
        lock = {"slot": 0, "windows": [[2, ["a"]], [3, ["b"]]], "sites": sites}
        images = core_suite.unlocked(code, lock)
        self.assertEqual({k: v.hex() for k, v in images.items()}, {
            "there is no lock": "5f5b80600757" "5b5b5b5b" "805f5d" "5b5b5b00",
            "the entry at 1 ignores the lock": "5f5b80600757" "60025f5d" "805f5d" "5f5f5d00",
            "the lock is released early at 9": "5f5c80600757" "60005f5d" "805f5d" "5f5f5d00",
            "the lock at 9 leaves other methods open, 2 to 1": "5f5c80600757" "60015f5d" "805f5d" "5f5f5d00",
            "the lock at 9 leaves other methods open, 2 to 3": "5f5c80600757" "60035f5d" "805f5d" "5f5f5d00",
            "the lock of the outer call is released at 12": "5f5c80600757" "60025f5d" "5f5f5d" "5f5f5d00",
            "the lock is not released at 15": "5f5c80600757" "60025f5d" "805f5d" "5b5b5b00"})
        # A constructor that this contract runs calls nobody, so an open lock is no fault then.
        early = images.keys() - core_suite.unlocked(code, lock, calls=False).keys()
        self.assertEqual(early, {"the lock is released early at 9"})
        for site in ({"pc": 2, "op": "tload"}, {"pc": 9, "op": "tload"}, {"pc": 9, "op": "tstore", "value": 1}):
            with self.assertRaises(core_suite.Failure):
                core_suite.unlocked(code, lock | {"sites": [site]})

    def test_the_old_lock_value_can_lie_on_the_stack(self):
        # a call result, a jump if it is zero, then the store of the value that lies below
        lock = {"slot": 0, "windows": [], "sites": [{"pc": 7, "op": "tstore", "value": "entry"}]}
        images = core_suite.unlocked(bytes.fromhex("905f14" "600957" "5f5d00" "5b00"), lock)
        self.assertEqual(images["the lock of the outer call is released at 7"].hex(), "9015" "600957" "5f5f5d00" "5b00")
        # no comparison to shorten, a jump target between, a later use of the stack
        for code in ("9050905060" "095f5d00", "5f14" "5b600957" "5f5d00", "5f14" "60095790" "5f5d5000"):
            code = bytes.fromhex(code)
            site = {"pc": code.index(0x5d), "op": "tstore", "value": "entry"}
            with self.assertRaises(core_suite.Failure):
                core_suite.unlocked(code, lock | {"sites": [site]})

    def test_an_unsupported_step_must_be_the_named_one(self):
        answer = {"status": "rejected", "reason": "unsupported", "open": [{"method": "a()", "goal": "pc 9: a call while other methods are open"}]}
        with patch.object(core_suite, "invoke", return_value=answer):
            core_suite.reject(None, "x", reasons={"unsupported"}, methods=["a()"], step="while other methods")
            with self.assertRaises(core_suite.Failure):
                core_suite.reject(None, "x", reasons={"unsupported"}, methods=["a()"], step="a loop")

    def test_a_report_about_an_upgrade_hides_nothing(self):
        case = dict(upgrade={"from": "Old", "method": "upgradeTo(address)"})
        said = dict(case["upgrade"], gas=9, trust="the owner can name any code", example=dict(arguments=[], sender="0x01"))
        kept = [dict(contract="Old", callee="New", condition="the account keeps its code")]
        core_suite.check_versions(dict(upgrade=said, deployment=kept), case)
        core_suite.check_versions({}, {})
        for report, message in [
                (dict(upgrade=said), "needs of the account with the new code"),
                (dict(upgrade=said, deployment=[dict(kept[0], condition="")]), "needs of the account with the new code"),
                (dict(upgrade=said, deployment=[dict(kept[0], contract="Other")]), "needs of the account with the new code"),
                (dict(upgrade=dict(said, example=None), deployment=kept), "'upgrade' is incomplete"),
                (dict(upgrade=dict(said, example=dict(arguments=[])), deployment=kept), "no upgrade is known to succeed"),
                (dict(upgrade=dict(said, trust=""), deployment=kept), "'upgrade' is incomplete"),
                ({}, "as 'upgrade'"), (dict(upgrade=said, deployment=kept, upgradeable=dict(trust="all")), "as 'upgradeable'")]:
            with self.subTest(message), self.assertRaisesRegex(core_suite.Failure, message):
                core_suite.check_versions(report, case)

    def test_images_with_a_wrong_upgrade(self):
        seat, slot = "5f19605f1c", "74" + (1 << 160 | 4).to_bytes(21).hex()
        first = "8060a01c60011015" "5f5f60245f60245f5f37" "60a01c60011016" "3d5f5f3e3d5ffd5b005b50" "543318606457" + seat + "55603a56"
        second = "8060a01c600118" "5f1960601c16600160a11b01" "5f" + slot + "55" + slot + "55" + seat + "5500"
        images = core_suite.upgrading(bytes.fromhex(first), {"version": 1, "move": None})
        self.assertEqual({k: self.changes(first, v) for k, v in images.items()}, {
            "the old code goes on after an upgrade": {5: 2},
            "a next version that does not take over is accepted": {24: 0x17},
            "the next version gets fewer bytes than it needs": {11: 0x23},
            "an upgrade lasts for one transaction": {47: 0x5d},
            "an upgrade is written to another slot": {45: 0x60},
            "a failed upgrade keeps its writes": {31: 0xf3},
            "others than the authority can upgrade": {38: 0x10}})
        images = core_suite.upgrading(bytes.fromhex(second), {"move": {"method": "upgradeTo(address)"}})
        self.assertEqual({k: self.changes(second, v) for k, v in images.items()}, {
            "the migration can run twice": {5: 2, 6: 0x10},
            "the migration does not say that it ran": {71: 0},
            "the migration stops after its first write": {43: 0},
            "the migration writes a slot that no field has": {41: 0x84},
            "the migration keeps the old number": {16: 0xa0},
            "the migration cuts the address of the code": {10: 0x61}})
        # Another compiler choice: small slots, and the new word is computed after the check of the caller.
        near = first.replace("543318606457" + seat, "543318606457" + "600160a01b01" + seat)
        self.assertEqual(self.changes(near, core_suite.upgrading(bytes.fromhex(near), {"version": 1, "move": None})[
            "others than the authority can upgrade"]), {38: 0x10})
        near = second.replace(slot, "6003")
        images = core_suite.upgrading(bytes.fromhex(near), {"move": {"method": "upgradeTo(address)"}})
        self.assertEqual(self.changes(near, images["the migration writes a slot that no field has"]), {21: 0x83})
        self.assertEqual(self.changes(near, images["the migration stops after its first write"]), {23: 0})
        # A long slot can be put together from two short literals.
        for high in "6001", "80":
            near = second.replace(slot, "6004" + high + "60a01b17")
            images = core_suite.upgrading(bytes.fromhex(near), {"move": {"method": "upgradeTo(address)"}})
            self.assertEqual(self.changes(near, images["the migration writes a slot that no field has"]), {21: 0x84})
        with self.assertRaisesRegex(core_suite.Failure, "no pushed slot"):
            core_suite.upgrading(bytes.fromhex(second.replace(slot, "5f54")), {"move": {"method": "upgradeTo(address)"}})
        self.assertEqual(core_suite.upgrading(bytes.fromhex(first), {}), {})
        for code, hints, message in ((second, {"version": 1}, "fits 0 places"),
                                     (first, {"move": {"method": "upgradeTo(address)"}}, "no migration")):
            with self.assertRaisesRegex(core_suite.Failure, message):
                core_suite.upgrading(bytes.fromhex(code), hints)

    def changes(self, code, image):
        code = bytes.fromhex(code)
        self.assertEqual(len(code), len(image))
        return {i: new for i, (old, new) in enumerate(zip(code, image)) if old != new}

    def test_opcode_replacement_skips_data(self):
        self.assertEqual(core_suite.swap(bytes.fromhex("6055556155555555"), "SSTORE", "POP"),
                         bytes.fromhex("6055506155555050"))


class Repository(unittest.TestCase):
    def test_revision(self):
        """A commit, its uncommitted changes, and a snapshot without any commit."""
        with TemporaryDirectory() as tmp, patch.object(core_suite, "ROOT", Path(tmp)):
            def git(*args):
                subprocess.run(["git", "-c", "user.name=x", "-c", "user.email=x@example.org", *args], cwd=tmp, check=True, capture_output=True)

            with patch.dict(os.environ, GIT_CEILING_DIRECTORIES=str(Path(tmp).parent)), self.assertRaisesRegex(core_suite.Failure, "belong to a commit"):
                core_suite.revision()
            git("init", "-q")
            file = Path(tmp) / "engine"
            file.write_text("1")
            git("add", "-A")
            seen = [core_suite.revision()]
            self.assertRegex(seen[0], r"^tree \w{40}$")
            self.assertEqual(core_suite.states(), {seen[0]})
            file.write_text("changed")
            seen.append(core_suite.revision())
            self.assertRegex(seen[1], rf"^{seen[0]} with changes \w{{16}}$")
            self.assertEqual(core_suite.states(), {seen[1]})
            file.write_text("1")
            self.assertEqual(core_suite.revision(), seen[0])
            git("commit", "-qm", "one")
            seen.append(core_suite.revision())
            self.assertRegex(seen[2], r"^\w{40}$")
            # What a snapshot of this commit has stored counts here too, unless something has changed there or here.
            self.assertEqual(core_suite.states(), {seen[0], seen[2]})
            for text in "2", "3":
                file.write_text(text)
                seen.append(core_suite.revision())
                self.assertRegex(seen[-1], rf"^{seen[2]} with changes \w{{16}}$")
                self.assertEqual(core_suite.states(), {seen[-1]})
            git("commit", "-qam", "two")
            seen.append(core_suite.revision())
            self.assertEqual(len(set(seen)), 6)

    def test_checked_in_manifest(self):
        data = core_suite.load()
        self.assertEqual([row["id"] for row in data["milestones"]],
                         ["limits", "token", "slice", "three-pool", "uniswap-v1", "external", "libraries",
                          "upgrade", "reentrancy", "property", "gas"])
        self.assertEqual(data["blockGasLimit"], 2**24)

    def test_a_release_runs_every_milestone(self):
        jobs = {name: commands[:2] for name, commands in beta_ci.SUITES.items() if name in beta_ci.CORE}
        command = beta_ci.ENGINE, (*beta_ci.PY, "untrusted/core_suite.py", "--milestone")
        expected = {}
        for row in core_suite.load()["milestones"]:
            n = beta_ci.PARTS.get(row["id"])
            for k in range(1, (n or 1) + 1):
                job = f"core-{row['id']}" + (f"-{k}" if n else "")
                expected[job] = [command[0], (*command[1], row["id"], *(("--part", f"{k}/{n}", "--packages", f"dist/packages/{row['id']}") if n else ()),
                                              *(("--hours", "5") if job == "core-three-pool-1" else ()))]
        self.assertEqual(jobs, expected)
        # A push runs each ready milestone, of a divided one the second part. The first has only the long proofs.
        ready = {name for name, which in beta_ci.CORE.items()
                 if beta_ci.READY[which[0]] and which[0] not in beta_ci.RELEASE and (len(which) == 1 or which[2].startswith("2/"))}
        self.assertEqual(ready, beta_ci.CORE.keys() & {job for jobs in beta_ci.jobs().values() for job in jobs})

    def test_the_limit_for_a_command_is_an_option(self):
        saved = core_suite.TIMEOUT
        try:
            for options, hours in ([], 3), (["--hours", "5"], 5):
                # One command of the driver, with the limit that main has set.
                def one(data, **kwargs):
                    core_suite.invoke(core_suite.DRIVER, "verify")
                with (patch.object(sys, "argv", ["core_suite", "--milestone", "token", *options]), patch.object(core_suite, "run", one),
                      patch.object(core_suite.core_solvers, "find"), patch.object(core_suite, "load"), contextlib.redirect_stdout(io.StringIO()),
                      patch.object(core_suite.subprocess, "run", side_effect=subprocess.TimeoutExpired("verify", 0)) as start,
                      self.assertRaisesRegex(SystemExit, f"verify exceeded {hours * 3600} seconds")):
                    core_suite.main()
                self.assertEqual(start.call_args.kwargs["timeout"], hours * 3600)
            for hours in "0", "6":
                with (patch.object(sys, "argv", ["core_suite", "--milestone", "token", "--hours", hours]), contextlib.redirect_stderr(io.StringIO()),
                      self.assertRaises(SystemExit)):
                    core_suite.main()
        finally:
            core_suite.TIMEOUT = saved


if __name__ == "__main__":
    unittest.main(argv=[a for a in sys.argv if a != "--lean"])
