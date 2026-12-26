"""Test the runner of the independent round. Use --anvil to replay the rehearsal pair as well.

The pair in tests/core/round has the format of docs/pair-brief.md. Until the
engine exists, a stand-in driver returns contracts compiled by solc from
tests/core/standins. Install solc and Anvil with bench/toolchain.py.
"""
from contextlib import nullcontext
import copy
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory
import unittest

import core_round
from core_round import Failure, encode, encode_all

ROOT = core_round.ROOT
PAIR = ROOT / "tests/core/round"
ANVIL = "--anvil" in sys.argv
NAMES = {"alice": "0x" + "aa" * 20, "zero": "0x" + "00" * 20}

# Returns the packages prepared by the test. FAULT selects one defect.
DRIVER = '''
import json
from pathlib import Path
import shutil
import sys

sys.path.insert(0, {tools!r})
from core_report import entry, report

STORE, FAULT = Path({store!r}), {fault!r}
action, source, package = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3])
assert sys.argv[4:] == ["--block-gas-limit", str(2**24), "--json"], sys.argv
if FAULT == "crash":
    raise SystemExit(1)
if FAULT == "reject":
    print(json.dumps(dict(status="rejected", reason="condition", open=[dict(method="redeem(uint256)", goal="paid <= held", line=47)])))
    raise SystemExit(3)
if action == "build":
    shutil.copytree(STORE / source.stem, package)
    shutil.copy(source, package / "source.hence")
image = lambda name: bytes.fromhex((package / (name + ".hex")).read_text())
abi = json.loads((package / "abi.json").read_text())
rows = [entry("constructor", 2_000_000)]
for item in abi:
    if item["type"] == "function":
        view = item["stateMutability"] == "view"
        rows.append(entry(item["name"] + "(" + ",".join(x["type"] for x in item["inputs"]) + ")",
                          (100 if FAULT == "gas" else 5000) if view else 200_000, 0 if view else 1,
                          [] if view else [dict(kind="external-call", condition="the token fails", line=1)]))
print("Checking", source.name)
print(json.dumps(report((package / "source.hence").read_bytes(), image("creation"), image("runtime"),
                        2**24 + (FAULT == "moved" and action == "verify"), rows[0], rows[1:])))
'''


def words(*values):
    return b"".join(v.to_bytes(32, "big") for v in values)


class Encoding(unittest.TestCase):
    def check(self, kinds, values, expected):
        self.assertEqual(encode_all(kinds, values, NAMES), expected)

    def test_values(self):
        self.check(["uint256", "int128", "bool", "address", "address"], [7, -1, True, "alice", "zero"],
                   words(7, 2**256 - 1, 1, int("aa" * 20, 16), 0))
        self.check(["bytes4", "string"], ["0x01020304", "hi"],
                   words(0x01020304 << 224, 64, 2) + b"hi" + bytes(30))
        self.check(["uint256[2]", "uint8"], [[1, 2], 3], words(1, 2, 3))
        self.check(["uint256[]", "uint8"], [[1, 2], 3], words(64, 3, 2, 1, 2))
        # The dynamic example of the ABI specification, f(uint256,uint32[],bytes10,bytes)
        self.check(["uint256", "uint32[]", "bytes10", "bytes"],
                   [0x123, [0x456, 0x789], "0x" + b"1234567890".hex(), "0x" + b"Hello, world!".hex()],
                   words(0x123, 0x80) + b"1234567890" + bytes(22) + words(0xe0, 2, 0x456, 0x789, 13)
                   + b"Hello, world!" + bytes(19))
        # The nested one, g(uint256[][],string[])
        self.check(["uint256[][]", "string[]"], [[[1, 2], [3]], ["one", "two", "three"]],
                   words(0x40, 0x140, 2, 0x40, 0xa0, 2, 1, 2, 1, 3, 3, 0x60, 0xa0, 0xe0, 3) + b"one" + bytes(29)
                   + words(3) + b"two" + bytes(29) + words(5) + b"three" + bytes(27))
        self.check(["(uint256,string)", "bool"], [[5, ""], False], words(64, 0, 5, 64, 0))

    def test_bad_values(self):
        for kind, value in (("uint8", 256), ("uint8", -1), ("int8", 128), ("uint256", True), ("uint256", "1"), ("bool", 1),
                            ("address", "carol"), ("address", 5), ("bytes4", "0x01"), ("uint256[2]", [1]),
                            ("(uint256,bool)", [1]), ("uint7", 1), ("bytes33", "0x"), ("mapping", 1), ("string", 1)):
            with self.subTest(kind, value=value), self.assertRaises(Failure):
                core_round.dynamic(kind)
                encode(kind, value, NAMES)

    def test_signatures(self):
        self.assertEqual(core_round.arguments("f((uint256,bool[2])[],address)"), ["(uint256,bool[2])[]", "address"])
        self.assertEqual(core_round.arguments("f()"), [])
        for text in ("f", "f(uint)", "f(uint256, bool)", "f(uint256,)", 5):
            with self.subTest(text), self.assertRaises(Failure):
                core_round.arguments(text)


class Submission(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory())) / "pair"
        shutil.copytree(PAIR, self.root)

    def seal(self):
        files = sorted(p for p in self.root.glob("*/*"))
        (self.root / "SHA256SUMS").write_text(
            "".join(f"{core_round.sha(p.read_bytes())}  {p.relative_to(self.root)}\n" for p in files))

    def test_rehearsal_pair(self):
        digest, projects = core_round.submission(PAIR)
        self.assertEqual([p["source"] for p in projects.values()], ["Cellar.hence", "Pledge.hence"])
        self.assertEqual(core_round.submission(PAIR, digest)[0], digest)
        with self.assertRaisesRegex(Failure, "public record"):
            core_round.submission(PAIR, "0" * 64)

    def test_every_list_of_digests(self):
        """A source that is rewritten needs a new digest wherever one is stored."""
        lists = sorted((ROOT / "tests").rglob("SHA256SUMS"))
        self.assertGreaterEqual(len(lists), 4)
        for sums in lists:
            for line in sums.read_text().splitlines():
                digest, name = line.split(maxsplit=1)
                with self.subTest(file=str((sums.parent / name).relative_to(ROOT))):
                    self.assertEqual(core_round.sha((sums.parent / name).read_bytes()), digest)

    def test_an_archive_of_another_state(self):
        """The rehearsal takes the archive in dist. One that was packed before a change of the engine says nothing about it."""
        def packed(files):
            inner, outer = io.BytesIO(), io.BytesIO()
            for out, mode, rows in (inner, "w:gz", files), (outer, "w:gz", None):
                with tarfile.open(fileobj=out, mode=mode) as tar:
                    for name, data in (rows or {"package/npm/engine.tar.gz": inner.getvalue()}).items():
                        info = tarfile.TarInfo(name)
                        info.size = len(data)
                        tar.addfile(info, io.BytesIO(data))
            return outer.getvalue()

        engine = next((core_round.ROOT / "Hence/Core").glob("*.lean")).relative_to(core_round.ROOT)
        files = {f"./{engine}": (core_round.ROOT / engine).read_bytes(), "./python/bin/python3.12": b"not here"}
        core_round.current(packed(files))
        for change, message in (({f"./{engine}": b"older"}, str(engine)), ({"./backend/core/gone.py": b""}, "gone.py")):
            with self.assertRaisesRegex(Failure, "another state .*1 files differ, .*" + re.escape(message)):
                core_round.current(packed(files | change))
        with self.assertRaisesRegex(Failure, "no engine"):
            core_round.current(packed({"./LICENSE": b""}))

    def test_changed_files(self):
        def rename():
            (self.root / "Cellar/Cellar.hence").rename(self.root / "Cellar/My Cellar.hence")
            self.seal()

        def second():
            shutil.copy(self.root / "Cellar/Cellar.hence", self.root / "Cellar/Other.hence")
            self.seal()

        def link():
            (self.root / "Cellar/notes.md").unlink()
            (self.root / "Cellar/notes.md").symlink_to(PAIR / "Cellar/notes.md")

        def without_notes():
            (self.root / "Cellar/notes.md").unlink()
            self.seal()

        def third():
            shutil.copytree(self.root / "Cellar", self.root / "Third")
            self.seal()

        for change in (lambda: (self.root / "Cellar/README.md").write_text("changed"),
                       lambda: (self.root / "Cellar/extra.txt").write_text("extra"),
                       lambda: (self.root / "Cellar/notes.md").unlink(),
                       lambda: (self.root / "SHA256SUMS").write_text("0  ../secret\n"),
                       rename, second, link, without_notes, third):
            shutil.rmtree(self.root)
            shutil.copytree(PAIR, self.root)
            change()
            with self.assertRaises((Failure, AssertionError, OSError)):
                core_round.submission(self.root)

    def test_plan(self):
        plan = json.loads((PAIR / "Pledge/scenarios.json").read_text())
        core_round.check_plan(copy.deepcopy(plan))

        def step(data):
            return data["histories"]["the price falls"][0]

        for change in (lambda d: d.pop("accounts"), lambda d: d.update(comment="x"), lambda d: d["accounts"].append("alice"),
                       lambda d: d["accounts"].append("this"), lambda d: d["accounts"].append("gold"),
                       lambda d: d["tokens"]["gold"].update(carol=1), lambda d: d["tokens"]["gold"].update(alice=-1),
                       lambda d: d["tokens"]["gold"].update(alice=2**256 - 5), lambda d: d.update(histories={}),
                       lambda d: d["contracts"].update(feed=[["price(address)", ["gold"]]]),
                       lambda d: d["deploy"].update(sender="carol"), lambda d: step(d).pop("return"),
                       lambda d: step(d).pop("events"), lambda d: step(d).update(error=[]),
                       lambda d: step(d).update(sender="gold"), lambda d: step(d).update(call="fund"),
                       lambda d: step(d).update(time="1"), lambda d: step(d).update(value=True),
                       lambda d: step(d).update(set={"other": []}), lambda d: step(d).update(tokens={"silver": {}}),
                       lambda d: step(d).update(gas=5), lambda d: step(d).update(events=[[]])):
            data = copy.deepcopy(plan)
            change(data)
            with self.assertRaises(Failure):
                core_round.check_plan(data)

    def test_the_brief(self):
        """The examples of docs/pair-brief.md, and what it says about the fields that can be left out."""
        page = (ROOT / "docs/pair-brief.md").read_text()
        plan = json.loads(re.search(r"```json\n(.*?)```", page, re.S)[1])
        core_round.check_plan(copy.deepcopy(plan))
        call = {"sender": "alice", "call": "sharesOf(address)", "args": ["alice"]}
        good = {**call, "return": [0], "events": []}
        sets = [json.loads(x) for x in re.findall(r'`(\{"feed": .*?\})`', page)]
        self.assertEqual([len(x["feed"]) for x in sets], [1, 0])
        checks = {"views": [["sharesOf(address)", ["alice"], [0]]], "tokens": {"gold": {"alice": 1000}}}
        for step in (good, {**good, **checks}, {**call, "error": []}, {**call, "error": [], **checks}, *({**good, "set": x} for x in sets)):
            core_round.check_plan({**copy.deepcopy(plan), "histories": {"one": [step]}})
        for step in (call, {**call, "return": [0]}, {**call, "events": []}, {**good, "error": []}, {**good, "deploy": plan["deploy"]}):
            with self.assertRaises(Failure):
                core_round.check_plan({**copy.deepcopy(plan), "histories": {"one": [step]}})

    def test_numbers(self):
        path = self.root / "Cellar/scenarios.json"
        original = path.read_text()
        for number in ("100.0", "1e2", "NaN"):
            path.write_text(original.replace('"alice": 1000', f'"alice": {number}'))
            self.seal()
            with self.assertRaisesRegex(Failure, "whole decimal number"):
                core_round.submission(self.root)
        path.write_text(original.replace('"alice": 1000', '"alice": 1000, "alice": 1'))
        self.seal()
        with self.assertRaisesRegex(Failure, "duplicate"):
            core_round.submission(self.root)


@unittest.skipUnless(ANVIL, "needs --anvil")
class Replay(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        core_round.toolchain.activate({"anvil", "solc"})
        cls.root = Path(cls.enterClassContext(TemporaryDirectory()))
        for name in ("Cellar", "Pledge"):
            path = ROOT / f"tests/core/standins/{name}.sol"
            out = subprocess.check_output(["solc", "--evm-version", "cancun", "--optimize", "--combined-json",
                                           "abi,bin,bin-runtime", path])
            data, = (v for k, v in json.loads(out)["contracts"].items() if k.endswith(":" + name))
            folder = cls.root / "store" / name
            folder.mkdir(parents=True)
            (folder / "abi.json").write_text(json.dumps(data["abi"]))
            (folder / "creation.hex").write_text(data["bin"])
            (folder / "runtime.hex").write_text(data["bin-runtime"])
            (folder / "hints.json").write_text("{}")

    def round(self, change=None, fault=None, only=None):
        digest, projects = core_round.submission(PAIR)
        if only:
            projects = {only: projects[only]}
        if change:
            change(projects)
        with TemporaryDirectory() as tmp:
            driver = Path(tmp) / "driver.py"
            driver.write_text(DRIVER.format(tools=str(ROOT / "untrusted"), store=str(self.root / "store"), fault=fault))
            out = Path(tmp) / "out"
            passed = core_round.execute(out, digest, projects, lambda: nullcontext(((sys.executable, "-B", str(driver)), None)))
            return passed, json.loads((out / "report.json").read_text())["projects"]

    def test_rehearsal_pair(self):
        passed, projects = self.round()
        self.assertTrue(passed, projects)
        for project in projects.values():
            self.assertEqual({h["status"] for h in project["histories"]}, {"passed"})
            self.assertEqual(project["uncovered"], [])
        self.assertEqual(len(projects["Cellar"]["histories"]), 3)

    def test_views_see_the_block_of_the_call(self):
        # TIMESTAMP PUSH0 MSTORE PUSH1 32 PUSH0 RETURN, behind a constructor that returns these seven bytes.
        runtime = "425f5260205ff3"
        folder = self.root / "clock"
        folder.mkdir()
        (folder / "abi.json").write_text(json.dumps([dict(type="function", name="clock", inputs=[], outputs=[dict(type="uint256")])]))
        (folder / "creation.hex").write_text("6007600a5f3960075ff3" + runtime)
        (folder / "runtime.hex").write_text(runtime)
        (folder / "hints.json").write_text("{}")
        plan = {"accounts": ["alice"], "tokens": {}, "contracts": {}, "deploy": {"sender": "alice", "args": []}}

        def step(time, seen):
            return {"sender": "alice", "call": "clock()", "args": [], "time": time, "return": [core_round.START + seen], "events": [],
                    "views": [["clock()", [], [core_round.START + seen]]]}

        with core_round.chain.anvil() as rpc:
            core_round.Replay(rpc, plan, folder, {"constructor": None, "clock()": None}).history([step(100, 100), step(5, 105), step(0, 105)])
        late = step(100, 100)
        late["views"][0][2][0] += 1
        with core_round.chain.anvil() as rpc, self.assertRaisesRegex(Failure, "clock"):
            core_round.Replay(rpc, plan, folder, {"constructor": None, "clock()": None}).history([late])

    def test_every_wrong_expectation_is_found(self):
        def at(project, history, call, **row):
            return project, lambda p: p[project]["plan"]["histories"][history][call].update(row)

        vault, limits, fall, closing = "two savers and a loss", "limits", "the price falls", "repay until closing"
        for project, change in (
                at("Cellar", vault, 0, **{"return": [101]}), at("Cellar", vault, 0, events=[]),
                at("Cellar", vault, 0, events=[["Deposited", "bob", 100, 100]]),
                at("Cellar", vault, 0, views=[["total()", [], [101]]]),
                at("Cellar", vault, 0, tokens={"cash": {"alice": 901}}),
                at("Cellar", limits, 0, error=[]), at("Cellar", limits, 3, error=["OnlyKeeper", "alice"]),
                at("Cellar", limits, 3, error=["Unknown"]), at("Cellar", limits, 5, args=[999]),
                at("Pledge", fall, 7, set={}), at("Pledge", closing, 6, time=2592000), at("Pledge", closing, 7, time=0),
                ("Cellar", lambda p: p["Cellar"]["plan"]["rejectedDeployments"][0].update(args=["cash", "bob"])),
                ("Cellar", lambda p: p["Cellar"]["plan"]["deploy"].update(args=["cash", "zero"]))):
            with self.subTest(project):
                passed, projects = self.round(change, only=project)
                self.assertFalse(passed)
                self.assertEqual(projects[project]["result"], "different", projects)

    def test_engine_results(self):
        for fault, result, message in (("reject", "rejected", "paid <= held"), ("crash", "error", "exit code 1"),
                                       ("moved", "error", "reports differ")):
            with self.subTest(fault):
                passed, projects = self.round(fault=fault, only="Cellar")
                self.assertFalse(passed)
                self.assertEqual(projects["Cellar"]["result"], result)
                self.assertIn(message, json.dumps(projects))

    def test_bounded_calls_get_only_the_certified_gas(self):
        def ask(projects):
            projects["Cellar"]["plan"]["histories"] = {"a view": [
                {"sender": "bob", "call": "total()", "args": [], "return": [0], "events": []}]}

        self.assertTrue(self.round(ask, only="Cellar")[0])
        passed, projects = self.round(ask, fault="gas", only="Cellar")
        self.assertFalse(passed)
        self.assertEqual(projects["Cellar"]["histories"][0]["status"], "failed")


if __name__ == "__main__":
    unittest.main(argv=[a for a in sys.argv if a != "--anvil"])
