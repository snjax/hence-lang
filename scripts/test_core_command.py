#!/usr/bin/env python3
"""The `hence` command, called from a folder of the user."""
import contextlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "scripts"), str(ROOT / "untrusted")]
import core
import core_explain
import core_property
import core_report
import hence

COUNT = """contract Count {
  state count: UInt
  invariant count <= 100
  constructor() { count = 0 }
  external add(n: UInt) {
    require count + n <= 100
    count += n
  }
}
"""
# The same path in the folder of the engine names another contract.
NAME = Path("examples/auto/Limits.hence")


TEXTS = '''contract Texts {
  state t: String[32]  state n: UInt
  error Wrong(String[32])
  transition ask(what: String[32]) { require t == what else Wrong(what) }
  external f() { require t == "yes"  ask("no")  t = "" }
  external g(a: String[32]) { require a != ""  t = a }
  external h(a: String[32], k: uint8) { require (if k == 1 then "one" else "two") == a  t = a }
  external j() { require n == 8021620  n = 0 }
}
'''


class Command(unittest.TestCase):
    def hence(self, *args, code=0):
        run = subprocess.run([sys.executable, "-B", ROOT / "scripts/hence.py", *map(str, args)], cwd=self.folder, text=True, capture_output=True)
        self.assertEqual(run.returncode, code, run.stdout + run.stderr)
        return run.stdout + run.stderr

    def setUp(self):
        self.tmp = TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.folder = Path(self.tmp.name)
        (self.folder / NAME).parent.mkdir(parents=True)
        (self.folder / NAME).write_text(COUNT)

    def test_a_field_without_a_limit(self):
        """The report names the field that has to fit one word, and not only the arithmetic of the bytecode."""
        source = self.folder / "Box.hence"
        source.write_text("contract Box {\n  state held: UInt\n  external payable put() { held += paid }\n}\n")
        text = self.hence("build", "Box.hence", "out/Box", code=3)
        self.assertIn("Rejected  condition\n  put(), line 3, ", text)
        self.assertIn("    line 3: the new value of held has to fit one word of the storage\n    If nothing limits", text)
        self.assertNotIn("--clock", text)
        source.write_text(source.read_text().replace("held: UInt", "held: uint256"))
        self.assertIn("Verified  out/Box\n", self.hence("build", "Box.hence", "out/Box"))

    def test_a_total_that_needs_its_slot(self):
        """Without a reader a `UInt` total needs neither a slot nor a limit. The report names the line that reads it, and not only the line where
        it grows, which may be older than the reader."""
        start = ("contract Savings {\n  entity Saver(who: address) { balance: uint256 }\n  state held: UInt\n  invariant sum(Saver.balance) == held\n"
                 "  event Now(UInt)\n\n  external payable put() {\n    Saver(caller).balance += paid\n    held += paid\n  }\n}\n")
        source, grows = self.folder / "Savings.hence", "    held += paid\n"
        source.write_text(start)
        self.assertIn("Verified  out/Savings\n", self.hence("build", "Savings.hence", "out/Savings"))
        for reader, line, who, text in (
                ("view", 11, "all()", start.replace("  }\n}\n", "  }\n  external view all() = held\n}\n")),
                ("condition", 9, "put()", start.replace(grows, "    require held != 5\n" + grows)),
                ("event", 9, "put()", start.replace(grows, "    emit Now(held)\n" + grows))):
            with self.subTest(reader=reader):
                source.write_text(text)
                said = self.hence("build", "Savings.hence", f"out/{reader}", code=3)
                self.assertIn(f"    line {line}: {who} needs the value of held, so held has a slot. If only the rule about its sum read it, "
                              "it would need neither a slot nor a limit\n    line ", said)
                self.assertIn("the new value of held has to fit one word of the storage\n    If nothing limits", said)

    def test_a_time_without_a_limit(self):
        (self.folder / "Clock.hence").write_text("contract Clock {\n  state end: UInt\n  external start() { end = now + 100 }\n}\n")
        text = self.hence("build", "Clock.hence", "out/Clock", code=3)
        self.assertIn("    line 3: the new value of end has to fit one word of the storage\n", text)
        self.assertIn("    With --clock 64 the certificate assumes block times below 2^64 seconds, which limits them\n", text)
        self.hence("build", "Clock.hence", "out/Clock", "--clock", "64")

    def test_a_budget_used_up_by_the_time(self):
        """A search without an end names the option that limits the time, but only for a method that uses the time."""
        source = self.folder / "Grow.hence"
        source.write_text("contract Grow {\n  state index, since: uint256\n  external grow() { index = index * (now - since) }\n"
                          "  external reset() { index = 1 }\n}\n")
        spec = json.loads(core.specification(source))
        for method, clock, named in (("grow()", None, True), ("grow()", 64, False), ("reset()", None, False)):
            row = dict(method=method, reason="condition", goal="the search ran out of its budget: (deterministic) timeout")
            core.timeless([row], spec, clock)
            self.assertEqual("With --clock 64" in row.get("hint", ""), named, (method, clock))
        row = dict(method="grow()", reason="condition", goal="index * timestamp < 5")
        core.timeless([row], spec, None)
        self.assertNotIn("hint", row)

    def test_the_advice_of_lean(self):
        """Lean names options for authors of Lean files. Hence has none of them, so no refusal may pass them on."""
        note = "\n\nHint: Additional diagnostic information may be available using the `set_option diagnostics true` command."
        steps = ("(deterministic) timeout at `isDefEq`, maximum number of heartbeats (1000000) has been reached"
                 "\n\nNote: Use `set_option maxHeartbeats <num>` to set the limit." + note)
        deep = "maximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_option diagnostics true` to get diagnostic information"
        budget = "the search ran out of its budget"
        for text, said in ((f"{budget}: {steps}", budget), (f"{budget}: {deep}", f"{budget}: too deep terms"), (f"x < 5\n⊢ y = 1", "y = 1"),
                           (steps.replace(" at `isDefEq`", ""), "too many steps")):
            self.assertEqual(core.split(text)["goal"], said)

    def test_a_refusal_without_a_reason(self):
        """What is refused before any proof has no open condition, for example without the package of a callee. It gets no hint."""
        spec = {"methods": [{"signature": "put(string)", "inputs": [{"type": ["text", 500]}], "outputs": []}]}
        row = dict(method="put(string)")
        core.unlimited([row], ["put, nothing limits a field"], None)
        core.wordy([row], spec)
        self.assertEqual(row, dict(method="put(string)"))

    def test_a_long_text(self):
        """A refusal names the length of a text, if it can be the reason."""
        source = self.folder / "Memo.hence"
        source.write_text("contract Memo {\n  state last: address\n  external put(text: String[500]) { last = caller }\n"
                          "  external short(text: String[40]) { last = caller }\n}\n")
        spec = json.loads(core.specification(source))
        for method, reason, named in (("put(string)", "condition", True), ("put(string)", "gas", False), ("short(string)", "condition", False)):
            row = dict(method=method, reason=reason, goal="False")
            core.wordy([row], spec)
            self.assertEqual("The longest text of this method has 500 bytes, and that can be the reason" in row.get("hint", ""), named, (method, reason))
        row = dict(method="put(string)", reason="condition", goal="the search ran out of its budget")
        core.wordy([row], spec)
        self.assertIn("has 500 bytes, and that is likely the reason", row["hint"])
        source.write_text("contract Memo {\n  state note: String[993]\n  external put(text: String[993]) { note = text }\n}\n")
        text = self.hence("build", "Memo.hence", "out/Memo", code=3)
        self.assertIn("note holds texts of up to 993 bytes, and a text in the storage can have at most 992\n", text)

    def test_a_path_that_should_not_exist(self):
        """Lean only says `False` for it. The report says what that means, and names the line."""
        for example, named in ((None, True), ({"call": [("n", 1)], "state": [], "sampled": False}, False)):
            row = dict(method="mint(uint256)", line=12, path="revert 2.1", reason="condition", **core.split("n : Nat\nh : n < 5\n⊢ False"))
            if example:
                row["example"] = example
            core.unproved([row])
            exc = core.Rejected("condition", "")
            exc.open = [row]
            text = "\n".join(core.text().rejection(exc))
            self.assertIn("  mint(uint256), line 12, revert 2.1\n", text)
            self.assertIn("    it is not proved that this path is impossible\n    although this is known\n      n : Nat\n", text)
            self.assertEqual("only the proof of that is missing. No example of such a call was found" in text, named)
            self.assertNotIn("False", text)

    def test_an_example_and_the_open_proof(self):
        """The same source with and without the option, see also Text."""
        (self.folder / "Seats.hence").write_text("contract Seats {\n  state sold: UInt\n  invariant sold <= 500\n  external sell(n: UInt) {\n    require n <= 9\n    sold += n\n  }\n}\n")
        short, long = (self.hence("build", "Seats.hence", "out/Seats", *more, code=3) for more in ((), ("--show-proof",)))
        for text in short, long:
            self.assertIn("    The call can break the invariant in line 3: sold <= 500\n    For example with\n", text)
        self.assertEqual(["in the proof:" in x or "this is known" in x for x in (short, long)], [False, True])
        self.assertTrue(short.endswith("--show-proof prints it in the words of Lean, and --json has all of it\n"), short)

    def test_a_constructor_that_searches(self):
        """The engine would follow the loop without an end, so the compiler refuses it and says what to do instead."""
        lines = ["contract Root {", "  state root: UInt", "  invariant root <= 2^64", "  constructor(a: UInt) {", "    require a <= 2^100",
                 "    root = max ? { root^2 <= a }", "  }", "}"]
        (self.folder / "Root.hence").write_text("\n".join(lines))
        text = self.hence("build", "Root.hence", "out/Root", code=3)
        self.assertRegex(text, r"^Rejected  unsupported\n    line 6: a constructor does not support a search for a root yet, .*\. Take the root as an argument")
        lines[3:6] = ["  constructor(a: UInt, r: UInt) {", "    require a <= 2^100 && r^2 <= a && a < (r + 1)^2", "    root = r"]
        (self.folder / "Root.hence").write_text("\n".join(lines))
        self.hence("build", "Root.hence", "out/Root")

    def test_a_constructor_that_calls(self):
        """The engine follows no call in creation code, and the message says so before the search for a creation."""
        for what, line in (("a call of another contract", "call bell.ring()"), ("a payment of ether", "send(caller, 5)")):
            (self.folder / "Rings.hence").write_text("interface Bell { ring() }\ncontract Rings {\n  endpoint Any using Bell\n  state n: uint256\n"
                                                     f"  constructor(bell: Any) {{\n    {line}\n    n = 1\n  }}\n  external view get() = n\n}}\n")
            self.assertEqual(self.hence("build", "Rings.hence", "out/Rings", code=3), "Rejected  unsupported\n"
                             f"    line 6: a constructor does not support {what} yet. Write it into a method that works only once\n")

    def test_a_mistake_of_the_compiler(self):
        """It ends as a refusal with the method and the line, whichever part of the compiler fails."""
        from backend.core import codegen, stock
        source = self.folder / "Count.hence"
        source.write_text(COUNT)

        def fail(*_, **__):
            raise RecursionError("too deep")

        for owner, name, line in ((stock.Stock, "need", 6), (codegen.cfg, "build", 5)):
            with self.subTest(name), TemporaryDirectory() as out, patch.object(owner, name, fail), self.assertRaises(core.Rejected) as caught:
                core.made(source, Path(out), 60, [], None, None, None, None, None, core.Scope())
            self.assertEqual(caught.exception.reason, "unsupported")
            goal = caught.exception.open[0]["goal"]
            self.assertRegex(goal, rf"^line {line}: the compiler itself fails in add \(RecursionError: too deep\)\. This is a mistake in Hence")

    def test_a_field_changed_twice(self):
        """The source is refused before anything is compiled, with both lines."""
        (self.folder / "Twice.hence").write_text("contract Twice {\n  state seen: uint256\n  external f(n: UInt) {\n    seen = 0\n    if n > 5 { seen = n }\n  }\n}\n")
        text = self.hence("build", "Twice.hence", "out/Twice", code=3)
        self.assertIn("Rejected  source\n    line 5: f changes seen twice on one way, here and in line 4.", text)

    def test_a_line_of_an_imported_file(self):
        """Lines count in the file that has them, and not in the text of all files."""
        (self.folder / "Box.hence").write_text("contract Box {\n  state held: UInt\n  external payable put() { held += paid }\n}\n")
        (self.folder / "More.hence").write_text('import "Box.hence"\ncontract More extends Box {\n  state sent: UInt\n  external payable add() { sent += paid }\n}\n')
        text = self.hence("build", "More.hence", "out/More", code=3)
        self.assertIn("  add(), line 4, ", text)
        self.assertIn("    line 4: the new value of sent has to fit", text)
        self.assertIn("  put(), Box.hence, line 3, ", text)
        self.assertIn("    Box.hence, line 3: the new value of held has to fit", text)

    def test_a_created_contract(self):
        """Its package is built with the other one. The recipient needs only the source of the contract that creates it."""
        box = ["// A } and contract Shop { in a comment.", "contract Box {", "  state n: UInt", "  constructor(first: UInt) { n = first }", "  abi { view n }", "}"]
        shop = ["contract Shop {", "  state last: address", "  external make(n: UInt) { last = create Box(n) }", "  abi { view last }", "}"]
        (self.folder / "Shop.hence").write_text("\n".join(box + shop))
        text = self.hence("build", "Shop.hence", "out/Shop")
        self.assertIn("Contract Box, proved together with this one", text)
        self.hence("verify", "Shop.hence", "out/Shop")
        kept = self.folder / "out/Shop/created/Box"
        self.hence("verify", kept / "source.hence", kept)
        self.assertEqual(sorted(x.name for x in kept.parent.parent.glob("*.hence")), ["source.hence"])
        # Another contract in its place is noticed, also if its own package is right.
        (self.folder / "Box.hence").write_text("\n".join(box).replace("n = first", "n = first / 2"))
        shutil.rmtree(kept)
        self.hence("build", "Box.hence", kept)
        text = self.hence("verify", "Shop.hence", "out/Shop", code=3)
        self.assertEqual(text, "Rejected  source\n    the package of Box in created was built from a different source\n")
        shutil.rmtree(kept)
        self.assertIn("Shop creates Box, so its package is needed. Add --callee SOURCE PACKAGE with the source and the package of Box\n",
                      self.hence("verify", "Shop.hence", "out/Shop", code=3))
        # Its lines count in the file that has them.
        (self.folder / "Box.hence").write_text("\n".join([*box[:-2], "  external add(k: uint256) { n += k }", *box[-2:]]))
        (self.folder / "Shop.hence").write_text("\n".join(['import "Box.hence"', *shop]))
        text = self.hence("build", "Shop.hence", "out/Shop2", code=3)
        self.assertIn("Box.hence, line 5: ", text)
        self.assertFalse((self.folder / "out/Shop2").exists())

    def test_a_callee_that_nobody_gave(self):
        """The message names the option, and what the given packages are for."""
        external, needed = ROOT / "examples/core/external", "BoundShop relies on PriceFeed, so its package is needed. Add --callee SOURCE PACKAGE"
        self.assertRegex(self.hence("build", external / "BoundShop.hence", "out/Bound", code=3), rf"{needed} with the source and the package of PriceFeed\n$")
        self.hence("build", NAME, "out/Count")
        text = self.hence("build", external / "BoundShop.hence", "out/Bound", "--callee", NAME, "out/Count", code=3)
        self.assertIn(needed, text)
        self.assertRegex(text, r"The packages given are for \w+\n$")

    def test_a_package_built_with_a_clock(self):
        """Without the option of the build it is another theorem, and the refusal says so."""
        (self.folder / "Later.hence").write_text("contract Later {\n  state until: uint256\n  invariant until <= 2^64 + 3600\n"
                                                 "  external wait() { until = now + 3600 }\n  external view left() = until\n}\n")
        said = "If the package was built with --clock N, this command needs the same option"
        self.assertNotIn(said, self.hence("build", "Later.hence", "out/Later", "--clock", 64))
        self.assertNotIn(said, self.hence("verify", "Later.hence", "out/Later", "--clock", 64))
        self.assertIn(said, self.hence("verify", "Later.hence", "out/Later", code=3))

    def test_a_property_of_a_refused_package(self):
        """The refusal is as complete as that of verify, also with --json, and says what to do."""
        (self.folder / "Later.hence").write_text("contract Later {\n  state until: uint256\n  invariant until <= 2^64 + 3600\n"
                                                 "  external wait() { until = now + 3600 }\n  external view left() = until\n}\n")
        for name, limit in ("Later", "until <= 2^64 + 4000"), ("Count", "count <= 200"):
            (self.folder / f"{name}Rule.hence").write_text(f'import "{name}.hence"\n\nproperty P of {name} {{ {limit} }}\n')
        (self.folder / "Count.hence").write_text(COUNT)
        self.hence("build", "Later.hence", "later", "--clock", 64)
        self.hence("build", "Count.hence", "count")
        self.assertIn("P of Later: proved", self.hence("prove", "LaterRule.hence", "--package", "later", "--clock", 64))
        self.assertIn("P of Count: proved", self.hence("prove", "CountRule.hence", "--package", "count"))
        shutil.copytree(self.folder / "count", self.folder / "damaged")
        (self.folder / "damaged/hints.json").write_text("{}")
        # What cannot be proved for a package yet is said before anything is proved.
        shutil.copytree(ROOT / "examples/core/external", self.folder / "shops")
        for name, said in ("BoundShop", "BoundShop relies on PriceFeed. A property"), ("TrustingShop", "TrustingShop assumes PositivePrice. A property"):
            (self.folder / "ShopRule.hence").write_text(f'import "shops/{name}.hence"\nproperty P of {name} {{ true }}\n')
            shutil.copytree(self.folder / "count", self.folder / name)
            (self.folder / name / "source.hence").write_text(core.joined(self.folder / f"shops/{name}.hence"))
            text = self.hence("prove", "ShopRule.hence", "--package", name, code=3)
            self.assertRegex(text, f"^Rejected  unsupported\n    {said}")
        cases = [("LaterRule", "later", [], "condition", r"  wait\(\), line 4, .*\n(.*\n)*.*If the package was built with --clock N, this command needs the same option"),
                 ("CountRule", "later", [], "source", "the property P is about Count, and this is a package of Later. Give the package of Count with --package"),
                 ("CountRule", "damaged", [], "hints", "hints.json does not describe a package"),
                 ("CountRule", "count", ["--block-gas-limit", 30_000], "gas", r"  add\(uint256\), transaction\n    [\d+ ]+ ≤ 30000")]
        for source, package, options, reason, said in cases:
            with self.subTest(package, reason=reason):
                text = self.hence("prove", f"{source}.hence", "--package", package, *options, code=3)
                self.assertRegex(text, rf"^Rejected  {reason}\n(.*\n)*.*{said}")
                self.assertIn(f"\nNothing is proved about the bytecode in {package}", text)
                row = json.loads(self.hence("prove", f"{source}.hence", "--package", package, *options, "--json", code=3))
                self.assertEqual([row[x] for x in ("schema", "status", "reason", "package")], ["hence.core.rejection.v1", "rejected", reason, package])
                self.assertTrue(all(o["goal"] for o in row["open"]))
        # The contract in the file and that of the package differ in a number, or only in the place of the lines.
        for text, said in (COUNT.replace("n <= 100", "n <= 99"), "another Count than the one that the file imports"), \
                ("// A comment.\n" + COUNT, "a text of Count with other line numbers"):
            (self.folder / "Count.hence").write_text(text)
            self.assertIn(said, self.hence("prove", "CountRule.hence", "--package", "count", code=3))
        row = json.loads(self.hence("prove", NAME, "--json", code=3))
        self.assertEqual((row["reason"], "package" in row), ("source", False))

    def test_a_given_package_belongs_to_the_source(self):
        """A given package is never replaced, and it has to be the contract that stands in the source."""
        leaf = "contract Leaf {\n  state n: UInt\n  constructor(first: UInt) { n = first%s }\n  abi { view n }\n}\n"
        tree = "contract Tree {\n  state last: address\n  external grow(n: UInt) { last = create Leaf(n) }\n  abi { view last }\n}\n"
        (self.folder / "Tree.hence").write_text(leaf % "" + tree)
        (self.folder / "Same.hence").write_text("// The same contract at other lines.\n\n" + leaf % "")
        (self.folder / "Other.hence").write_text(leaf % " / 2")
        for name in "Same", "Other":
            self.hence("build", f"{name}.hence", f"out/{name}")
        given = {x.name: x.read_bytes() for x in (self.folder / "out/Same").iterdir()}
        self.hence("build", "Tree.hence", "out/Tree", "--callee", "Same.hence", "out/Same")
        self.assertEqual({x.name: x.read_bytes() for x in (self.folder / "out/Same").iterdir()}, given)
        self.assertFalse((self.folder / "out/Tree/created").exists())
        for action, package in ("build", "out/Wrong"), ("verify", "out/Tree"):
            text = self.hence(action, "Tree.hence", package, "--callee", "Other.hence", "out/Other", code=3)
            self.assertIn("the package given for Leaf was built from another Leaf than the one in the source of Tree", text)

    def test_a_given_package_stays_as_it_is(self):
        """The build of a second version reads the package of the first one and writes only its own, and never into the same folder."""
        small, old = ROOT / "tests/core/small", self.folder / "out/Jar"
        self.hence("build", small / "Jar.hence", old)
        before = {x.name: x.read_bytes() for x in old.iterdir()}
        self.hence("build", small / "JarV2.hence", "out/JarV2", "--callee", small / "Jar.hence", old)
        self.assertEqual({x.name: x.read_bytes() for x in old.iterdir()}, before)
        # Both packages in one folder.
        self.hence("build", small / "JarV2.hence", old, "--callee", small / "Jar.hence", old, code=1)
        self.assertEqual({x.name: x.read_bytes() for x in old.iterdir()}, before)
        self.assertIn("source.hence", {x.name for x in (self.folder / "out/JarV2").iterdir()})

    def test_a_build_that_is_stopped(self):
        """It says which methods it was busy with, and leaves neither a package nor Lean behind."""
        # This contract has many paths, and the signal comes as soon as the search for the first one has begun.
        source, tmp = ROOT / "examples/core/uniswap/Exchange.hence", self.folder / "tmp"
        tmp.mkdir()
        run = subprocess.Popen([sys.executable, "-B", ROOT / "scripts/hence.py", "build", source, "out/Long"], cwd=self.folder,
                               env=os.environ | {"TMPDIR": str(tmp)}, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        while run.poll() is None and not any(re.search(r"^\d+\.\d+/", x.read_text(), re.M) for x in tmp.glob("hence-core-*/progress")):
            time.sleep(.05)
        run.terminate()
        out, err = run.communicate(timeout=10)
        self.assertEqual((run.returncode, out), (130, ""), err)
        # The first run after a build of the engine also compiles the tactics.
        self.assertRegex(err, r"^(hence: compiling the tactics.*\n)?hence: stopped without an answer\n(  .*\n)*  the search was still busy with \w+(\(.*\))? \(\d+ paths?\)")
        self.assertEqual(list((self.folder / "out").iterdir()), [])
        self.assertEqual(list(tmp.iterdir()), [])

    def test_the_processors_of_a_part_of_the_machine(self):
        """The least of what the machine, a container around this process and the user allow."""
        def processors(machine, *quotas, threads=""):
            files = {"/proc/self/cgroup": "0::/a/b\n"} | {f"{x}/cpu.max": q for x, q in zip(("/sys/fs/cgroup/a/b", "/sys/fs/cgroup/a"), quotas)}

            def read(path, *_, **__):
                if str(path) not in files:
                    raise FileNotFoundError(path)
                return files[str(path)]
            with patch.object(Path, "read_text", read), patch.object(Path, "exists", lambda path: str(path) in files), \
                    patch.object(os, "sched_getaffinity", lambda _: set(range(machine))), patch.dict(os.environ, {"LEAN_NUM_THREADS": threads}):
                return core.processors()

        self.assertEqual([processors(32), processors(32, "max 100000"), processors(32, "400000 100000"), processors(32, "50000 100000")], [32, 32, 4, 1])
        self.assertEqual([processors(32, "max 100000", "800000 100000"), processors(2, "800000 100000"), processors(32, threads="4")], [8, 2, 4])

    def test_the_lines_about_progress(self):
        begun = ["2.0/9 pay(uint256), returned at pc 5", "2.1/9 pay(uint256), reverted at pc 7", "3.0/9 take(), returned at pc 9"]
        self.assertEqual(core.unfinished(""), "stopped without an answer")
        self.assertEqual(core.unfinished("\n".join(["cases of method_2", begun[0], begun[1], begun[1], "  proved after 5 ms", begun[2], begun[2], "  open after 7 ms"])),
                         "stopped without an answer\n  no proof was found for take()\n  the search was still busy with pay(uint256) (1 path)")

    def test_the_memory_of_lean(self):
        """What is free, or three quarters of the whole, on the machine and in each group of processes around this one."""
        gb = 2**30

        def allowed(free, whole, *groups):
            files = {"/proc/meminfo": f"MemTotal: {whole * 2**20} kB\nMemAvailable:  {free * 2**20} kB\nSwapFree: {99 * 2**20} kB\n",
                     "/proc/self/cgroup": "0::/a/b\n"}
            for folder, (most, used, files_) in zip(("/sys/fs/cgroup/a/b", "/sys/fs/cgroup/a"), groups):
                files |= {f"{folder}/memory.max": f"{most}\n", f"{folder}/memory.current": f"{used}\n",
                          f"{folder}/memory.stat": f"anon 5\nactive_file {files_}\ninactive_file 0\n"}

            def read(path, *_, **__):
                if str(path) not in files:
                    raise FileNotFoundError(path)
                return files[str(path)]
            with patch.object(Path, "read_text", read), patch.object(Path, "exists", lambda path: str(path) in files):
                return core.allowed() / 1024

        self.assertEqual([allowed(n, 16) for n in (1, 11, 14)], [12, 12, 14])
        self.assertEqual(allowed(14, 16, ("max", gb, 0)), 14)
        self.assertEqual(allowed(99, 128, (16 * gb, 3 * gb, 2 * gb)), 15)      # files in memory can go
        self.assertEqual(allowed(99, 128, (32 * gb, 0, 0), (16 * gb, 3 * gb, 0)), 13)
        self.assertEqual(allowed(2, 128, (16 * gb, 0, 0)), 12)
        with patch.object(Path, "read_text", side_effect=FileNotFoundError):
            self.assertIsNone(core.allowed())
            self.assertEqual(core.processors(), min(len(os.sched_getaffinity(0)), int(os.environ.get("LEAN_NUM_THREADS") or 999)))
        with patch.object(core, "memory", 30.5):
            self.assertEqual(allowed(1, 16), 30.5)
        for wrong in ("0", "2", "-1"):
            self.assertIn("--memory is a number of gigabytes", self.hence("build", NAME, self.folder / "out", f"--memory={wrong}", code=2))

    def test_a_run_without_enough_memory_says_so(self):
        """Lean ends one check at its own limit and goes on. If the system kills it, only the progress is left."""
        source, package = self.folder / NAME, self.folder / "out"
        self.hence("build", source, package)
        real = core.lean

        def failed(kind, *answer, progress=""):
            def lean(*args, folders=(), until=None):
                file = next((str(x).partition("=")[2] for x in args if "core.progress=" in str(x)), None)
                if not file:    # not the certificate
                    return real(*args, folders=folders)
                Path(file).write_text(progress)
                return answer
            with patch.object(core, "lean", lean), patch.object(core, "memory", 8), self.assertRaises(kind) as caught, \
                    contextlib.redirect_stderr(io.StringIO()) as err:
                core.verify(source, package, core.BLOCK)
            return caught.exception, err.getvalue()

        row = {"assumptions": [], "contract": None, "goal": "the normal form of the specification", "method": "add(uint256)",
               "path": "", "pc": 0, "reason": "condition"}
        line, full = "hence-open " + json.dumps(row), "(kernel) excessive memory consumption detected"
        out = "\n".join(json.dumps({"severity": s, "data": d}) for s, d in (("information", line), ("error", full)))
        refused, said = failed(core.Rejected, out, "", 1)
        self.assertIn("takes more memory than Lean may use", refused.open[0]["goal"])
        self.assertIn("Count: Lean reached its limit of 8.0 GB of memory, which --memory GB can change. What it had not finished is undecided, so more than this may be open", said)
        # The rows that Lean could not say itself, and a line that it had only begun.
        refused, said = failed(core.Rejected, '{"severity": "inf', "", -9, progress=f"{line}\n{line[:40]}")
        self.assertEqual([x["method"] for x in refused.open], ["add(uint256)"])
        self.assertIn("killed from outside, most likely because the memory ran out", said)
        path = "2.0/9 add(uint256), success at pc 5"
        for answer in (json.dumps({"severity": "error", "data": full}), "", 1), ("", "", -9):
            text = str(failed(RuntimeError, *answer, progress=f"{path}\n{path}\n  open after 7 ms\n")[0])
            self.assertRegex(text, r"^Lean (was killed|reached its limit).*memory")
            self.assertIn("no proof was found for add(uint256)", text)

    def test_a_long_run_says_what_it_does(self):
        path, other = "2.0/9 pay(uint256), success at pc 5", "2.1/9 pay(uint256), revert at pc 7"
        cases = "pay(uint256), the cases of the specification"
        loop, reason = "start of the loop at pc 9, for 2 paths", "pay(uint256), whether the debit in line 7 can fail"
        progress = self.folder / "progress"

        def said(*lines):
            """The first line that comes. Under load a second one can follow before the program ends, and more than no time can
            have passed. Only another text would be a mistake, or a line before its time."""
            progress.write_text("".join(f"{x}\n" for x in lines))
            start = time.monotonic()
            with contextlib.redirect_stderr(io.StringIO()) as out, core.alive("Count", progress, every=.2, look=.05):
                while not out.getvalue() and time.monotonic() - start < 60:
                    time.sleep(.01)
            told, seconds = out.getvalue().splitlines(keepends=True), time.monotonic() - start
            self.assertLessEqual(len(told), seconds / .2, told)
            different = {re.sub(r"busy for \d+ s", "busy for 0 s", x) for x in told}
            self.assertEqual(len(different), 1, told)
            return different.pop()
        begun = ["cases of method_2", path, other, loop, loop, other, "  proved after 5 ms, 1 beats", loop, "  open after 7 ms, 1 beats"]
        self.assertEqual(core.pending("\n".join(begun)), ({path: 1, loop: 1}, 2))
        self.assertEqual(said(*begun), "Count: 0 min: 2 parts ended, 1 shared proof deferred to callers, busy for 0 s with pay(uint256), success at pc 5, and with 1 more\n")
        done = [*begun, loop, "  open after 8 ms, 3 beats", path, "  open after 17 ms, 4 beats"]
        self.assertEqual(said(*done), "Count: 0 min: 4 parts ended, 1 open, 2 shared proofs deferred to callers, Lean puts the proofs together\n")
        self.assertEqual(core.progress_counts("\n".join([*done, other, other, "  open like another path of the same function"])),
                         ({}, 5, 2, 2))
        self.assertEqual(said(reason), "Count: 0 min: 0 parts ended, busy for 0 s with pay(uint256), whether the debit in line 7 can fail\n")
        self.assertEqual(said(reason, reason, "  not decided, after 9 ms"), "Count: 0 min: 1 parts ended, Lean puts the proofs together\n")
        self.assertEqual(said("cases of method_2", cases), f"Count: 0 min: 0 parts ended, busy for 0 s with {cases}\n")
        self.assertEqual(core.pending("\n".join([cases, cases, "  over after 5 ms"])), ({}, 0))
        self.assertIn(f"\n  Lean was busy with {cases}", core.unfinished(cases))
        self.assertEqual(said(), "Count: 0 min: 0 parts ended, Lean reads the certificate\n")

    def test_a_contract_of_the_user(self):
        text = self.hence("explain", NAME)
        self.assertIn("add(uint256)\n  can revert if\n", text)
        self.assertIn("    line 6: 100 < count + n\n", text)
        self.assertIn("so a reason in it can be impossible", text)
        text = self.hence("build", NAME, "out/Count")
        self.assertIn("Verified  out/Count\n", text)
        self.assertRegex(text, r"add\(uint256\)  at most [\d,]+ gas\n")
        # The program and the command are the same check.
        report = json.loads(self.hence("verify", NAME, "out/Count", "--json"))
        run = subprocess.run([sys.executable, "-B", ROOT / "scripts/core.py", "verify", NAME, "out/Count"], cwd=self.folder, text=True, capture_output=True)
        self.assertEqual(report, json.loads(run.stdout))
        (self.folder / NAME).write_text(COUNT.replace("100", "101"))
        text = self.hence("verify", NAME, "out/Count", code=3)
        self.assertEqual(text, "Rejected  source\n    the package was built from a different source\n")

    def test_a_text_stands_in_quotes(self):
        """A text is a number for the engine. Whoever reads a condition sees the text of the source, wherever it stands."""
        (self.folder / "Texts.hence").write_text(TEXTS)
        text = self.hence("explain", "Texts.hence")
        for line in ('line 5: t != "yes"', 'line 4: t != "no" [Wrong("no")]', 'line 6: a == ""', 'line 7: (if k == 1 then "one" else "two") != a',
                     'line 8: n != 8021620'):
            self.assertIn(f"    {line}\n", text)

    def test_a_report_does_not_depend_on_the_temporary_folder(self):
        package = self.folder / "Count"
        core.build(self.folder / NAME, package, core.BLOCK)
        (core.ROOT / ".work").mkdir(exist_ok=True)
        with TemporaryDirectory(dir=core.ROOT / ".work") as inside, TemporaryDirectory() as outside:
            runs = [subprocess.Popen([sys.executable, "-B", ROOT / "scripts/core.py", "verify", self.folder / NAME, package],
                                     env=os.environ | {"TMPDIR": tmp}, text=True, stdout=subprocess.PIPE) for tmp in (inside, outside)]
            first, second = [run.communicate()[0] for run in runs]
        self.assertTrue(json.loads(first)["native"])
        self.assertEqual(first, second)

    def test_properties_of_the_user(self):
        rules = self.folder / "Rules.hence"
        rules.write_text(f'import "{NAME}"\nproperty Small of Count {{ count <= 100 }}\n')
        self.assertIn("Small of Count: proved", self.hence("prove", "Rules.hence"))
        rules.write_text(f'import "{NAME}"\nproperty Small of Count {{ count <= 99 }}\n')
        self.assertIn(f"fails in add(uint256), {NAME}, line", self.hence("prove", "Rules.hence", code=3))

    def test_lines_of_a_source_with_imports(self):
        """The report of a build names the places that `hence explain` names, and they are right."""
        (self.folder / "Base.hence").write_text("""// first line
contract Base {
  interface Feed { view price(): UInt }
  assumption Low of Feed { price() <= 100 }
  endpoint Source using Feed assumed Low
  state feed: Source
  state used, free: UInt
  invariant used + free == 100
  transition take(n: UInt) { require n <= free free -= n used += n }
  external back(n: UInt) { require n <= used used -= n free += n }
  external ask() {
    let price = call feed.price() during (back)
    require price != 5
  }
}
""")
        (self.folder / "Main.hence").write_text("""import "Base.hence"

contract Main extends Base {
  constructor(source: Source) { feed = source free = 100 }
  external buy() {
    let price = call feed.price() during (back)
    require price != 7
    take(1)
  }
}
""")
        built, listed = self.hence("build", "Main.hence", "out/Main"), self.hence("explain", "Main.hence")
        rows = lambda text: {x.strip() for x in text.splitlines() if re.match(r"\s+(\S+, )?line \d+: |.*, unless the latest such call", x)}
        self.assertLessEqual(rows(built.split("\nAssumptions")[0]), rows(listed))
        for line in ("Base.hence, line 13: price == 5", "line 7: price == 7", "Base.hence, line 10: used < n", "Low, Base.hence, line 4: price() <= 100",
                     "another contract calls it while a call of this contract is running, unless the latest such call is one of those in "
                     "Base.hence, line 12 or in line 6", "free of Main, Base.hence, line 8: used + free == 100"):
            self.assertRegex(built, rf"(?m)^ +{re.escape(line)}$")

    def test_what_it_cannot_read(self):
        """A message for the user and an exit code, but no package."""
        (self.folder / "Broken.hence").write_text(COUNT.replace("state count: UInt", "state count UInt"))
        (self.folder / "empty").mkdir()
        (self.folder / "closed").mkdir(mode=0)
        self.addCleanup((self.folder / "closed").chmod, 0o700)
        (self.folder / "latin.hence").write_bytes("// Zähler\n".encode("latin-1") + COUNT.encode())
        (self.folder / "imports.hence").write_text('// A comment.\nimport "latin.hence"\n' + COUNT)
        (self.folder / "folder.hence").write_text('import "empty"\nproperty P of Count { count <= 100 }\n')
        (self.folder / "marked.hence").write_text("\ufeff" + COUNT)
        (self.folder / "link").symlink_to("nowhere")
        (self.folder / "old").mkdir()
        for name in "source.fem", "manifest.json", "plan.json":
            (self.folder / "old" / name).touch()
        for args, reason, code in (
                (("explain", "Broken.hence"), "line 2: expected", 3),
                (("build", "Broken.hence", "out"), "Rejected  source", 3),
                (("build", "empty", "out"), "is a folder", 2),
                (("explain", "missing.hence"), "no such file: missing.hence", 2),
                (("build", "missing.hence", "out"), "no such file: missing.hence", 2),
                (("verify", "missing.hence", "empty"), "no such file: missing.hence", 2),
                (("prove", "missing.hence"), "no such file: missing.hence", 2),
                (("build", NAME, "out", "--callee", "missing.hence", "empty"), "no such file: missing.hence", 2),
                (("build", NAME, "out", "--fast"), "unrecognized arguments: --fast", 2),
                (("prove", NAME), "expected a property", 3),
                (("verify", NAME, "empty"), "the package lacks", 3),
                (("verify", NAME, "missing"), "hence verify: error: no such package: missing", 2),
                (("verify", NAME, NAME), f"{NAME} is a file, and a package is a folder", 2),
                (("prove", NAME, "--package", "missing"), "no such package: missing", 2),
                (("build", NAME, "out", "--callee", NAME, "missing"), "no such package: missing", 2),
                (("explain", "x" * 5000), "File name too long", 2),
                (("explain", "closed/a.hence"), "closed/a.hence: Permission denied", 2),
                (("explain", "latin.hence"), "line 1: the source is not a text in UTF-8", 3),
                (("build", "latin.hence", "out"), "line 1: the source is not a text in UTF-8", 3),
                (("explain", "imports.hence"), 'line 2: "latin.hence" is not a text in UTF-8', 3),
                (("prove", "folder.hence"), 'line 1: "empty" is a folder', 3),
                (("explain", "marked.hence"), "line 1: the file begins with a byte order mark", 3),
                (("build", NAME, "empty"), "empty exists, and a build never overwrites anything. Choose a new folder, for example empty-2", 1),
                (("build", NAME, "link"), "link exists, and a build never overwrites anything. Choose a new folder, for example link-2", 1),
                (("verify", NAME, "old"), "made by Hence 0.1.0-alpha.3 or an older version", 3),
                (("build", NAME, "out", "--clock", "257"), "up to 256", 2),
                (("prove", NAME, "--package", "empty", "--clock", "31"), "from 32 on", 2),
                (("build", NAME, "out", "--block-gas-limit", "-5"), "--block-gas-limit is a number from 21000", 2),
                (("prove", NAME, "--package", "empty", "--block-gas-limit", str(2**33)), "to 2^32", 2),
                (("build", NAME, "out", "--library", "zz"), "argument --library: it is an address as 0x", 2),
                (("build", NAME, "out", "--library", "0x1"), "the first ones are kept for precompiled contracts", 2),
                (("build", NAME, "out", "--example", "[1]"), "argument --example: it has the form", 2),
                (("build", NAME, "out", "--example", json.dumps({"arguments": [], "sender": 2**160})), "with numbers that fit", 2),
                (("build", NAME, "out", "--example", json.dumps({"arguments": [], "time": 2**256})), "with numbers that fit", 2),
                (("compile", NAME), "there is no command compile", 2),
                ((), "hence build SOURCE PACKAGE", 2)):
            with self.subTest(args, reason=reason):
                self.assertIn(reason, self.hence(*args, code=code))
        self.assertFalse((self.folder / "out").exists())

    def test_an_engine_that_cannot_be_compiled(self):
        """The message has the errors, which Lake prints long before its last lines, and what stands in their way."""
        said = "\n".join(["ok"] * 200 + ["error: permission denied (error code: 13)"] + [f"- Module{n}" for n in range(300)] + ["error: build failed"])
        root = self.folder / "engine"
        (root / ".lake").mkdir(parents=True, mode=0o500)
        with patch.object(core, "ROOT", root), patch.object(core.shutil, "disk_usage", return_value=shutil._ntuple_diskusage(10**9, 10**9, 5 * 2**20)):
            self.assertEqual(core.hindered(said).splitlines()[1:], [
                "error: permission denied (error code: 13)", f"There are 5 MB free on the disk with {root}, and the engine needs 800 MB",
                f"The folder {root / '.lake'} cannot be written"])
        self.assertEqual(core.hindered("a\nb"), "\na\nb")

    def test_a_damaged_package(self):
        """It is refused with a reason, whatever stands in its files."""
        good = {name: {"size": 2, "sha256": core.digest(b"\1\2")} for name in ("creation", "runtime")}
        good["creation"]["runtimeOffset"] = 0
        def package(hints, image=b"0x0102"):
            for name, data in ("source.hence", COUNT.encode()), ("abi.json", b"[]"), ("creation.hex", image), ("runtime.hex", b"0x0102\n"), ("hints.json", hints):
                (self.folder / name).write_bytes(data)
            return core.read(self.folder)
        package(json.dumps(good).encode())
        offset = lambda x: json.dumps(good | {"creation": good["creation"] | {"runtimeOffset": x}}).encode()
        for hints in (offset("x"), offset([1]), offset(-1), offset(None), json.dumps(good | {"lines": 5}).encode(), json.dumps(good | {"lines": [[1]]}).encode(),
                      json.dumps(good | {"lines": [["a", 2]]}).encode(), b"[]", b"", b"\xff", b"[" * 100_000):
            with self.subTest(hints[-60:]), self.assertRaisesRegex(core.Rejected, "hints.json does not describe a package"):
                package(hints)
        with self.assertRaisesRegex(core.Rejected, "creation.hex is not a hexadecimal image"):
            package(json.dumps(good).encode(), b"\xff\xfe")

    def test_help(self):
        text = self.hence("--help")
        for name in "examples", "explain", "build", "verify", "prove":
            self.assertIn(f"  hence {name} ", text)
        self.assertIn("The guide is at https://hence-lang.org/docs/", text)
        self.assertIn("--callee SOURCE PACKAGE", self.hence("build", "--help"))

    def test_paths_at_the_same_time(self):
        """More than six only for a run that has the threads and the memory, unless --jobs says a number."""
        def at_once(threads, free, wanted=None):
            told = f"MemTotal: 99 kB\nMemAvailable:   {free * 2**20} kB\n"
            with patch.object(core, "jobs", wanted), patch.dict(os.environ, {"LEAN_NUM_THREADS": str(threads)}), \
                    patch.object(os, "sched_getaffinity", lambda _: set(range(64))), patch.object(Path, "read_text", return_value=told):
                self.assertIn(f"-Dweak.hence.core.jobs={core.at_once()}", core.running())
                return core.at_once()

        self.assertEqual([at_once(n, 40) for n in (1, 4, 8, 12, 16, 20, 28, 64)], [6, 6, 6, 6, 8, 10, 14, 14])
        self.assertEqual((at_once(64, 11), at_once(64, 12)), (6, 14))
        self.assertEqual((at_once(64, 40, 1), at_once(1, 1, 20)), (1, 20))
        with patch.object(core, "jobs", None), patch.dict(os.environ, {"LEAN_NUM_THREADS": "64"}), \
                patch.object(Path, "read_text", side_effect=FileNotFoundError):
            self.assertEqual(core.at_once(), 6)
        for wrong in ("0", "65", "-1"):
            self.assertIn("--jobs is a number from 1 to 64", self.hence("build", NAME, self.folder / "out", f"--jobs={wrong}", code=2))

    def test_the_examples(self):
        self.assertIn("hence: examples exists here, and it stays as it is. Run the command in another folder", self.hence("examples", code=1))
        self.assertEqual((self.folder / NAME).read_text(), COUNT)
        self.folder = self.folder / "new"
        self.folder.mkdir()
        with patch.object(hence.shutil, "copytree", side_effect=OSError(28, "No space left on device")), contextlib.chdir(self.folder), \
                contextlib.redirect_stderr(io.StringIO()) as err:
            self.assertEqual(hence.main(["examples"]), 1)
        self.assertEqual((err.getvalue(), list(self.folder.iterdir())), ("hence: [Errno 28] No space left on device\n", []))
        self.assertEqual(self.hence("examples"), "Created examples/\n")
        self.assertEqual([x.name for x in self.folder.iterdir()], ["examples"])
        self.assertEqual((self.folder / NAME).read_bytes(), (ROOT / NAME).read_bytes())


# A command that has begun something and takes long.
BUSY = '''import subprocess, tempfile
def main(argv, command):
    with tempfile.TemporaryDirectory(dir=".", prefix="begun-"):
        import core_stop
        core_stop.output(["sh", "-c", "sleep %d & touch ready; wait"])
'''


@unittest.skipUnless(shutil.which("node"), "needs Node")
class Launcher(unittest.TestCase):
    """npm/hence.cjs with an engine that has nothing but the files that the launcher and `hence --help` need."""
    def setUp(self):
        self.tmp = TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.folder = Path(self.tmp.name)
        engine, package = self.folder / "engine", self.folder / "package/npm"
        for folder in (engine / "python/bin", engine / "scripts", package):
            folder.mkdir(parents=True)
        python = engine / "python/bin/python3.12"
        python.write_text(f'#!/bin/sh\nexec "{sys.executable}" "$@"\n')
        python.chmod(0o755)
        for name in "hence.py", "core_stop.py":
            shutil.copy(ROOT / "scripts" / name, engine / "scripts")
        # The test looks for this number on the whole machine, where other runs of it can be busy.
        self.seconds = 10**7 + os.getpid()
        (engine / "scripts/core_explain.py").write_text(BUSY % self.seconds)
        shutil.copy(ROOT / "lean-toolchain", engine)
        shutil.copy(ROOT / "npm/hence.cjs", package)
        shutil.copy(ROOT / "package.json", package.parent)
        self.pack(engine, package)
        self.env = os.environ | {"XDG_CACHE_HOME": str(self.folder / "cache")}
        self.cache = self.folder / "cache/hence"

    def pack(self, engine, package):
        subprocess.run(["tar", "-czf", package / "engine.tar.gz", "-C", engine, "."], check=True)
        self.digest = core.digest((package / "engine.tar.gz").read_bytes())
        (package / "engine.sha256").write_text(self.digest + "\n")

    def hence(self, *args, code=0):
        run = subprocess.run(["node", self.folder / "package/npm/hence.cjs", *args], cwd=self.folder, env=self.env, text=True, capture_output=True)
        self.assertEqual(run.returncode, code, run.stdout + run.stderr)
        return run.stdout + run.stderr

    def test_the_exit_code_of_the_program(self):
        self.assertIn("hence build SOURCE PACKAGE", self.hence("--help"))
        self.assertIn("there is no command compile", self.hence("examples", "--help", code=2) + self.hence("compile", "--help", code=2))

    def test_a_damaged_engine_never_ends_with_0(self):
        """The first of these files let `hence verify` end with 0, which means verified."""
        self.hence("--help")
        root = self.cache / self.digest
        self.assertIn("unpacked.sha256", [x.name for x in root.iterdir()])
        whole = (root / "scripts/hence.py").read_text()
        for name, text in (("python/bin/python3.12", ""), ("scripts/hence.py", ""), ("scripts/hence.py", whole[:whole.index("if __name__")]),
                           ("python/bin/python3.12", None), ("scripts/hence.py", None), ("lean-toolchain", None),
                           ("scripts/core_stop.py", "# another text\n"), ("unpacked.sha256", ""), ("unpacked.sha256", None)):
            with self.subTest(name, text=text and len(text)):
                kept = (root / name).read_bytes()
                if text is None:
                    (root / name).unlink()
                else:
                    (root / name).write_text(text)
                said = self.hence("--help", code=1)
                self.assertRegex(said, f"^hence: The engine in {root} is damaged: .*{name}.*Remove that folder, and the next command unpacks")
                (root / name).write_bytes(kept)
                (root / name).chmod(0o755)
        self.hence("--help")

    def stopped(self, how, *args):
        """Stops the command once the file `ready` is there. HOW is os.kill for the launcher alone, or os.killpg as a terminal does it."""
        ready = self.folder / "ready"
        ready.unlink(missing_ok=True)
        run = subprocess.Popen(["node", self.folder / "package/npm/hence.cjs", *args], cwd=self.folder, env=self.env, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)
        while run.poll() is None and not ready.exists():
            time.sleep(.02)
        how(run.pid)
        out, err = run.communicate(timeout=20)
        return run.returncode, out, err

    def test_a_command_that_is_stopped(self):
        """Nothing goes on and nothing stays, whoever gets the signal."""
        (self.folder / "bin").mkdir()
        (self.folder / "bin/lake").touch()
        self.env["PATH"] = f"{self.folder / 'bin'}:{self.env['PATH']}"
        for sign in signal.SIGINT, signal.SIGTERM, signal.SIGHUP:
            for how in os.kill, os.killpg:
                with self.subTest(sign.name, how=how.__name__):
                    # A shell shows 130 for a program that SIGINT ends, and ends its loop too.
                    code = -sign if sign == signal.SIGINT else 130
                    self.assertEqual(self.stopped(lambda pid: how(pid, sign), "explain", "x"), (code, "", "hence: stopped\n"))
                    self.assertEqual([x.name for x in self.folder.glob("begun-*")], [])
                    self.assertNotEqual(subprocess.run(["pgrep", "-f", f"sleep {self.seconds}"], capture_output=True).returncode, 0)

    def test_an_unpacking_that_is_stopped(self):
        (self.folder / "bin").mkdir()
        tar = self.folder / "bin/tar"
        tar.write_text(f'#!/bin/sh\ntouch "$4/part"; touch "{self.folder}/ready"; exec sleep 60\n')
        tar.chmod(0o755)
        (self.cache / ".install-other").mkdir(parents=True, mode=0o700)    # another first start, which goes on
        self.cache.chmod(0o700)
        path = self.env["PATH"]
        self.env["PATH"] = f"{self.folder / 'bin'}:{path}"
        for sign in signal.SIGINT, signal.SIGTERM, signal.SIGHUP:
            for how in os.kill, os.killpg:
                with self.subTest(sign.name, how=how.__name__):
                    self.assertEqual(self.stopped(lambda pid: how(pid, sign), "--help"), (130, "", "hence: stopped\n"))
                    self.assertEqual([x.name for x in self.cache.iterdir()], [".install-other"])
        # Then while the files are written to the disk, which the launcher does itself.
        self.env["PATH"] = path
        (self.folder / "slow.cjs").write_text(f"""const fs = require('fs'), open = fs.promises.open;
fs.promises.open = async (...x) => {{ fs.writeFileSync({json.dumps(str(self.folder / "ready"))}, ''); await new Promise(r => setTimeout(r, 300)); return open(...x); }};""")
        self.env["NODE_OPTIONS"] = f"--require={self.folder / 'slow.cjs'}"
        for sign in signal.SIGINT, signal.SIGTERM, signal.SIGHUP:
            with self.subTest(sign.name, writing=True):
                self.assertEqual(self.stopped(lambda pid: os.kill(pid, sign), "--help"), (130, "", "hence: stopped\n"))
                self.assertEqual([x.name for x in self.cache.iterdir()], [".install-other"])
        # Then while the launcher is still busy with the start of tar, where a signal once ended it alone, and right after it has made the folder.
        # Whether that moment is met does not depend on luck: the launcher stands still there, longer than this test needs to send the signal.
        self.env["PATH"] = f"{self.folder / 'bin'}:{path}"
        hold = f"fs.writeFileSync({json.dumps(str(self.folder / 'ready'))}, ''); Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 500);"
        tar.write_text('#!/bin/sh\ntouch "$4/part"; exec sleep 60\n')
        for where, text in (("start", f"const cp = require('child_process'), of = cp.spawn; cp.spawn = (...x) => {{ const child = of(...x); {hold} return child; }};"),
                            ("folder", f"const of = fs.mkdtempSync; fs.mkdtempSync = (...x) => {{ const made = of(...x); {hold} return made; }};")):
            (self.folder / "held.cjs").write_text(f"const fs = require('fs'); {text}")
            self.env["NODE_OPTIONS"] = f"--require={self.folder / 'held.cjs'}"
            for sign in signal.SIGINT, signal.SIGTERM, signal.SIGHUP:
                for how in os.kill, os.killpg:
                    with self.subTest(sign.name, where=where, how=how.__name__):
                        self.assertEqual(self.stopped(lambda pid: how(pid, sign), "--help"), (130, "", "hence: stopped\n"))
                        self.assertEqual([x.name for x in self.cache.iterdir()], [".install-other"])
        self.env["PATH"] = path
        del self.env["NODE_OPTIONS"]
        self.hence("--help")

    def test_a_program_that_ends_without_an_answer(self):
        """The files are as they were unpacked, and still the program did not come to its end."""
        engine = self.folder / "engine"
        whole = (engine / "scripts/hence.py").read_text()
        for text, code in ("", 0), (whole[:whole.index("if __name__ ==")], 0), ("raise SystemExit(3)", 3):
            with self.subTest(text=len(text)):
                (engine / "scripts/hence.py").write_text(text)
                self.pack(engine, self.folder / "package/npm")
                self.assertRegex(self.hence("--help", code=1), "^hence: The command ended without an answer. The engine in .* may be damaged")

    def test_a_program_that_a_signal_ends(self):
        """Node outlives SIGPIPE, SIGXFSZ and SIGUSR1. When the launcher sent itself the signal of the program, it ended with 0 after
        these, which means verified."""
        (self.folder / "engine/scripts/hence.py").write_text("""import os, resource, signal
number = int(os.environ["DIE"])
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
if number != signal.SIGKILL:
    signal.signal(number, signal.SIG_DFL)
os.kill(os.getpid(), number)
""")
        self.pack(self.folder / "engine", self.folder / "package/npm")
        # These do not end a program. After the others that do not either, this one ends with 0 and without an answer.
        for number in sorted(signal.valid_signals() - {signal.SIGSTOP, signal.SIGTSTP, signal.SIGTTIN, signal.SIGTTOU}):
            with self.subTest(number):
                self.env["DIE"] = str(int(number))
                run = subprocess.run(["node", self.folder / "package/npm/hence.cjs", "--help"], cwd=self.folder, env=self.env, text=True, capture_output=True)
                ended = re.fullmatch(r"hence: SIG\w+ has ended the command\n", run.stderr)
                self.assertEqual(run.returncode, 128 + number if ended else 1, run.stderr)
                if number in (signal.SIGKILL, signal.SIGPIPE, signal.SIGXFSZ, signal.SIGUSR1, signal.SIGTERM, signal.SIGINT, signal.SIGSEGV):
                    self.assertTrue(ended, run.stderr)
                elif not ended:
                    self.assertIn("The command ended without an answer", run.stderr)

    def test_an_output_that_cannot_be_written(self):
        """It is no damage of the engine, and it does not end with 0 either."""
        for command, reason in (("node package/npm/hence.cjs --help > /dev/full", "No space left on device"),
                                ("set -o pipefail; node package/npm/hence.cjs --help | true", "Broken pipe")):
            with self.subTest(command):
                run = subprocess.run(["bash", "-c", command], cwd=self.folder, env=self.env, text=True, capture_output=True)
                self.assertEqual((run.returncode, len(run.stderr.splitlines())), (1, 1), run.stderr)
                self.assertIn(reason, run.stderr)


class Stop(unittest.TestCase):
    def test_a_signal_while_a_program_starts(self):
        """The program runs already, and nobody knows its number yet. It has to end too, in the main thread and in others."""
        number = 2 * 10**7 + os.getpid()
        with TemporaryDirectory() as tmp:
            for where in "core_stop.output(command)", "pooled()":
                with self.subTest(where):
                    run = subprocess.run([sys.executable, "-B", "-c", f"""
import os, signal, subprocess, sys
sys.path.insert(0, {str(ROOT / "scripts")!r})
import core_native, core_stop
start = subprocess.Popen
def slow(*args, **options):
    run = start(*args, **options)
    os.kill(os.getpid(), signal.SIGTERM)
    return run
subprocess.Popen = slow
def pooled():
    # as core_native.build does it
    with core_native.ThreadPoolExecutor(1) as pool:
        try:
            pool.submit(core_stop.output, command, core_native.running).result()
        except BaseException:
            for run in list(core_native.running):
                core_stop.end(run)
            raise
command = ["sleep", "{number}"]
core_stop.ready()
try:
    {where}
except KeyboardInterrupt:
    print("stopped")
"""], cwd=tmp, text=True, capture_output=True, timeout=60)
                    self.assertEqual((run.returncode, run.stdout), (0, "stopped\n"), run.stderr)
                    self.assertNotEqual(subprocess.run(["pgrep", "-f", f"sleep {number}"], capture_output=True).returncode, 0)


class Text(unittest.TestCase):
    def test_a_property_names_the_creation_code_that_it_is_about(self):
        found = dict(name="Small", contract="Count", status="proved", claims=[], open=[], assumptions=[],
                     native=["a", "b"], solvers=["c"], package=dict(creationSha256="0b12", runtimeSha256="0b34"))
        text = "\n".join(core_property.show(found))
        self.assertIn("created with the creation code of the package", text)
        self.assertIn("0b12", text)
        self.assertIn("1 answers of Z3 or cvc5 and 2 results of compiled Lean code", text)

    def test_every_condition_of_a_report_is_shown(self):
        row = core_report.entry("f()", 1234, calls=1, reverts=[dict(kind="require", condition="a < b", line=7), dict(kind="gas", condition="gas", line=None)])
        report = core_report.report(b"s", b"c", b"r", 2**24, core_report.entry("constructor", 5), [row], clock=64,
                                    premises=[dict(assumption="Fair", condition="0 < price()", line=3, method="price()")],
                                    computed=[dict(contract="A", table="fees", line=9, condition="free + fees == 100")],
                                    deployment=[dict(contract="A", callee="B", condition="Look at B.")],
                                    callees=[dict(contract="B", sourceSha256="01", creationSha256="0b12", runtimeSha256="0b34")])
        text = "\n".join(core_explain.report(report, "out"))
        for part in ("f()  at most 1,234 gas, and what the contracts use that it calls or creates", "line 7: a < b", "below 2^64 seconds",
                     "Fair, line 3: 0 < price()", "fees of A, line 9: free + fees == 100", "Look at B.", "No call was tried.", "creation code SHA-256 0b12"):
            self.assertIn(part, text)

    def test_the_report_names_the_limits_of_the_theorem(self):
        static = dict(kind="static-write", condition="it runs inside a static call and has an effect", line=None)
        said = {}
        for name, rows, more in ("plain", [], {}), ("writes", [static], {}), ("upgraded", [static], dict(upgrade=dict(
                [("from", "One")], by="keeper", method="upgradeTo(address)", gas=5678, trust="keeper is trusted", dropped=[]))):
            report = core_report.report(b"s", b"c", b"r", 2**24, core_report.entry("constructor", 5), [core_report.entry("f()", 1234, reverts=rows)], **more)
            said[name] = "\n".join(core_explain.report(report, "out"))
            self.assertIn("The price of a transaction itself comes on top of this gas.", said[name])
            # This is the only assumption about the hash function.
            self.assertRegex(said[name], "The theorem says nothing once two table entries share a slot\\.\\s+If Keccak-256 behaves like a random function")
            self.assertIn("constructor  at most 5 gas\n  reverts only if it gets less gas\n", said[name])
        # A creation also fails if its arguments cannot be read, and the list of reasons does not have that.
        sent = dict(kind="abi", condition="ether is sent", line=None)
        report = core_report.report(b"s", b"c", b"r", 2**24, core_report.entry("constructor", 5, reverts=[sent]), [],
                                    example=dict(arguments=[7], value=0, time=0, sender=1))
        self.assertIn("  reverts only if it gets less gas, the bytes behind the creation code are no arguments that it accepts, or if\n    ether is sent\n",
                      "\n".join(core_explain.report(report, "out")))
        for part, where in ("the EVM takes all its gas", {"writes", "upgraded"}), ("At a call depth of 1024 the upgrade", {"upgraded"}):
            self.assertEqual({name for name, text in said.items() if part in text}, where)

    def test_the_gas_of_an_upgrade_has_no_upper_bound(self):
        """The theorem bounds the gas of a call from above only as long as nobody upgrades. See `Does` in Versions.lean and `Package.Passes`."""
        upgrade = dict([("from", "One")], by="keeper", method="upgradeTo(address)", gas=5678, trust="keeper is trusted", dropped=[])
        report = core_report.report(b"s", b"c", b"r", 2**24, core_report.entry("constructor", 5),
                                    [core_report.entry("f()", 1234, gasAfterUpgrade=3456)], upgrade=upgrade)
        text = "\n".join(core_explain.report(report, "out"))
        self.assertIn("f()  at most 1,234 gas. After an upgrade 3,456 gas is enough\n", text)
        self.assertIn("keeper calls upgradeTo(address). 5,678 gas is enough for that\n", text)
        # The first version has a bound for this method only if the call is refused.
        gate = dict(by="keeper", method="upgradeTo(address)", trust="keeper is trusted", version=1)
        report = core_report.report(b"s", b"c", b"r", 2**24, core_report.entry("constructor", 5),
                                    [core_report.entry("f()", 1234), core_report.entry("upgradeTo(address)", 2345, calls=1)], upgradeable=gate)
        text = "\n".join(core_explain.report(report, "out"))
        self.assertIn("f()  at most 1,234 gas\n", text)
        self.assertIn("upgradeTo(address)  at most 2,345 gas if keeper does not call it. The theorem has no bound for a call by keeper\n", text)

    def test_the_compiler_of_the_engine_is_named(self):
        """Its machine code also runs the native checks, so a reader has to trust it."""
        for tactics in "compiled", "interpreted":
            text = "\n".join(core_explain.report(core_report.report(b"s", b"c", b"r", 2**24, core_report.entry("constructor", 5), [], tactics=tactics), "out"))
            self.assertEqual("C compiler that ships with Lean" in text, tactics == "compiled")

    def test_numbers_near_a_power_of_two(self):
        big = 2**256
        for inside, plain, text in ((True, f"(x + {big-1}) % {big} ≤ y", "(x + (2^256 - 1)) % 2^256 ≤ y"), (True, f"n < {big}", "n < 2^256"),
                                    (True, f"n ≤ {2**64+5}", "n ≤ 2^64 + 5"), (False, f"locked {big-1} → {big-3}", "locked 2^256 - 1 → 2^256 - 3"),
                                    (True, f"x_{big} = {10**30}", f"x_{big} = {10**30}")):
            self.assertEqual(core_explain.short(plain, inside), text)
        said = "\n".join(core_explain.rejection(core.Rejected("condition", f"x < {big}", "f()", assumptions=[f"y : y < {big}"])))
        self.assertIn("    x < 2^256\n", said)
        self.assertIn("      y : y < 2^256", said)

    def test_an_example_stands_without_the_open_proof(self):
        """Numbers that break a rule are the answer. The words of Lean come only on request, and the message says how. Without numbers, or
        without the name of a rule, they are all that the reader has."""
        example = {"call": [("n", 2)], "state": [("sold", 0, 2)], "sampled": False}
        rule = {"line": 3, "condition": "free + sold <= 500"}
        row = dict(method="sell(uint256)", line=8, path="success 2.3", goal="word_1 + n ≤ 500", assumptions=["word_1 : Nat"])
        values = lambda *found: {"unknown": [{"field": "b", "values": v} for v in found]}
        for more, goal, facts in (({"example": example, "invariants": [rule]}, False, False), ({"example": example}, True, False), (values((0, 1)), False, False),
                                  (values((0, 1), None), True, True), ({"example": None, "invariants": [rule]}, True, True), ({}, True, True)):
            exc = core.Rejected("condition", "")
            exc.open = [row | more]
            short, long = ("\n".join(core_explain.rejection(exc, *proof)) for proof in ((False,), ()))
            self.assertEqual((row["goal"] in short, "word_1 : Nat" in short, "--show-proof" in short), (goal, facts, not facts), more)
            self.assertTrue(row["goal"] in long and "word_1 : Nat" in long and "--show-proof" not in long, more)

    def test_a_rejection_says_how_much_it_leaves_out(self):
        facts = [f"fact {i}" for i in range(20)]
        text = "\n".join(core_explain.rejection(core.Rejected("condition", "x < y", "f()", line=4, path="success 1", assumptions=facts)))
        self.assertIn("  f(), line 4, success 1\n    x < y\n", text)
        self.assertIn("8 facts more", text)
        self.assertNotIn("fact 7\n", text)
        self.assertTrue(text.endswith("fact 19"))


if __name__ == "__main__":
    os.environ.pop("PYTHONHOME", None)
    unittest.main()
