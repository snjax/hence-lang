#!/usr/bin/env python3
"""The `hence` command, called from a folder of the user."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "scripts"), str(ROOT / "untrusted")]
import core
import core_explain
import core_property
import core_report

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

    def test_a_contract_of_the_user(self):
        text = self.hence("explain", NAME)
        self.assertIn("add(uint256)\n  can revert if\n", text)
        self.assertIn("    line 6: 100 < count + n\n", text)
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

    def test_properties_of_the_user(self):
        rules = self.folder / "Rules.hence"
        rules.write_text(f'import "{NAME}"\nproperty Small of Count {{ count <= 100 }}\n')
        self.assertIn("Small of Count: proved", self.hence("prove", "Rules.hence"))
        rules.write_text(f'import "{NAME}"\nproperty Small of Count {{ count <= 99 }}\n')
        self.assertIn(f"fails in add(uint256), {NAME}, line", self.hence("prove", "Rules.hence", code=3))

    def test_what_it_cannot_read(self):
        """A message for the user and an exit code, but no package."""
        (self.folder / "Broken.hence").write_text(COUNT.replace("state count: UInt", "state count UInt"))
        (self.folder / "empty").mkdir()
        for args, reason, code in (
                (("explain", "Broken.hence"), "line 2: expected", 3),
                (("build", "Broken.hence", "out"), "Rejected  source", 3),
                (("build", "empty", "out"), "is a folder", 2),
                (("build", "missing.hence", "out"), "missing.hence", 1),
                (("build", NAME, "out", "--fast"), "unrecognized arguments: --fast", 2),
                (("prove", NAME), "expected a property", 3),
                (("verify", NAME, "empty"), "the package lacks", 3),
                (("compile", NAME), "there is no command compile", 2),
                ((), "hence build SOURCE PACKAGE", 2)):
            with self.subTest(args, reason=reason):
                self.assertIn(reason, self.hence(*args, code=code))
        self.assertFalse((self.folder / "out").exists())

    def test_help(self):
        text = self.hence("--help")
        for name in "examples", "explain", "build", "verify", "prove":
            self.assertIn(f"  hence {name} ", text)
        self.assertIn("--callee SOURCE PACKAGE", self.hence("build", "--help"))

    def test_the_examples(self):
        self.assertIn("File exists", self.hence("examples", code=1))
        self.assertEqual((self.folder / NAME).read_text(), COUNT)
        self.folder = self.folder / "new"
        self.folder.mkdir()
        self.assertEqual(self.hence("examples"), "Created examples/\n")
        self.assertEqual((self.folder / NAME).read_bytes(), (ROOT / NAME).read_bytes())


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
                                    deployment=[dict(contract="A", callee="B", condition="Look at B.")],
                                    callees=[dict(contract="B", sourceSha256="01", creationSha256="0b12", runtimeSha256="0b34")])
        text = "\n".join(core_explain.report(report, "out"))
        for part in ("f()  at most 1,234 gas, and what the contracts use that it calls or creates", "line 7: a < b", "below 2^64 seconds",
                     "Fair, line 3: 0 < price()", "Look at B.", "No call was tried.", "creation code SHA-256 0b12"):
            self.assertIn(part, text)

    def test_the_compiler_of_the_engine_is_named(self):
        """Its machine code also runs the native checks, so a reader has to trust it."""
        for tactics in "compiled", "interpreted":
            text = "\n".join(core_explain.report(core_report.report(b"s", b"c", b"r", 2**24, core_report.entry("constructor", 5), [], tactics=tactics), "out"))
            self.assertEqual("C compiler that ships with Lean" in text, tactics == "compiled")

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
