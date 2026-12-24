#!/usr/bin/env python3
"""The short way of a control gives the same verdict as the full one.

untrusted/core_suite.py lets the controls of a contract that is marked "long" prove only what they
change. Here one short contract goes both ways. It has calls, a lock and methods that stay open
during a call. The other tests alter its bytes and ask for a check that cannot see the fault. The
driver then has to say "partial", and the suite must not take this for a rejection."""
from collections import Counter
import contextlib
import io
import json
from pathlib import Path
import re
import shutil
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "untrusted"))
import core_suite
import core
from core_suite import DRIVER, FAST, REVERT, Failure, accept, consent, invoke, patch, read_hex, reject, write_image

SOURCE = "tests/core/small/NestedOffer.hence"
OFFER, ACCEPT = "offer(address,uint256)", "accept(address)"


class Short(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = core_suite.load()
        cls.case = next(c for row in cls.data["milestones"] for c in row["cases"] if c["source"] == SOURCE)
        (core_suite.ROOT / ".work").mkdir(exist_ok=True)
        cls.root = Path(cls.enterClassContext(TemporaryDirectory(dir=core_suite.ROOT / ".work", prefix="short-")))
        cls.source, cls.package = core_suite.ROOT / SOURCE, cls.root / "package"
        cls.limit = "--block-gas-limit", cls.data["blockGasLimit"]
        accept(DRIVER, "build", cls.source, cls.package, *cls.limit)
        # One method that always reverts. Its bytes are the only ones that differ.
        cls.altered = Path(shutil.copytree(cls.package, cls.root / "altered"))
        creation, runtime = (read_hex(cls.package / f"{k}.hex") for k in ("creation", "runtime"))
        entry, = (m["entry"] for m in json.loads((cls.package / "hints.json").read_text())["methods"] if m["signature"] == ACCEPT)
        new = patch(runtime, entry, REVERT)
        write_image(cls.altered, creation=creation.replace(runtime, new), runtime=new)

    def controls(self, **more):
        with contextlib.redirect_stdout(io.StringIO()) as said:
            names, count = core_suite.run_case({**self.case, **more}, self.data)
        self.assertEqual(count, len(names))
        return names, {name: (reason, way) for name, reason, way in
                       re.findall(r"^Rejected '(.*)' \((\w+)(?:, short way: (.*))?\)$", said.getvalue(), re.M)}

    def test_same_verdicts(self):
        names, full = self.controls()
        also, short = self.controls(long=True)
        self.assertEqual(names, also)
        # The first check is the only one that is no control.
        self.assertEqual(sorted(full), sorted(names[1:]))
        self.assertEqual({k: reason for k, (reason, _) in full.items()}, {k: reason for k, (reason, _) in short.items()})
        self.assertFalse(any(way for _, way in full.values()))
        for item in self.case["edits"]:
            self.assertEqual(short[item["name"]][1], item["method"])
        self.assertGreater(sum(way == "changed paths" for _, way in short.values()), len(names) // 2)

    def test_the_fault_is_found_where_it_is(self):
        for scope in ("--since", self.package), ("--only", ACCEPT):
            with self.subTest(scope[0]):
                reject(DRIVER, "accept reverts", "verify", self.source, self.altered, *self.limit, "--first", *FAST, *scope,
                       reasons={"condition"}, methods=[ACCEPT])

    def test_nothing_open_is_no_rejection(self):
        for package, *scope in ((self.altered, "--since", self.altered), (self.altered, "--only", OFFER),
                                (self.package, "--since", self.package), (self.package, "--only", ACCEPT)):
            with self.subTest(scope=str(scope[1]), package=package.name):
                args = "verify", self.source, package, *self.limit, "--first", *FAST, *scope
                self.assertEqual(invoke(DRIVER, *args)["status"], "partial")
                with self.assertRaisesRegex(Failure, "was accepted"):
                    reject(DRIVER, "nothing to see", *args)

    def test_a_method_that_does_not_exist_is_an_error(self):
        # All paths would be left out, and "partial" would hide the mistake.
        with self.assertRaisesRegex(Failure, "ended with an error"):
            invoke(DRIVER, "verify", self.source, self.package, *self.limit, *FAST, "--only", "accept()")

    def test_the_parts_have_every_path_once(self):
        """core_suite.py --first --part K/N lets several machines share the paths. None of them may be left out by all."""
        main = core.member(self.source, self.package)

        def proved(name, scope):
            file, log = self.root / f"{name}.lean", self.root / f"{name}.progress"
            file.write_text(core.certificate(main, [], self.limit[1], False, None, True, scope))
            core.lean(f"-Dweak.hence.core.progress={log}", "--json", file)
            lines = log.read_text().splitlines()
            return Counter(line for line, after in zip(lines, lines[1:]) if after.startswith("  proved after"))

        whole = proved("Whole", None)
        self.assertGreater(len(whole), 20)
        self.assertEqual({n for path, n in whole.items() if path[0].isdigit()}, {1})
        parts = [proved(f"Part{k}", core.Scope(part=(k, 3))) for k in (1, 2, 3)]
        self.assertTrue(all(len(x) < len(whole) / 2 for x in parts))
        self.assertEqual(sum(parts, Counter()), whole)
        folder = self.root / "part"
        consent(DRIVER, "build", self.source, folder, *self.limit, "--part", "2/3")
        self.assertEqual(read_hex(folder / "runtime.hex"), read_hex(self.package / "runtime.hex"))
        # The fault is in the paths of one method. Some part has to find it.
        found = [invoke(DRIVER, "verify", self.source, self.altered, *self.limit, "--first", *FAST, "--part", f"{k}/3")["status"] for k in (1, 2, 3)]
        self.assertIn("rejected", found)

    def test_a_package_of_which_one_method_was_checked(self):
        folder = self.root / "one"
        consent(DRIVER, "build", self.source, folder, *self.limit, "--only", ACCEPT)
        self.assertEqual(read_hex(folder / "runtime.hex"), read_hex(self.package / "runtime.hex"))


if __name__ == "__main__":
    unittest.main()
