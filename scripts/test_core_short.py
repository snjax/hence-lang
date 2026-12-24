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
from core_suite import DRIVER, FAST, REVERT, STOP, Failure, accept, consent, invoke, patch, read_hex, reject, whole, write_image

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

    def test_a_run_that_leaves_nothing_out_is_no_theorem(self):
        """The earlier code has none of the paths, so all methods are proved. The constructor is not, and the driver must say so."""
        earlier = Path(shutil.copytree(self.package, self.root / "earlier"))
        write_image(earlier, runtime=whole(read_hex(self.package / "runtime.hex"), STOP))
        said, log = self.progress(self.source, self.package, earlier)
        self.assertEqual(self.prepared(log), set(range(len(self.case["methods"]) - 1)))
        self.assertNotIn("hence-report", said)
        for action in ([], ["--first"]):
            self.assertEqual(invoke(DRIVER, "verify", self.source, self.package, *self.limit, *FAST, *action, "--since", earlier)["status"], "partial")

    def test_another_source_or_storage_has_no_short_way(self):
        """The paths of the earlier package were proved for its own source and hints. The code alone does not show that these changed."""
        item = next(e for e in self.case["edits"] if e["expect"] == "stale")
        changed, folder = self.root / "changed.hence", Path(shutil.copytree(self.package, self.root / "changed"))
        changed.write_text(core_suite.edited(core_suite.joined(self.source), item))
        shutil.copy(changed, folder / "source.hence")
        hints = json.loads((self.package / "hints.json").read_text())

        def refused(source, package, message):
            args = "verify", str(source), str(package), *map(str, self.limit), *FAST, "--since", str(self.package)
            with contextlib.redirect_stdout(io.StringIO()) as out, contextlib.redirect_stderr(io.StringIO()) as err:
                self.assertEqual(core.main(list(args)), 1)
            self.assertEqual(out.getvalue(), "")
            self.assertRegex(err.getvalue(), message)

        refused(changed, folder, "needs a package of the same source")
        shutil.copy(self.package / "source.hence", folder / "source.hence")
        for key, value in dict(layout=hints["layout"] | {"entries": hints["layout"]["entries"][::-1]}, lock=None, idle=hints["idle"] + 1,
                               methods=[m | {"entry": m["entry"] + 1} for m in hints["methods"]], cuts=[{"pc": 0, "id": "new"}]).items():
            with self.subTest(key):
                (folder / "hints.json").write_text(json.dumps(hints | {key: value}))
                refused(self.source, folder, f"same hints, but these differ: {key}$")
        # A lower claim of gas is no difference, since each path is compared with it.
        lower = [m | {"gas": m["gas"] | {"max": 1}} for m in hints["methods"]]
        (folder / "hints.json").write_text(json.dumps(hints | {"methods": lower}))
        said = invoke(DRIVER, "verify", self.source, folder, *self.limit, *FAST, "--since", self.package)
        self.assertEqual({row["reason"] for row in said["open"]}, {"gas"})
        self.assertEqual({row["method"] for row in said["open"]}, {m["signature"] for m in hints["methods"]})

    def test_a_shared_function_is_checked_for_each_method(self):
        """A method without a changed path is left out, also its normal form. Every method that uses the changed function is not."""
        source, package = core_suite.ROOT / "tests/core/small/Arrived.hence", self.root / "shared"
        accept(DRIVER, "build", source, package, *self.limit)
        hints = json.loads((package / "hints.json").read_text())
        function, = hints["functions"]
        runtime, creation = (read_hex(package / f"{k}.hex") for k in ("runtime", "creation"))
        altered, new = Path(shutil.copytree(package, self.root / "shared-altered")), patch(runtime, function["entry"], REVERT)
        write_image(altered, creation=creation.replace(runtime, new), runtime=new)

        def open_in(*scope):
            said = invoke(DRIVER, "verify", source, altered, *self.limit, *FAST, *scope)
            self.assertEqual(said["status"], "rejected")
            return {row["method"] for row in said["open"]}

        names = [m["signature"] for m in hints["methods"]]
        users = {"put(uint256)", "lend(address,uint256)"}
        self.assertEqual(open_in(), users)
        self.assertEqual(open_in("--since", package), users)
        _, log = self.progress(source, altered, package)
        self.assertEqual({names[i] for i in self.prepared(log)}, users)

    def progress(self, source, package, since):
        """What Lean says about PACKAGE without the paths of SINCE, and what it has worked on."""
        file, log = self.root / "Since.lean", self.root / "since.progress"
        log.unlink(missing_ok=True)
        file.write_text(core.certificate(core.member(source, package), [], self.limit[1], False, None, True,
                                         core.Scope(read_hex(since / "runtime.hex"))))
        said, _, _ = core.lean(f"-Dweak.hence.core.progress={log}", "--json", file)
        return said, log.read_text()

    def prepared(self, log):
        """The methods whose normal form was written, by their number. Two ways without a method come before them."""
        return {int(n) - 2 for n in re.findall(r"^cases of \S*\.method_(\d+)$", log, re.M)}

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
