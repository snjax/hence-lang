#!/usr/bin/env python3
"""The library of compiled tactics: which one is loaded, and who loads it.

The engine has to be compiled before (see scripts/core.py). No C compiler outside Lean's own is used."""
import contextlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest import mock

import core
import core_native as native

SOURCE = core.ROOT / "examples/auto/Limits.hence"
# Loading this library leaves a file behind. Lean's compiler comes without the headers of the system.
TRACE = 'int creat(const char *, unsigned); char *getenv(const char *);\n__attribute__((constructor)) static void f(void) { creat(getenv("TRACE"), 0600); }\n'


class Library(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.enterContext(mock.patch.object(native, "FOLDER", self.root / "native"))
        self.enterContext(mock.patch.dict(os.environ, {"TRACE": str(self.root / "loaded")}))
        os.environ.pop(native.SWITCH, None)

    def test_clean_build_includes_every_entry_module(self):
        # Looking at .lake would let a previous theorem check hide a missing build target.
        with mock.patch.object(native, "ROOT", self.root), mock.patch.object(native, "ROOTS", ("Hence.Theory",)):
            folder = self.root / "Hence/Core"
            folder.mkdir(parents=True)
            (folder / "One.lean").touch()
            (folder.parent / "Theory.lean").touch()
            with mock.patch.object(sys, "argv", ["core_native.py"]), mock.patch.object(subprocess, "run") as run:
                run.return_value.returncode = 1
                self.assertEqual(native.main(), 1)
                run.assert_called_once_with(["lake", "build", "Hence.Core.One", "Hence.Theory"], cwd=self.root)

    def engine(self):
        """A copy of two small modules in place of the engine."""
        self.enterContext(mock.patch.object(native, "CODE", self.root / "ir"))
        self.enterContext(mock.patch.object(native, "ROOTS", ("Hence.B", "Hence.Missing")))
        (self.root / "ir/Hence").mkdir(parents=True)
        for name, more in ("A", ""), ("B", " public import Hence.A"):
            native.file(f"Hence.{name}").write_text(f"// Lean compiler output\n// Module: Hence.{name}\n"
                                                    f"// Imports: public import Init{more}\n__attribute__((visibility(\"default\"))) int {name} = 1;\n")

    def test_only_a_matching_library_is_loaded(self):
        self.engine()
        self.assertIsNone(native.current())
        # Lean brings its own compiler. No other is in this path.
        tools = self.root / "bin"
        tools.mkdir()
        for name in "lean", "leanc", "lake":
            (tools / name).symlink_to(shutil.which(name))
        with mock.patch.dict(os.environ, {"PATH": str(tools), "LEAN_CC": "/nonexistent"}):
            library, count = native.build(2)
        self.assertEqual((native.current(), count), (library, 2))
        for module in "Hence.A", "Hence.B":
            path = native.file(module)
            text = path.read_text()
            path.write_text(text.replace("= 1", "= 2"))
            self.assertIsNone(native.current(), f"{module} has changed")
            path.write_text(text)
            self.assertEqual(native.current(), library)
        with mock.patch.object(native, "lean", return_value=b"another version"):
            self.assertIsNone(native.current())
        with mock.patch.object(native, "OPTIONS", ("-O0",)):
            self.assertIsNone(native.current())
        with mock.patch.dict(os.environ, {native.SWITCH: "interpreted"}):
            self.assertIsNone(native.current())
        # The library of an older engine under the name of the present one, and a damaged library.
        whole = library.read_bytes()
        library.write_bytes(whole[:-1])
        self.assertIsNone(native.current())
        library.write_bytes(whole)
        native.file("Hence.A").write_text(native.file("Hence.A").read_text().replace("= 1", "= 3"))
        newer, count = native.build(2)
        self.assertEqual((native.current(), count), (newer, 1))
        self.assertEqual(list(native.FOLDER.glob("*.so")), [newer])
        shutil.copy(newer, library)
        native.file("Hence.A").write_text(native.file("Hence.A").read_text().replace("= 3", "= 1"))
        self.assertEqual(library.name.split("-")[1], native.key(native.modules()))
        library.write_bytes(newer.read_bytes())
        self.assertIsNone(native.current())

    def test_no_compiler(self):
        self.engine()
        with (mock.patch.dict(os.environ, {"PATH": "/usr/bin:/bin"}), mock.patch.object(sys, "argv", ["core_native", "--only"]),
              mock.patch.object(native, "lean", return_value=b"Lean"), contextlib.redirect_stderr(io.StringIO()) as said):
            self.assertEqual(native.main(), 1)
        self.assertIn("leanc is missing, so the tactics stay interpreted", said.getvalue())

    def drive(self, *args):
        """Run the driver in this process. Returns its report, what it says and whether Lean loaded the library."""
        out, err = io.StringIO(), io.StringIO()
        with mock.patch.object(sys, "argv", ["core", *map(str, args)]), contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = core.main()
        self.assertEqual(code, 0, err.getvalue())
        loaded = self.root / "loaded"
        seen = loaded.exists()
        loaded.unlink(missing_ok=True)
        return json.loads(out.getvalue()), err.getvalue(), seen

    def test_who_loads_it(self):
        # A library that matches the engine and tells that it was loaded.
        native.FOLDER.mkdir()
        source, library = self.root / "trace.c", self.root / "trace.so"
        source.write_text(TRACE)
        native.compiler("-shared", "-fPIC", "-o", library, source)
        name = f"core-{native.key(native.modules())}-{native.digest(library.read_bytes())}.so"
        shutil.copy(library, native.FOLDER / name)
        package = self.root / "package"
        built, _, seen = self.drive("build", SOURCE, package)
        self.assertEqual((built["tactics"], seen), ("compiled", True))
        report, _, seen = self.drive("verify", SOURCE, package)
        self.assertEqual((report["tactics"], seen), ("compiled", True))
        self.assertEqual(built, report)
        # An option does without it.
        report, _, seen = self.drive("verify", SOURCE, package, "--tactics", "interpreted")
        self.assertEqual((report["tactics"], seen), ("interpreted", False))
        self.assertEqual(built | {"tactics": None}, report | {"tactics": None})
        # Without a library build goes on and says so.
        (native.FOLDER / name).unlink()
        report, said, seen = self.drive("build", SOURCE, self.root / "second")
        self.assertEqual((report["tactics"], seen), ("interpreted", False))
        self.assertIn("the tactics run interpreted", said)


if __name__ == "__main__":
    unittest.main()
