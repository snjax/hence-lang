#!/usr/bin/env python3
"""What the npm archive in dist holds: the engine of this checkout with its pinned Python and solvers, all of it and nothing else.

    npm run bundle && python3 -B untrusted/test_archive.py

npm/test.sh installs the archive and uses it. It notices a changed, missing or additional file only if one of its commands
needs that file. Here every file is compared with the checkout, or with the downloads that npm/pack.sh keeps in .work/npm-cli.
"""
from hashlib import sha256
import io
from pathlib import Path
import re
import subprocess
import tarfile
import unittest
import zipfile

import beta_ci

ROOT = beta_ci.ROOT
OUTER = {"package.json", "LICENSE", "README.md", "npm/README.md", "npm/hence.cjs"}
SINGLE = {"LICENSE", "lake-manifest.json", "lakefile.toml", "lean-toolchain", "requirements-solvers.txt", "examples/fixed/Token.hence",
          # What the files of a user import, and nothing here does.
          "Hence/Theory.lean"}
# The command, and a tool that BETA.md describes. What they use of scripts/ belongs into the archive, the tools of our tests do not.
TOOLS = "scripts/hence.py", "scripts/core_conditions.py"
FOLDERS = "backend/core/", "backend/lift/", "examples/core/", "examples/auto/", "npm/licenses/", "Hence/Core/"
SITE = "python/lib/python3.12/site-packages/"
# Z3 would look for its library in the folder of the caller first.
MARK, OWN = b"_failures = []", b"_all_dirs = [_z3_lib_resource_path]\n"


def unpacked(data):
    """The regular files of a tar archive by name. Anything else but a folder is a fault."""
    with tarfile.open(fileobj=io.BytesIO(data)) as tar:
        rows = {f.name.removeprefix("./"): f for f in tar if not f.isdir()}
        return {name: tar.extractfile(f).read() if f.isfile() else f.type for name, f in rows.items()}


def engine():
    """The files of the checkout that belong into the archive."""
    tracked = set(subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT, text=True).split("\0")[:-1])
    found = {x for x in tracked if x.startswith(FOLDERS) and not x.endswith(".md")} | SINGLE | {*TOOLS}
    scripts = {Path(x).name: x for x in tracked if re.fullmatch(r"scripts/\w+\.(py|lean)", x)}
    todo = [x for x in found if x.startswith(("Hence/", "scripts/"))]
    while todo:
        text = (ROOT / todo.pop()).read_text()
        uses = {x.replace(".", "/") + ".lean" for x in re.findall(r"^(?:public )?import (?:all )?(Hence[\w.]*)", text, re.M)}
        # Modules, and programs that another one starts by the name of their file.
        names = [f"{x}.py" for row in re.findall(r"^\s*(?:from (\w+) import|import ([\w, ]+))", text, re.M) for x in re.split(r"[, ]+", " ".join(row))]
        uses |= {scripts[x] for x in names + re.findall(r"\b(\w+\.(?:py|lean))\b\"", text) if x in scripts}
        todo += uses - found
        found |= uses
    return {name: (ROOT / name).read_bytes() for name in found}


def bundled(folder=ROOT / ".work/npm-cli"):
    """The files of the pinned downloads that belong into the archive. npm/pack.sh has compared their digests."""
    found = {}
    for name, data in unpacked((folder / "runtime.tar.gz").read_bytes()).items():
        if (name == "python/bin/python3.12" or name.startswith("python/lib/python3.12/")) and isinstance(data, bytes) and \
                not re.search(r"/(site-packages|ensurepip)/|/lib-dynload/_dbm\.", name):
            found[name] = data
    for wheel in folder.glob("*.whl"):
        with zipfile.ZipFile(wheel) as data:
            for name in data.namelist():
                if not name.endswith("/") and (not wheel.name.startswith("z3") or re.fullmatch(r"z3/.*\.py|z3/lib/libz3\.so|.*\.dist-info/.*", name)):
                    found[SITE + name] = data.read(name)
    core = found[SITE + "z3/z3core.py"]
    found[SITE + "z3/z3core.py"] = core.replace(MARK, OWN + MARK, 1)
    return found | {SITE + "Z3-LICENSE.txt": (folder / "Z3-LICENSE.txt").read_bytes()}


def differences(files, expected):
    return ([f"{name} differs" for name in sorted(files.keys() & expected.keys()) if files[name] != expected[name]]
            + [f"{name} is missing" for name in sorted(expected.keys() - files.keys())]
            + [f"{name} does not belong there" for name in sorted(files.keys() - expected.keys())])


class Archive(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.outer = unpacked((ROOT / "dist" / beta_ci.archive_name()).read_bytes())
        cls.packed = cls.outer["package/npm/engine.tar.gz"]
        cls.files, cls.expected = unpacked(cls.packed), engine() | bundled()

    def test_the_package(self):
        rest = {name.removeprefix("package/"): data for name, data in self.outer.items()}
        self.assertEqual(rest.pop("npm/engine.sha256").decode().strip(), sha256(rest.pop("npm/engine.tar.gz")).hexdigest())
        self.assertEqual(differences(rest, {name: (ROOT / name).read_bytes() for name in OUTER}), [])

    def test_the_engine(self):
        self.assertEqual(differences(self.files, self.expected), [])

    def test_a_difference_is_found(self):
        """In the checkout's part as well as in the downloaded one."""
        for name in "Hence/Core/Sound.lean", "examples/auto/Allocation.hence", "npm/licenses/zlib.txt", SITE + "z3/lib/libz3.so", "python/bin/python3.12":
            with self.subTest(name):
                self.assertEqual(differences(self.expected | {name: self.expected[name] + b" "}, self.expected), [f"{name} differs"])
                self.assertEqual(differences({k: v for k, v in self.expected.items() if k != name}, self.expected), [f"{name} is missing"])
                self.assertEqual(differences(self.expected | {name + ".old": b""}, self.expected), [f"{name}.old does not belong there"])


if __name__ == "__main__":
    unittest.main()
