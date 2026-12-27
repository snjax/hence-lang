"""The packages that `hence build` writes, without a proof, for tests that run their code.

A test that calls the compiler with options of its own can run another code than the one that is proved and published. So
the driver compiles here as well, with the options that tests/core/milestones.json gives the proof. Only the check of the
package is left out. Nothing is proved about it, and nobody may publish it.
"""
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import core
from backend.core import codegen, placement

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = json.loads((ROOT / "tests/core/milestones.json").read_text())
CASES = {ROOT / c["source"]: c for m in MANIFEST["milestones"] for c in m["cases"]}


def options(source):
    """How the proof of SOURCE builds it. A source without a milestone has the defaults of the driver."""
    case = CASES.get(Path(source).resolve(), {})
    return {"clock": case.get("clock"), "apart": case.get("apart", False), "estimates": case.get("estimates", True)}


def digest(code):
    return sha256(code).hexdigest()


class Packages:
    """Packages in a folder that is gone at the end. PROVED has verified packages, for example those that untrusted/core_suite.py
    --build --packages leaves. Then every contract of them that is built with the options of its proof has to have that code."""

    def __init__(self, proved=None):
        self.folder, self.made, self.proved, self.same = TemporaryDirectory(prefix="unproved-"), [], None, set()
        if proved is not None:
            files = [*Path(proved).rglob("hints.json")]
            self.proved = {}
            for f in files:
                if (code := f.with_name("runtime.hex")).exists() and "name" in (hints := json.loads(f.read_text())):
                    self.proved.setdefault(hints["name"], set()).add(digest(core.read_image(code)))
            if not self.proved:
                raise SystemExit(f"{proved} holds no packages")

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.folder.cleanup()

    def build(self, source, callees=(), address=None, **other):
        """What the compiler made for SOURCE: the output, that of its library at ADDRESS, and the options. CALLEES are earlier
        sources. OTHER replaces options of the proof, and such a code is not compared with a proved one."""
        source = Path(source).resolve()
        chosen, seen = options(source) | other, []

        def noted(real):
            def call(*args, **more):
                out = real(*args, **more)
                seen.append(out if isinstance(out, tuple) else (out, None))
                return out
            return call
        folder = Path(self.folder.name) / str(len(self.made))
        near = [next((s, f) for s, f, o in reversed(self.made) if s == Path(c).resolve() and o["clock"] in (None, chosen["clock"])) for c in callees]
        with patch.object(core, "verify", lambda *_, **__: dict(methods=[], example=None, storage={}, engraved={})), patch.object(codegen, "compile", noted(codegen.compile)), \
                patch.object(placement, "compile", noted(placement.compile)):
            core.build(source, folder, MANIFEST["blockGasLimit"], near, address=address, **chosen)
        image = core.read_image(folder / "creation.hex")
        out, *rest = next(x for x in reversed(seen) if x[0].creation == image)
        self.made.append((source, folder, chosen))
        name = out.hints["name"]
        if self.proved is not None and name in self.proved and address is None and chosen == options(source):
            if digest(out.runtime) not in self.proved[name]:
                raise SystemExit(f"{name}: this code is not the proved one. Here its hash is {digest(out.runtime)}, and "
                                 f"the proved packages have {', '.join(sorted(self.proved[name]))}")
            self.same.add(name)
        return out, rest[0], chosen


def shares(out):
    """Whether two fields of this contract stand in one storage word."""
    return any(len(word) > 1 for family in out.program.families.values() for word in family.words)
