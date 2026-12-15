"""Untrusted routing, constructor and getter hints from named Fixed DSL declarations."""
from dataclasses import dataclass
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
if not __package__:  # Also used by standalone backend scripts.
    import sys
    sys.path.insert(0, str(ROOT))
from scripts import lake_build

DRIVER = ROOT / "scripts/FixedCatalogue.lean"
CONSTRUCTOR = ROOT / "scripts/FixedConstructor.lean"
GETTERS = ROOT / "scripts/FixedGetters.lean"


def catalogue(rows):
    """Map bare backend labels to selectors, wire widths and event topics."""
    methods, events = {}, {}
    selectors = set()
    for name, tag, width, view in rows["methods"]:
        if name in methods:
            raise ValueError(f"ambiguous method label {name}")
        if tag in selectors:
            raise ValueError(f"duplicate selector {tag:#010x}")
        methods[name] = (tag, width, view)
        selectors.add(tag)
    for name, topic in rows["events"]:
        if name in events:
            raise ValueError(f"ambiguous event label {name}")
        events[name] = topic
    return methods, events


def _lake(*args, source=None):
    result = lake_build.run(ROOT, *args, input=source, text=True, stdout=subprocess.PIPE)
    if result.returncode:
        raise RuntimeError(f"lake {' '.join(args)} failed:\n{result.stdout}")
    return result.stdout


def validate_names(*names):
    for name in names:
        if not all(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", part) for part in name.split(".")):
            raise ValueError(f"expected a Lean declaration name, got {name!r}")


def _evaluate(module, declaration, driver, action, *dependencies):
    validate_names(module, declaration)
    _lake("build", module, *dependencies)
    source = f"import {module}\n{driver.read_text()}\n#eval {action} {declaration}\n"
    return json.loads(_lake("env", "lean", "--stdin", source=source))


def infer_constructor(module, ctor, encode):
    """Propose writes and width. The certificate rechecks both on symbolic inputs."""
    validate_names(ctor)
    data = _evaluate(module, encode, CONSTRUCTOR, f"FormalEVM.IR.Auto.Batch.Timed.printPlan {ctor}",
                     "FormalEVM.IR.Auto.Batch.Infer")
    return data.pop("width"), data


def load(module, interface):
    """Build the DSL module and evaluate only the named interface in Lean."""
    return catalogue(_evaluate(module, interface, DRIVER, "FormalEVM.DSL.Fixed.Interface.catalogue",
                               "FormalEVM.DSL.Fixed.Core", "FormalEVM.EVM.Keccak"))


@dataclass(frozen=True)
class Getter:
    name: str
    slot: int
    kind: str
    count: int | None


@dataclass(frozen=True)
class Getters:
    """DSL order for proof obligations, stable scalar-first order for code layout."""
    rows: tuple[Getter, ...]

    @classmethod
    def parse(cls, data):
        rows = tuple(Getter(*row) for row in data)
        if len({r.name for r in rows}) != len(rows):
            raise ValueError("ambiguous getter labels")
        for r in rows:
            width = 1 if r.count is None else r.count
            if not (0 <= r.slot and 0 < width < 2**256 and r.slot + width <= 2**256):
                raise ValueError(f"invalid getter range for {r.name}")
        return cls(rows)

    @property
    def names(self):
        return tuple(r.name for r in self.rows)

    @property
    def scalars(self):
        return {r.name: r.slot for r in self.rows if r.count is None}

    def arity(self, row):
        return int(row.count is not None)

    def emit(self, arm, emit, *, arg, reject, reply):
        """The caller owns the ABI entry guard, rejection target and return path."""
        for name, slot in self.scalars.items():
            arm(name)
            emit(f"{slot} SLOAD {reply}")
        for r in self.rows:
            if r.count is None:
                continue
            arm(r.name)
            offset = f"{r.slot} ADD " if r.slot else ""
            if r.count >= 256 and r.count & (r.count - 1) == 0:
                guard = f"{arg} {r.count.bit_length() - 1} SHR"
            else:
                guard = f"{r.count} {arg} LT ISZERO"
            emit(f"{guard} {reject} {arg} {offset}SLOAD {reply}")


def load_getters(module, fields):
    return Getters.parse(_evaluate(module, fields, GETTERS, "FormalEVM.IR.Auto.Surface.getters",
                                   "FormalEVM.IR.Auto.FieldRead"))
