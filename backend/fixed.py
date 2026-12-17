"""Untrusted routing, constructor and getter hints from named Fixed DSL declarations."""
from contextvars import ContextVar
from dataclasses import dataclass
from functools import wraps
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


class EntryCoverage:
    """Record the actual gates emitted by a backend before resolving jumps.

    Fixed.catalogue has checked label and selector uniqueness. This early
    diagnostic does not replace the Lean replay of the dispatch table.
    """
    def __init__(self, methods):
        self._methods = methods
        self._pending = set(methods)

    def take(self, name):
        if name not in self._methods:
            raise ValueError(f"undeclared ABI method {name}")
        if name not in self._pending:
            raise ValueError(f"multiple emitters for ABI method {name}")
        self._pending.remove(name)
        return self._methods[name]

    def finish(self):
        if self._pending:
            raise ValueError(f"missing emitters for ABI methods: {', '.join(sorted(self._pending))}")


def _lake(*args, source=None):
    if (args[:1] == ("build",) and source is None and ROOT == lake_build.ROOT
            and lake_build.using_prebuilt_imports()):
        lake_build.build(*args[1:])  # Validate each explicit frozen import.
        return ""
    result = lake_build.run(ROOT, *args, input=source, text=True, stdout=subprocess.PIPE)
    if result.returncode:
        raise RuntimeError(f"lake {' '.join(args)} failed:\n{result.stdout}")
    return result.stdout


def validate_names(*names):
    for name in names:
        if not all(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", part) for part in name.split(".")):
            raise ValueError(f"expected a Lean declaration name, got {name!r}")


@dataclass(frozen=True)
class _Request:
    modules: tuple[str, ...]
    drivers: tuple[Path, ...]
    options: str
    expression: str


class _Collect(Exception):
    """Stop before decoding when collecting the one request per plan."""


_current = ContextVar("fixed_queries", default=None)


def query(module, expression, *dependencies, drivers=(), options=""):
    """Run a one-line JSON exporter, or consume its result in an active batch."""
    request = _Request((module, *dependencies), tuple(drivers), options, expression)
    rows = _current.get()
    if rows is _Collect:
        raise _Collect(request)
    if rows is None:
        rows = _run([request])
    if request not in rows:
        raise ValueError("Fixed query changed during compilation")
    # Parsers may mutate their input. Never share parsed data across compiles.
    return json.loads(rows[request])


def _source(requests):
    modules = dict.fromkeys(m for q in requests for m in q.modules)
    imports = dict.fromkeys(f"import {m}" for m in modules)
    blocks = []
    for path in dict.fromkeys(path for q in requests for path in q.drivers):
        body = []
        for line in path.read_text().splitlines():
            if line.startswith("import "):
                imports[line] = None
                name = line.split()[1]
                if name.split(".")[0] not in {"Init", "Lean", "Std"}:
                    modules[name] = None
            else:
                body.append(line)
        blocks.extend(["section", *body, "end"])
    for i, q in enumerate(requests):
        # Keep options local. Marker and value share one action, so extra
        # lines or reordered responses cannot shift the following exports.
        action = f'IO.println "fixed-{i}" *> ({q.expression})' if len(requests) > 1 else q.expression
        blocks.extend(["section", q.options, f"#eval {action}", "end"])
    return tuple(modules), "\n".join([*imports, *blocks, ""])


def _traces(modules):
    # Lake records the dependency hashes and toolchain in each target trace.
    # Without a complete snapshot we can still compile, but never reuse it.
    root = ROOT / ".lake/build/lib/lean"
    traces = []
    for m in modules:
        path = root.joinpath(*m.split("."))
        try:
            trace = path.with_suffix(".trace").read_bytes()
            if not json.loads(trace).get("depHash") or not path.with_suffix(".olean").is_file():
                return None
        except (FileNotFoundError, json.JSONDecodeError):
            return None
        traces.append(trace)
    return tuple(traces)


def _run(requests, cache=None):
    modules, source = _source(requests)
    _lake("build", *modules)
    traces = _traces(modules) if cache is not None else None
    key = source, traces
    if traces and (saved := cache.get()) and saved[0] == key:
        lines = saved[1]
    else:
        lines = _lake("env", "lean", "--stdin", source=source).splitlines()
        if len(requests) > 1:
            if lines[::2] != [f"fixed-{i}" for i in range(len(requests))]:
                raise ValueError("unexpected Fixed query markers")
            lines = lines[1::2]
        if len(lines) != len(requests):
            raise ValueError("unexpected Fixed query count")
        if cache is not None:
            for line in lines:
                json.loads(line)
            if traces and traces == _traces(modules):
                cache.set((key, tuple(lines)))
    return dict(zip(requests, lines, strict=True))


class Batch:
    """Group independent one-export loaders into a single Lean process.

    During discovery only the arguments to query may be computed. Other
    registered plans can be passed through to the parser but their values
    must not influence the request itself. Replay checks the exact request.
    """
    def __init__(self):
        self._loaders = []
        self._last = ContextVar("fixed_last", default=None)
        self._values = ContextVar("fixed_plans", default=None)

    def plan(self, loader):
        self._loaders.append(loader)

        @wraps(loader)
        def load():
            if _current.get() is _Collect:
                return None
            values = self._values.get()
            if values is None:
                return self.compile(load)() if self._last.get() else loader()
            if loader not in values:
                values[loader] = loader()
            return values[loader]

        load.cache_clear = lambda: self._last.set(None)
        return load

    def compile(self, emit):
        @wraps(emit)
        def run(*args, **kwargs):
            if self._values.get() is not None:
                return emit(*args, **kwargs)
            token = _current.set(_Collect)
            requests = {}
            try:
                for loader in self._loaders:
                    try:
                        loader()
                    except _Collect as pending:
                        requests[pending.args[0]] = None
            finally:
                _current.reset(token)
            rows = _run(requests, self._last) if requests else {}
            token = _current.set(rows)
            active = self._values.set({})
            try:
                return emit(*args, **kwargs)
            finally:
                self._values.reset(active)
                _current.reset(token)
        return run


def _evaluate(module, declaration, driver, action, *dependencies):
    validate_names(module, declaration)
    return query(module, f"{action} {declaration}", *dependencies, drivers=(driver,))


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


def address_checks(types, reject, *, retained=(), fuse=False):
    checks = []
    for i, kind in enumerate(types):
        if kind == "uint256":
            continue
        if kind != "address" or 4 + i*32 >= 256:
            raise ValueError("unsupported ABI width guard")
        checks.append(f"{4 + i*32} LOAD" + (" DUP1" if i in retained else ""))
    if fuse and not retained:
        # Drop both inputs at the common rejection edge. A retained word
        # would change the stack presented to the rest of the method.
        checks = [f"{a} {b} OR" for a, b in zip(checks[::2], checks[1::2])] + (
            checks[-1:] if len(checks) % 2 else [])
    return " ".join(f"{check} 160 SHR {reject}" for check in checks)


def pair_key(owner, spender, *, window_depth=0):
    """LP.limit hashes two ABI words, with the balance range excluded by bit 161."""
    # A retained LOG frame contains both the hash length and the
    # second word's offset. A preloaded LOG topic reverses the window
    # to [size, offset] so 32 is deeper and 64 is nearer the top.
    if isinstance(window_depth, tuple):
        second, length = (f"DUP{i}" for i in window_depth)
    else:
        second, length = (f"DUP{window_depth}",) * 2 if window_depth else ("32", "64")
    return f"{owner} 0 STORE {spender} {second} STORE {length} 0 KECCAK 1 161 SHL OR"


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
    def ordinary(self):
        """Only these getters can share the exit for unexpanded memory."""
        return self

    @property
    def scalars(self):
        return {r.name: r.slot for r in self.rows if r.count is None}

    def arity(self, row):
        return int(row.count is not None)

    @property
    def first(self):
        """First physical getter, including when all getters are indexed."""
        return next((r.name for r in self.rows if r.count is None), self.rows[0].name)

    def emit(self, arm, emit, *, arg, reject, reply, share_load=False, target=None, owner=None):
        """The caller owns the ABI entry guard, rejection target and return path."""
        # Indexed range checks and slot arithmetic stay in each arm. Only
        # the final slot on the stack crosses the shared return edge.
        first = self.first if share_load else None

        def read(name):
            if target is not None:
                if name == owner:
                    return f"{target}: DEST SLOAD 0 STORE 32 0 RETURN"
                return f"@{target} JUMP"
            if not share_load:
                return f"SLOAD {reply}"
            if name == first:
                return f"reply: DEST SLOAD {reply}"
            return "@reply JUMP"

        for name, slot in self.scalars.items():
            arm(name)
            emit(f"{slot} {read(name)}")
        for r in self.rows:
            if r.count is None:
                continue
            arm(r.name)
            offset = f"{r.slot} ADD " if r.slot else ""
            if r.count >= 256 and r.count & (r.count - 1) == 0:
                guard = f"{arg} {r.count.bit_length() - 1} SHR"
            else:
                guard = f"{r.count} {arg} LT ISZERO"
            emit(f"{guard} {reject} {arg} {offset}{read(r.name)}")


@dataclass(frozen=True)
class PairGetter:
    """An ordered pair of addresses has no scalar slot."""
    name: str


@dataclass(frozen=True)
class PairGetters(Getters):
    rows: tuple[Getter | PairGetter, ...]
    pairs: tuple[str, ...]

    def __post_init__(self):
        if len(set(self.names)) != len(self.rows):
            raise ValueError("ambiguous getter labels")
        names = {row.name for row in self.rows if isinstance(row, PairGetter)}
        if len(names) != len(self.pairs) or set(self.pairs) != names:
            raise ValueError("pair getter names disagree with rows")

    @classmethod
    def parse(cls, data, pairs):
        data, pairs = tuple(data), tuple(pairs)
        ordinary = iter(Getters.parse([row for row in data if row[0] not in pairs]).rows)
        rows = tuple(PairGetter(row[0]) if row[0] in pairs else next(ordinary) for row in data)
        return cls(rows, pairs)

    @property
    def ordinary(self):
        return Getters(tuple(row for row in self.rows if isinstance(row, Getter)))

    @property
    def scalars(self):
        return self.ordinary.scalars

    @property
    def first(self):
        return self.ordinary.first if self.ordinary.rows else self.pairs[0]

    def arity(self, row):
        return 2 if isinstance(row, PairGetter) else super().arity(row)

    def emit(self, arm, emit, *, arg, reject, reply, fuse_widths=False, share_load=False):
        self.ordinary.emit(arm, emit, arg=arg, reject=reject, reply=reply, share_load=share_load)
        self.emit_pairs(arm, emit, arg=arg, reject=reject, fuse_widths=fuse_widths)

    def emit_pairs(self, arm, emit, *, arg, reject, fuse_widths, target=None, jump=False):
        for name in self.pairs:
            arm(name, address_checks(["address", "address"], reject, fuse=fuse_widths))
            # MSIZE would return the second hash operand as a second ABI word.
            # The common tail may follow either the pair hash or a hotter
            # getter. A jump must carry the completed key and no other words.
            at = f"{target}: DEST " if target else ""
            tail = f"@{target} JUMP" if target and jump else f"{at}SLOAD 0 STORE 32 0 RETURN"
            emit(f"{pair_key(arg, '36 LOAD')} {tail}")
            target = None


def load_getters(module, fields):
    return Getters.parse(_evaluate(module, fields, GETTERS, "FormalEVM.IR.Auto.Surface.getters",
                                   "FormalEVM.IR.Auto.FieldRead"))
