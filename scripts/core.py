"""Build and verify packages of the Core engine.

  build SOURCE PACKAGE     compile SOURCE, verify the result and store it
  verify SOURCE PACKAGE    verify the bytes in PACKAGE against SOURCE

The commands, the package files and the reports are those that
untrusted/core_suite.py describes. Lean checks a file that this program writes.
It holds the source text, the bytes, the storage layout and the gas bounds as
data, followed by the commands of Hence/Core/Certify.lean. The last command
prints the statement of the theorem, and a package counts as verified only if
the source and the bytes in this statement are those of the package.

A source with `upgrade from X` needs X and its package as --callee. Then one
theorem covers both versions and the step from the first to the second.

A source can import other files. The package then holds all of them in one
source.hence. The theorem is about this text, and line numbers refer to it.

A package with implementation.hex is about a contract behind a proxy. The
account has the bytes in runtime.hex, which pass every call on, and the
specification is about the bytes in implementation.hex, which another account has.

A contract that SOURCE creates needs a package too. build makes it and puts it
into PACKAGE/created/NAME, unless --callee gives one. Its source is SOURCE up to
the end of that contract. verify tests this and proves all of them together.

build and verify run the tactics as machine code, which scripts/core_native.py
makes. --tactics interpreted is several times slower and needs no C compiler.
"tactics" in the report says which it was.

Tests that alter a long contract need not prove all of it again. --since PACKAGE
leaves out the paths that the code of PACKAGE has as well, --only METHOD all
other methods, and --part K/N all but one part of the paths of each method. Together
the N parts have every path. Such a run never says "verified", whatever it finds. If nothing
is open in the rest, its status is "partial" and its exit code 4. build --only
leaves a package that nobody has verified.

Exit code 0 means verified, 3 means rejected and anything else is an error. The
engine has to be compiled before: python3 -B scripts/core_native.py, or without
the library: lake build Hence.Core.Certify Hence.Core.Spec.Import

`hence build` and `hence verify` are this program too. They
compile the engine themselves and print the report as text.
"""
import argparse
from collections import Counter
from contextlib import contextmanager
from dataclasses import dataclass, field
from hashlib import sha256
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import signal
import stat
import subprocess
import sys
from tempfile import TemporaryDirectory
import threading
import time
from types import SimpleNamespace

import core_native
import core_solvers
import core_unobserved
import core_stop

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend.core import upgrade
from backend.core.evm import keccak
LIBRARY = ROOT / ".lake/build/lib/lean"
ENGINE = "Hence.Core.Certify"
MODULES = ENGINE, "Hence.Core.Spec.Import"
FILES = ("source.hence", "creation.hex", "runtime.hex", "abi.json", "hints.json")
BEHIND = "implementation.hex"     # only in the package of a proxy: the code at the address that it names
LIBRARY_FILES = ("source.hence", "creation.hex", "runtime.hex", "hints.json")
BLOCK = 2**24
LONGEST = 2**64     # elements of a list in the storage, see Storage/Chain.lean. The bound for collisions grows with it
ENDLESS = 2**1024   # stands for a missing gas bound. Rounds are counted by words, so four loops inside of each other stay below it
sys.set_int_max_str_digits(0)    # a source can have a number with thousands of digits
# What `hence build --help` says instead of the text above.
ABOUT = """Compile a contract from its specification, and prove one theorem about the bytecode.

  hence explain SOURCE            the methods and what can make them revert
  hence build SOURCE PACKAGE      compile SOURCE, verify the result and store it
  hence verify SOURCE PACKAGE     verify the bytes in PACKAGE against SOURCE
  hence prove PROPERTIES          prove properties, also for a package

A package counts only for the source, the options and the packages of other contracts that you name.
Exit code 0 means verified, 3 means rejected and anything else is an error.
"""
# If several conditions are open, the first of these names the reason.
ORDER = ("condition", "gas", "layout", "callee", "unsupported", "example")


class Rejected(Exception):
    def __init__(self, reason, goal, method=None, **more):
        super().__init__(goal)
        self.reason, self.open = reason, [dict(method=method, goal=goal, **more)]
        self.short = False      # whether time or memory ended the run, so that more may be open


class Partial(Exception):
    """Nothing is open in what was checked, but not everything was. There is no theorem."""


@dataclass(frozen=True)
class Scope:
    """What a test wants to have checked. `since` is the runtime of another version, whose paths are left out, and `only` is
    a method, the only one that is not left out. A `part` (k, n) has the paths whose number ends with one of its digits."""
    since: bytes = b""
    only: str = ""
    part: tuple = ()

    def chosen(self):
        """One of these texts is in the name of each path that is checked, and `|` separates them. No text: all paths.

        A path is named `2.40 exchange(...), return at pc 7`. Only its number is a digit before a space, so every path is in
        one of the n parts. If a name had another such place, two parts would check the path, but never none."""
        k, n = self.part or (1, 1)
        return "|".join(f"{d} " for d in range(10) if d % n == k - 1) if self.part else f" {self.only}, " if self.only else ""

    def settings(self):
        """The options of Hence/Core/Exec/Verify.lean."""
        return ((f"set_option hence.core.since {quote(self.since.hex())}\n" if self.since else "")
                + (f"set_option hence.core.only {quote(self.chosen())}\n" if self.chosen() else ""))


def digest(data):
    return sha256(data).hexdigest()


# --- Lean -----------------------------------------------------------------

NEEDS = 800     # megabytes for the compiled engine with its tactics

# Lean must not outlive this program, also if a timeout kills it.
BOUND = ["setpriv", "--pdeathsig", "KILL"] if shutil.which("setpriv") else []


def environment(folders=()):
    """What Lean and the solver that it starts see. FOLDERS have compiled modules besides those of the engine."""
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_", "PYTHON"))}
    env["LEAN_PATH"] = os.pathsep.join(map(str, [LIBRARY, *folders]))
    env["HENCE_SOLVER_PYTHON"] = core_solvers.find()
    if "LEAN_NUM_THREADS" in os.environ:
        env["LEAN_NUM_THREADS"] = os.environ["LEAN_NUM_THREADS"]
    return env


def hindered(said):
    """Why Lake could not compile. It lists its modules last, after hundreds of lines, and a full disk is not always named."""
    lines = said.strip().splitlines()
    errors = [x for x in dict.fromkeys(lines) if re.search(r"^error:|denied|No space|read-only", x, re.I) and "build failed" not in x]
    try:
        free = shutil.disk_usage(ROOT).free // 2**20
    except OSError:
        free = None
    more = [f"There are {free} MB free on the disk with {ROOT}, and the engine needs {NEEDS} MB"] if free is not None and free < NEEDS // 4 else []
    closed = next((x for x in (ROOT, ROOT / ".lake", ROOT / ".lake/build") if x.exists() and not os.access(x, os.W_OK)), None)
    if closed:
        more.append(f"The folder {closed} cannot be written")
    return "".join(f"\n{x}" for x in [*(errors[:12] or lines[-12:]), *more, *([core_solvers.anew()] if core_solvers.anew() and not more else [])])


def built(program, *modules, make=False):
    """Stop unless the compiled engine belongs to its sources. An older one could still accept what the sources refuse.
    With `make` it is compiled now."""
    run = core_stop.output(["lake", "build", "--no-build", *modules], cwd=ROOT)
    if run.returncode == 3 and make:
        print(f"{program}: compiling the engine. This happens once and takes several minutes", file=sys.stderr, flush=True)
        run = core_stop.output(["lake", "build", *modules], cwd=ROOT)
        if run.returncode:
            raise SystemExit(f"{program}: the engine does not compile{hindered(run.stdout + run.stderr)}")
    if run.returncode:
        # 3 is the answer of Lake that something has to be compiled.
        why = "" if run.returncode == 3 else f"\n{(run.stderr or run.stdout).strip()[-1000:]}"
        raise SystemExit(f"{program}: compile the engine first: lake build {' '.join(modules)}{why}")


# The library with the compiled tactics. Without one Lean interprets them.
compiled = None
# Lean limits the search by the memory that it allocates, and interpreted tactics allocate up to 1.8 times as much as compiled
# ones. With the same limit verify would refuse what build has proved. In thousands of heartbeats for each path.
PATIENCE = 2_000_000
# After so many hard questions of one path the proof ends where another layout can still help. Each of them can take both solvers
# 20 seconds, which the budget of the path does not count. Whether there was an answer does not matter: that can depend on the
# machine, and the layout must not.
QUESTIONS = 96
# Up to so many fields in the code are taken out of it one at a time if a proof stays open.
FEW = 4


def tactics(wanted, program="core", make=False):
    """Choose how Lean runs the tactics: "compiled" if there is a library for this engine, or "interpreted".
    With `make` the library is made now."""
    global compiled
    compiled = core_native.current() if wanted == "compiled" else None
    if wanted == "compiled" and compiled is None and make and os.environ.get(core_native.SWITCH) != "interpreted":
        print(f"{program}: compiling the tactics, so that they run faster. This happens once", file=sys.stderr, flush=True)
        try:
            compiled, _ = core_native.build(min(8, os.cpu_count() or 1))
        except (OSError, RuntimeError) as exc:
            print(f"{program}: the tactics run interpreted, which takes longer: {exc}", file=sys.stderr, flush=True)
        return
    if wanted == "compiled" and compiled is None and os.environ.get(core_native.SWITCH) != "interpreted":
        print(f"{program}: the tactics run interpreted, which takes longer. For this build of the engine there is no library.\n"
              "Make it with python3 -B scripts/core_native.py", file=sys.stderr, flush=True)


jobs = None  # what --jobs says


def groups():
    """The folders of the groups of processes that this one belongs to, as in a container, from the inside out."""
    root = Path("/sys/fs/cgroup")
    group = root / re.search(r"^0::/(.*)$", Path("/proc/self/cgroup").read_text(), re.M)[1]
    return [x for x in (group, *group.parents) if root in (x, *x.parents)]


def processors():
    """How many processors this process may use. The machine can have more: a container or a run on a shared server has a part of them."""
    threads = os.environ.get("LEAN_NUM_THREADS", "")
    found = [int(threads)] if threads.isdecimal() and int(threads) else []
    found.append(len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else os.cpu_count() or 1)
    try:
        for folder in groups():
            if (folder / "cpu.max").exists() and (quota := (folder / "cpu.max").read_text().split())[0] != "max":
                found.append(max(1, int(quota[0]) // int(quota[1])))
    except (OSError, TypeError, ValueError):
        pass    # not Linux, or another kind of groups
    return min(found)


def at_once():
    """How many paths of a method are proved at the same time. Each of them keeps a thread of Lean and mostly a solver busy.
    The methods follow each other and end with their longest path, so more than 14 hardly help. Six are the least, also on a
    small machine, and there are more only with 12 GB of free memory: 14 paths of ThreePool took 8.4 GB."""
    if jobs:
        return jobs
    try:
        free = int(re.search(r"^MemAvailable: +(\d+) kB", Path("/proc/meminfo").read_text(), re.M)[1]) / 2**20
    except (OSError, TypeError):
        free = 0
    return min(14, max(6, processors() // 2)) if free >= 12 else 6


memory = None  # what --memory says, in gigabytes
deadline = None  # when each run of Lean has to end, as time.monotonic() counts, or None


def allowed(among=1):
    """How many megabytes Lean may use for a proof, or None for any number. At its own limit it says where it was and reports all that
    it has found. If the system ends it first, most of that is lost. The limit is what is free, or three quarters of the whole if that
    is more: what another program has now may be free soon. Both are the least of the machine and of each group of processes with a
    limit of its own that this one belongs to, as in a container. Swap does not count, a proof that needs it hardly ends.
    AMONG processes of Lean that run side by side share it, if --memory does not say what each one may use.
    Lean counts 1.7 GB of the engine that the system can take back, so what is free has this much to spare."""
    if memory:
        return round(memory * 1024)

    def read(file):
        return {k: int(n) for k, n in re.findall(r"^(\w+):? +(\d+)", file.read_text(), re.M)}
    found = []
    try:
        rows = read(Path("/proc/meminfo"))
        found.append((rows["MemAvailable"] // 1024, rows["MemTotal"] // 1024))
        for folder in groups():
            if (folder / "memory.max").exists() and (most := (folder / "memory.max").read_text().strip()) != "max":
                rows = read(folder / "memory.stat")
                used = int((folder / "memory.current").read_text()) - rows["active_file"] - rows["inactive_file"]
                found.append(((int(most) - used) // 2**20, int(most) // 2**20))
    except (OSError, KeyError, TypeError, ValueError):
        pass    # not Linux, or another kind of groups
    return max(min(free for free, _ in found), min(whole for _, whole in found) * 3 // 4) // among if found else None


def running():
    """The options with which Lean runs the tactics as chosen."""
    return [f"-Dweak.hence.core.jobs={at_once()}", *([f"--load-dynlib={compiled}"] if compiled else [f"-Dweak.hence.core.effort={PATIENCE}"])]


def lean(*args, folders=(), until=None):
    """Run Lean on the compiled engine. Returns its output and the exit code. After the time UNTIL it raises core_stop.Late."""
    run = core_stop.output([*BOUND, "lean", *running(), *map(str, args)], until=until or deadline, cwd=ROOT, env=environment(folders))
    return run.stdout, run.stderr, run.returncode


def bounded(*args, folders=(), among=1, until=None):
    """Lean with a limit of memory, which it shares with the others AMONG which it runs. Also returns what to say if that was not enough, or None."""
    most = allowed(among)
    out, err, code = lean(*(["-M", most] if most else []), *args, folders=folders, until=until)
    why = None
    if code == -signal.SIGKILL:
        why = "Lean was killed from outside, most likely because the memory ran out. What it had not finished is undecided"
    elif most and "excessive memory consumption" in out + err:   # in ERR if Lean could not even report it
        why = f"Lean reached its limit of {most / 1024:.1f} GB of memory, which --memory GB can change. What it had not finished is undecided"
    return out, err, code, why


def present(parser, *sources, packages=()):
    """A wrong path is a mistake in the command and says nothing about a contract."""
    for path in (*sources, *packages):
        shown = path if len(str(path)) < 300 else f"{str(path)[:300]}..."
        try:
            found, folder = True, stat.S_ISDIR(path.stat().st_mode)
        except (FileNotFoundError, NotADirectoryError):
            found = folder = False
        except OSError as exc:      # a closed folder, or a name that is too long
            parser.error(f"{shown}: {exc.strerror}")
        if path in packages and not folder:
            parser.error(f"{shown} is a file, and a package is a folder" if found else f"no such package: {shown}")
        if path not in packages and folder:
            parser.error(f"{shown} is a folder, and the source is one file")
        if not found:
            parser.error(f"no such file: {shown}")


def specification(path, *options):
    """What scripts/core_spec.lean prints about a source."""
    out, err, code = lean("--run", ROOT / "scripts/core_spec.lean", *options, path)
    if code == 0:
        return out
    message = err.strip().removeprefix(f"{path}: ")
    line = re.search(r"\bline (\d+): ", message)
    if not line:
        # Every refusal names a line. Anything else is a broken installation or a missing file.
        raise RuntimeError("\n".join([f"scripts/core_spec.lean failed: {message or out.strip() or f'exit code {code}'}", *filter(None, [core_solvers.anew()])]))
    raise Rejected("source", message, line=int(line[1]))


def joined(path):
    """The source together with everything it imports."""
    text = path.read_text()
    if re.search(r"^import\b", text, re.M):
        return specification(path.resolve(), "--source").removesuffix("\n")
    return text


def quote(text):
    """A Lean string literal."""
    def escape(c):
        return {'"': '\\"', "\\": "\\\\", "\n": "\\n", "\t": "\\t"}.get(c) or (
            c if 32 <= ord(c) != 127 else f"\\x{ord(c):02x}")
    return '"' + "".join(map(escape, text)) + '"'


def rows(items):
    return "[" + ", ".join(items) + "]"


def number(value):
    """A natural number from the hints, given as an integer or as text."""
    if isinstance(value, str) and re.fullmatch(r"0x[0-9a-fA-F]+|[0-9]+", value):
        value = int(value, 16 if value.startswith('0x') else 10)
    if type(value) is not int or value < 0:
        raise ValueError(f"{value!r} is not a natural number")
    return str(value)


def entry(e):
    if "scalar" in e:
        return f".scalar {rows(map(number, e['scalar']))}"
    if "direct" in e:
        return f".direct {rows(map(number, e['direct']))} {number(e['bits'])}"
    return f".hashed {number(e['hashed'])} {rows(map(number, e['widths']))} {number(e['fields'])}"


NAMINGS = {"keccak": ".text", "erc1967": ".erc1967", "erc7201": ".erc7201"}


def named(x, names):
    """A slot of the layout: a number, or the name that it is computed from. The checker computes it once more, for a package could
    also choose the known hash of an entry as the place of a number."""
    if not isinstance(x, dict):
        return int(number(x))
    kind = next(iter(set(x) & set(NAMINGS)), None)
    if kind is None or not isinstance(x[kind], str) or not set(x) <= {kind, "plus"}:
        raise ValueError(f"{x!r} is not a slot. Large slots need the text that they come from, under keccak, erc1967 or erc7201")
    name = f"{{text := {quote(x[kind])}, how := {NAMINGS[kind]}}}"
    if name not in names:
        slot = int.from_bytes(keccak(x[kind].encode()))
        if kind != "keccak":
            slot = (slot - 1) % 2**256
        if kind == "erc7201":
            slot = int.from_bytes(keccak(slot.to_bytes(32))) >> 8 << 8
        names[name] = slot
    return names[name] + int(number(x.get("plus", 0)))


def way(e, far, names):
    """The slot FAR words behind the end of a path, as Solidity and Vyper make it: from a literal slot through mappings, lists and
    arrays of a fixed size. What is added behind an index belongs to that index, everything else to the slot of its row."""
    path, keys = [[named(e["root"], names), []]], []

    def add(n):
        start, dims = path[-1]
        if dims:
            dims[-1][2] += n
        else:
            path[-1][0] = start + n
    for s in e["steps"]:
        if "map" in s:
            keys.append(f"some {number(s.get('key', 32))}")
            path.append([0, []])
        elif "list" in s:
            keys.append("none")
            path.append([0, [[int(number(s.get("size", LONGEST))), int(number(s["list"])), 0]]])
        elif "hash" in s:       # the slot alone is hashed, as Vyper up to 0.2.12 does it for a text and a struct
            keys.append("none")
            path.append([0, []])
        elif "row" in s:
            path[-1][1].append([int(number(s["size"])), int(number(s["row"])), 0])
        else:
            add(int(number(s["field"])))
    add(far)
    first, *rest = (f"{{start := {start}, dims := {rows(f'⟨{n}, {size}, {k}⟩' for n, size, k in dims)}}}" for start, dims in path)
    return f".chain {first} {rows(f'({k}, {r})' for k, r in zip(keys, rest))}"


def ways(layout, places):
    """The entries for Lean and the places in them. A path stands there once for each word behind it that a table uses."""
    out, at, moved, names = [], {}, {}, {}
    entries = layout["entries"]
    labels, orders = {}, {}
    # Validate original indices before expansion. An invalid source index
    # can be a valid index in the longer list of paths.
    for name, place in places.items():
        i = int(number(place["entry"]))
        if i >= len(entries):
            raise ValueError(f"{name} refers to missing layout entry {i}")
        labels.setdefault(i, name)
    for i, e in enumerate(entries):
        if not isinstance(e, dict) or len(e.keys() & {"scalar", "direct", "hashed", "steps"}) != 1:
            raise ValueError(f"expected one kind of layout entry at {i}")
        if "steps" not in e:
            at[i] = len(out)
            out.append(entry({"scalar": [named(s, names) for s in e["scalar"]]} if "scalar" in e else e))
            continue
        if not isinstance(e["steps"], (list, tuple)):
            raise ValueError(f"expected a list of steps in entry {i}")
        for step in e["steps"]:
            if not isinstance(step, dict) or len(step.keys() & {"map", "row", "field", "list", "hash"}) != 1:
                raise ValueError(f"expected one operation per step in entry {i}")
            if "map" in step:
                if not isinstance(step["map"], str):
                    raise ValueError(f"expected a mapping order in entry {i}")
                orders.setdefault(step["map"], labels.get(i, f"entry {i}"))
    for name, p in places.items():
        i, far = int(number(p["entry"])), int(number(p["field"]))
        if i in at:
            moved[name] = p | {"entry": at[i]}
            continue
        path = entries[i]
        if "fields" in path and far >= int(number(path["fields"])):
            raise ValueError(f"{name} refers to missing field {far} of layout entry {i}")
        if (i, far) not in at:
            at[i, far] = len(out)
            out.append(way(path, far, names))
        moved[name] = p | {"entry": at[i, far], "field": 0}
    for order, name in orders.items():
        if order not in ("key-slot", "slot-key"):
            raise ValueError(f"the mapping of {name} has the order {order!r}. There are key-slot, as in Solidity, and slot-key, as in Vyper")
    if len(orders) > 1:
        raise ValueError(f"{orders['key-slot']} hashes the key before its slot, as Solidity does, and {orders['slot-key']} the slot before its key, as "
                         "Vyper does. One contract can have only one of the two orders here. Correct `map` of the wrong one in the layout of hints.json")
    return out, moved, "slot-key" in orders, list(names)


def trailer(code):
    """The length of the CBOR data that solc and older Vyper put behind the code, with its two bytes of length; 0 if there is
    none. Nothing there runs, although a byte of its hash can look like a JUMPDEST."""
    n = int.from_bytes(code[-2:], "big") + 2
    return n if n < len(code) and code[-n] >> 4 == 0xA and re.search(rb"solc|bzzr|ipfs|vyper", code[-n:]) else 0


def opcodes(code):
    """What the code can run. Behind a jump or an end nothing runs before the next JUMPDEST, there compilers keep data,
    and nothing runs in the `trailer`."""
    pc, runs, end = 0, True, len(code) - trailer(code)
    while pc < end:
        op = code[pc]
        runs = runs or op == 0x5b
        if runs:
            yield op
        runs = runs and op not in (0x00, 0x56, 0xf3, 0xfd, 0xfe, 0xff)
        pc += op - 0x5e if 0x60 <= op <= 0x7f else 1


def annotations(hints):
    """The loops of the code, the values it names and its functions. The prover checks every word of them."""
    loops = hints.get("loops", [])
    heads = [c for c in hints.get("cuts", []) if c["kind"] == "loop" or c.get("law")]
    if not heads:
        return "", ""
    own = {c["method"] for c in heads}
    functions = [{k: f[k] for k in ("name", "entry", "stack", "granted") if f.get(k) not in (None, [])} for f in hints.get("functions", []) if f["name"] in own]
    return f"def hints : String := {quote(json.dumps(dict(cuts=heads, loops=loops, functions=functions)))}\n", " loops hints"


@dataclass
class Part:
    """One contract of a family. `children` are the names of the contracts that it creates, `peers`
    those of its certified callees."""
    name: str
    source: str
    creation: bytes
    runtime: bytes
    hints: dict
    children: list = field(default_factory=list)
    peers: list = field(default_factory=list)
    version: int = 0            # not zero if the code can be replaced, see backend/core/upgrade.py
    replaces: str = ""          # the name of the version before
    readings: list = field(default_factory=list)  # what is read with more parentheses than written
    files: list = field(default_factory=list)     # the imported files and the source, with their numbers of lines in `source`
    library: "Part" = None      # its shared mathematics in a contract of its own, see backend/core/placement.py
    spec: dict = None           # what core_spec.lean says about the source
    proxy: bytes = b""          # what the account itself has, if it is a proxy. `runtime` is then the code of another account

    def said(self):
        return self.source, self.creation.hex(), grown(self.runtime, self.hints).hex()

    def written(self):
        """The fields in the code, as the report names them."""
        return [{"contract": self.name, "field": name, "start": at, "length": n, **({"keys": keys} if keys else {})}
                for name, at, n, keys in engraved(self.hints, len(self.runtime))]


def possible(x):
    """The example X of a creation. Lean cuts off what does not fit, and then the report would name a creation that nobody can make."""
    if not all(int(number(n)) < limit for n, limit in (*((n, 2**256) for n in (*x["arguments"], x["value"], x["time"])), (x["sender"], 2**160))):
        raise ValueError("the example has a number that is too large for its place")
    return x


def trying(part):
    """The example of a creation that the package names. Lean runs it, and searches one of its own if it fails."""
    x = part.hints.get("example")
    if x is not None:
        possible(x)
    return "" if x is None else (f" trying {{args := {rows(map(number, x['arguments']))}, value := {number(x['value'])}, "
                                 f"time := {number(x['time'])}, sender := {number(x['sender'])}}}")


def showing(part, search):
    """The calls that the package shows, one for each method. Lean runs them and leaves out those that do not do what they
    say. Only with SEARCH it looks for calls itself, or if the package has none for a method without a gas bound: such a method
    needs one, and the package would be refused."""
    shown = part.hints.get("examples")
    needed = [m["signature"] for m in part.hints["methods"] if m["gas"]["max"] is None]
    if search or any(x not in (shown if isinstance(shown, dict) else {}) for x in needed):
        return ""
    return f" showing {quote(json.dumps(shown))}"


def approved(source):
    return f"def source : String := {quote(source)}\ncore_spec spec := source\n"


def engraved(hints, size):
    """The entries that the constructor writes into the code: the field, where its bytes begin, how many they are, and the keys. Hence
    and Solidity leave room for them in the code, `code`, and Vyper puts them behind it, `behind`. SIZE is the length of the code
    without them."""
    out = []
    for name, p in hints["places"].items():
        if "code" in p:
            rows = [[int(number(x)) for x in row] for row in p["code"]]
            if any(not 1 <= n <= 32 for _, n, *_ in rows):
                raise ValueError(f"{name} does not take 1 to 32 bytes of the code")
            out += [(name, at, n, keys) for at, n, *keys in rows]
        elif "behind" in p:
            out.append((name, size + int(number(p["behind"])), 32, []))
    return sorted(out, key=lambda x: x[1])


def grown(runtime, hints):
    """The code with zeros for the fields that stand behind it."""
    return runtime.ljust(max([0, *(at+n for _, at, n, _ in engraved(hints, len(runtime)))]), b"\0")




def preimage(x):
    """A named input: words of 32 bytes, a text in UTF-8, or bytes in hex. The code holds its keccak as a constant, and Lean
    computes that keccak itself."""
    if set(x) == {"words"}:
        words = [int(number(w)) for w in x["words"]]
        if any(w >= 2**256 for w in words):
            raise ValueError(f"a named input has a word of more than 32 bytes: {json.dumps(x)}")
        return b"".join(w.to_bytes(32, "big") for w in words)
    if set(x) == {"text"}:
        return x["text"].encode()
    if set(x) == {"bytes"} and re.fullmatch(r"0x(?:[0-9a-fA-F]{2})*", x["bytes"]):
        return bytes.fromhex(x["bytes"][2:])
    raise ValueError(f"a named input has words, a text or bytes: {json.dumps(x)}")
def storage(hints):
    """Where the tables of a specification stand."""
    layout = hints["layout"]
    stored = {name: p for name, p in hints["places"].items() if "code" not in p and "behind" not in p}
    entries, places, first, names = ways(layout, stored)
    named = [preimage(x) for x in layout.get("named", ())]
    named = f", named := [{', '.join('[' + ','.join(map(str, b)) + ']' for b in named)}]" if named else ""
    return {"layout": f"{{entries := {rows(entries)}, tagBytes := {number(layout['tagBytes'])}, "
                      f"fieldBits := {number(layout['fieldBits'])}{', slotFirst := true' if first else ''}{f', names := {rows(names)}' if names else ''}{named}}}",
            "places": rows(place(name, p, places) for name, p in places.items())}


def together(places):
    """The fields that share a slot, those of each slot from its lowest bit on. A field that stands in the code has no slot."""
    slots = {}
    for name, p in places.items():
        if "code" in p or "behind" in p:
            continue
        slots.setdefault((p["entry"], p["field"]), []).append((p.get("shift", 0), name))
    return [[name for _, name in sorted(fields)] for fields in slots.values() if len(fields) > 1]


def place(name, p, places):
    """A table, its word and the lowest bit of its value there. A string has one word for its length and further ones for its bytes, `T.length`, `T.0`, `T.1`,
    or with `"part": "head"` one slot in the form of Solidity, and with `"part": "long"` under the name `T.ANY` the words of a longer one behind the
    hash of that slot, one key more than the table. A scalar with a compact representation has two places marked
    "compact" and "spill", named T.low and T.spill. The latter holds all 256 bits on escape.
    Immutable scalars wider than a word use T.lo and T.hi marked "limbLow" and "limbHigh" respectively."""
    table, _, last = name.rpartition(".")
    part = ""
    if f"{table}.0" in places and (last == "length" or last.isdigit()):
        name, part = table, ", part := .length" if last == "length" else f", part := .word {number(int(last))}"
    if p.get("part") in ("compact", "spill", "limbLow", "limbHigh"):
        name, part = table, ", part := ." + p["part"]
    if p.get("part") == "lane":
        name, part = table, f", part := .lane {number(int(last.removeprefix('@')))} {number(p['width'])}"
    if p.get("part") == "head":
        part = ", part := .head"
    if p.get("part") == "long":
        name, part = table, ", part := .long"
    if p.get("shift"):
        part += f", shift := {number(p['shift'])}"
    return f"({quote(name)}, {{entry := {number(p['entry'])}, field := {number(p['field'])}{part}}})"


def code_place(name, p):
    """Relate a constructor patch to its logical field and digit."""
    part = p.get("part")
    if part in ("limbLow", "limbHigh"):
        return f"{quote(name.rpartition('.')[0])}, part := .{part}"
    return quote(name)


def record(fields):
    return "{\n  " + ",\n  ".join(f"{k} := {v}" for k, v in fields.items()) + "}"


def data(part, limit, clock, initcode, specs, other={}):
    """The definitions of one contract and the names of its loops. Everything specific to the package
    is data. `initcode` and `specs` say by name what the others of the family are. `other` replaces fields."""
    creation, hints = part.creation, part.hints
    runtime, holes = grown(part.runtime, hints), engraved(hints, len(part.runtime))
    loose = [m["signature"] for m in hints["methods"] if m["gas"]["max"] is None]
    fields = {
        "spec": "spec", "runtime": "runtime", **storage(hints),
        "gas": rows(f"({quote(name)}, {number(ENDLESS if m['gas']['max'] is None and name in loose else m['gas']['max'])})" for name, m in
                    [*((m["signature"], m) for m in hints["methods"]), *([("receive()", hints["receive"])] if "receive" in hints else [])]),
        "idle": "idle", "block": str(limit), "clock": f"some {clock}" if clock else "none",
              "laws": "core_laws spec", "limits": "limits", **({"unbounded": rows(map(quote, loose))} if loose else {})} | (
              {"holes": rows(f"{{start := {at}, field := {code_place(name, hints['places'][name])}" + (f", keys := {keys}" if keys else "") + (f", bytes := {n}" if n != 32 else "") + "}"
                             for name, at, n, keys in holes)} if holes else {}) | other
    limits = "core_limits limits for spec\n"
    if part.version or part.replaces or part.proxy:
        # Only the certificates of other contracts speak about whole histories inside of a call.
        fields["limits"], limits = "[]", ""
    # A wrong slot only makes the proof fail.
    lock = hints.get("lock", {"slot": 0, "windows": []} if {0x5c, 0x5d} & set(opcodes(runtime)) and not (part.version or part.replaces or part.proxy) else None)
    if lock is not None:
        fields["guard"] = f"some {number(lock['slot'])}"
        if lock["windows"]:
            fields["windows"] = rows(f"({number(v)}, {rows(map(quote, names))})" for v, names in lock["windows"])
    if part.children:
        fields["children"] = rows(f"({quote(name)}, hex \"{initcode[name].hex()}\")" for name in part.children)
    if part.library:
        calls = [number(c["pc"]) for c in hints["calls"] if c.get("library")]
        fields["libraries"] = rows([f"{{address := {number(hints['placement']['address'])}, runtime := Shared.runtime, calls := {rows(calls)}}}"])
    if part.peers:
        fields["peers"] = rows(f"({quote(name)}, {specs[name]})" for name in part.peers)
    text, loops = annotations(hints)
    real = ""
    if part.version:
        # The checker follows the code with both hand-overs masked. A theorem speaks about the real bytes.
        real, runtime = f'def code : EVM.Bytes := hex "{runtime.hex()}"\n', upgrade.mask(runtime)
    return f"""def creation : EVM.Bytes := hex "{creation.hex()}"
def runtime : EVM.Bytes := hex "{runtime.hex()}"
{real}{limits}{text}core_idle idle for spec runtime{loops}

def package : Package := {record(fields)}
""", loops


def succession(main, old, limit, first, clock, search=True):
    """The Lean file for a version with `upgrade from` and the version that it replaces."""
    move = main.hints["move"]
    price = next(m["gas"]["max"] for m in main.hints["methods"] if m["signature"] == move["method"])
    mover = {"spec": "move", "runtime": "runtime", **storage(move), "gas": rows([f"({quote(move['method'])}, {number(price)})"]),
             "idle": "0", "block": str(limit)}  # an upgrade cannot depend on the time
    # The new tables with keys have places from the start. The proof shows that they are empty.
    layout, places = old.hints["layout"], dict(old.hints["places"])
    entries = list(layout["entries"])
    for name in move["blank"]:
        places[name] = move["places"][name] | {"entry": len(entries)}
        entries.append(move["layout"]["entries"][move["places"][name]["entry"]])
    wide = {"spec": "_root_.Certificate.move.old", **storage({"layout": layout | {"entries": entries}, "places": places})}
    texts = [f"{approved(part.source)}core_version version := source\n" for part in (old, main)]
    return f"""import {ENGINE}
set_option hence.core.first {str(first).lower()}
namespace Certificate
open Hence Hence.Core

namespace Before
{texts[0]}end Before

{texts[1]}{data(main, limit, clock, {}, {})[0]}core_move move := version

def mover : Package := {record(mover)}

namespace Before
{data(old, limit, clock, {}, {}, wide)[0]}end Before

core_succession verified : source version package creation move mover from
  Before.source Before.version Before.package Before.code Before.creation{trying(main)}{trying(old) if 'example' in main.hints else ''}
core_report verified{showing(main, search)}
end Certificate
"""


def shared(part, limit):
    """The library of a contract in a namespace of its own, before the package that names it."""
    return f"namespace Shared\n{library(part.library, limit)}end Shared\n\n" if part.library else ""


def helped(part):
    """What the contract learns from the bytes of its library, and how its certificate refers to it."""
    if not part.library:
        return "", ""
    asks = dict(asks=[dict(pc=c["pc"], signature=c["signature"]) for c in part.hints["calls"] if c.get("library")],
                requires=part.library.hints["requires"])
    return (f"def asks : String := {quote(json.dumps(asks))}\ncore_helps helps for package from Shared.verified at asks\n", " using helps")


def library(part, limit):
    """What the bytes of a library prove, as part of a Lean file. The library tests no bounds of its arguments. It is
    right for those that its hints name, and every contract that asks it has to show them."""
    text, loops = data(part, limit, None, {}, {})
    return f"""{approved(part.source)}
{text}
def bounds : String := {quote(json.dumps(dict(requires=part.hints["requires"])))}
core_library proof for package from creation requires bounds{loops}
theorem verified : Library source package proof.needs := .of spec.parsed proof proof.computes
theorem created : package.Built creation proof.need := proof.built
"""


def certificate(main, others, limit, first, clock=None, alone=False, scope=None, search=True):
    """The Lean file. The theorem is about the contract `main` and all `others` of its family. The
    specifications come first, since any contract may rely on any other. With `alone` the file has no
    theorem about the family and only proves what `main` contributes to it. With `search` the report looks
    for a call of each method, and otherwise it takes them from the hints."""
    settings = scope.settings() if scope else ""
    if main.replaces:
        return succession(main, others[0], limit, first, clock, search)
    spaces = {part.name: f"Other{i}" for i, part in enumerate(others, 1)}
    specs = {name: f"_root_.Certificate.{space}.spec" for name, space in spaces.items()} | {main.name: "_root_.Certificate.spec"}
    initcode = {part.name: part.creation for part in (main, *others)}
    texts = [f"namespace {spaces[part.name]}\n{approved(part.source)}end {spaces[part.name]}\n\n" for part in others]
    texts.append(approved(main.source) + "\n")
    for part in () if alone else others:
        text, loops = data(part, limit, clock, initcode, specs)
        help_, using = helped(part)
        texts.append(f"namespace {spaces[part.name]}\n{shared(part, limit)}{text}{help_}\n"
                     f"core_member member : source spec package creation{loops}{using}{trying(part)}\n"
                     f"end {spaces[part.name]}\n\n")
    if main.proxy:
        # The theorem has no invariants about whole histories yet, only the specification itself.
        return f"""import {ENGINE}
set_option hence.core.first {str(first).lower()}
namespace Certificate
open Hence Hence.Core

{"".join(texts)}{data(main, limit, clock, initcode, specs)[0]}def proxy : EVM.Bytes := hex "{main.proxy.hex()}"

core_proxied verified : source spec package proxy creation{trying(main)}
core_report verified{showing(main, search)}
end Certificate
"""
    text, loops = data(main, limit, clock, initcode, specs)
    if main.version:
        return f"""import {ENGINE}
set_option hence.core.first {str(first).lower()}
namespace Certificate
open Hence Hence.Core

{"".join(texts)}core_version version := source
{text}
core_replaceable verified : source version package code creation{trying(main)}
core_report verified{showing(main, search)}
end Certificate
"""
    help_, using = helped(main)
    texts.append(shared(main, limit))
    names = " with " + " ".join(f"{spaces[part.name]}.member" for part in others) if others else ""
    libraries = [f"{space}Shared.verified" for space, part in
                 [("", main), *((spaces[part.name]+".", part) for part in others)] if part.library]
    goal = (f"core_member member : source spec package creation{loops}{using}{trying(main)}" if alone else
            f"core_verified verified : source spec package creation{loops}{using}{names}{trying(main)}\ncore_report verified"
            + (" using " + " ".join(libraries) if libraries else "") + showing(main, search))
    return f"""import {ENGINE}
{settings}set_option hence.core.first {str(first).lower()}
namespace Certificate
open Hence Hence.Core

{"".join(texts)}{text}{help_}
{goal}
end Certificate
"""


def expensive(main, limit):
    """What cannot fit into a transaction. The engine finds this too, but it proves the callees first,
    and a limit that is too low for a callee as well would only be reported for the callee."""
    hints = main.hints
    rows = [("constructor", 53_000, 200 * len(main.runtime)), *((m["signature"], 21_000, m["gas"]["max"]) for m in hints["methods"])]
    if "receive" in hints:
        rows.append(("receive()", 21_000, hints["receive"]["gas"]["max"]))
    return [dict(method=name, line=None, pc=0, path="transaction", reason="gas", goal=f"{fee} + {gas} ≤ {limit}", assumptions=[])
            for name, fee, gas in rows if gas is not None and fee + gas > limit]


def endless(part):
    """A place in a loop that has no annotated head, or None. It looks at jumps to fixed targets only. The hints name the loops
    that constants end under `counted`: the engine follows these round by round.
    The engine would follow such a loop round by round and give no answer. The creation code of a child
    is data here, whatever its bytes look like: a number that is a place in it is no return address."""
    code = part.runtime
    known = [l["cut"] for l in loops] if isinstance(loops := part.hints.get("loops", []), list) else []
    heads = {c["pc"] for c in part.hints.get("cuts", []) if c.get("law") or c.get("id") in known}
    heads |= set(part.hints.get("counted", []))
    children = [range(c["offset"], c["offset"] + c["size"]) for c in part.hints.get("library", {}).values()]
    after, todo = {}, [(0, None)]
    while todo:
        pc, target = todo.pop()
        if pc in after or pc >= len(code):
            continue
        op, size = code[pc], max(0, code[pc] - 0x5f) if code[pc] <= 0x7f else 0
        there = [] if op in (0x00, 0x56, 0xf3, 0xfd, 0xfe, 0xff) else [pc + 1 + size]
        if op in (0x56, 0x57) and target is not None:
            there.append(target)
        after[pc] = [x for x in there if x not in heads]
        pushed = int.from_bytes(code[pc + 1:pc + 1 + size], "big") if 0x5f <= op <= 0x7f else None
        todo += [(x, pushed) for x in there]
        # It can also be the place where a shared function returns to.
        if pushed is not None and code[pushed:pushed + 1] == b"\x5b" and not any(pushed in c for c in children):
            todo.append((pushed, None))
    done, open_ = set(), set()
    for start in sorted(after):
        path = [(start, iter(after[start]))] if start not in done else []
        open_.update(pc for pc, _ in path)
        while path:
            pc, rest = path[-1]
            for x in rest:
                if x in open_:
                    return x
                if x in after and x not in done:
                    open_.add(x)
                    path.append((x, iter(after[x])))
                    break
            else:
                path.pop()
                open_.discard(pc)
                done.add(pc)
    return None


def check(main, others, limit, first, clock=None, alone=False, scope=None, search=False, questions=0):
    """Run the certificate. Returns what its theorem says or raises Rejected. With `alone` it only looks
    for a fault of `main` and returns nothing. With a `scope` it does this too, but only there, and never returns. A path of `main`
    ends the run after so many hard QUESTIONS, or never with 0."""
    alone = alone or scope is not None
    own = len(main.runtime) - sum(len(p.creation) for p in others if p.name in main.children)
    if (first and others and not main.replaces and not alone and own < sum(len(p.runtime) for p in others)
            and all(p.creation in main.runtime for p in others if p.name in main.children)):
        # The family is proved together, the others first, and that can take much longer than `main`. If `main` is the longest,
        # a fault of another one shows sooner without this.
        # If the packages do not fit together, `main` alone cannot tell which of them is wrong.
        check(main, others, limit, first, clock, alone=True)
    try:
        text = certificate(main, others, limit, first, clock, alone, scope, search)
        high = expensive(main, limit) if others else []
        # A look at one method does not go through the loops of the others.
        loops = [(part.name, pc) for part in (main, *others) if not scope and (pc := endless(part)) is not None]
    except (KeyError, TypeError, ValueError, AttributeError) as exc:
        raise Rejected("hints", f"hints.json does not describe a package: {type(exc).__name__}: {exc}") from exc
    if loops:
        raise Rejected("hints", f"the loop at pc {loops[0][1]} of {loops[0][0]} has no annotation")
    if high:
        rejected = Rejected("gas", "")
        rejected.open = high
        raise rejected
    with TemporaryDirectory(prefix="hence-core-") as tmp:
        path = Path(tmp) / "Certificate.lean"
        path.write_text(text)
        progress = Path(tmp) / "progress"
        try:
            with alive(main.name, progress):
                # Lean names a file after its path below the root, and names in the report begin with that.
                out, err, code, short = bounded("--json", f"--root={tmp}", f"-Dweak.hence.core.progress={progress}",
                                                f"-Dweak.hence.core.questions={questions}", path)
        except KeyboardInterrupt:
            raise KeyboardInterrupt(unfinished(progress.read_text() if progress.exists() else "")) from None
        done = progress.read_text(errors="replace") if progress.exists() else ""
    found, report, failures = [], None, []
    for line in out.splitlines():
        try:
            message = json.loads(line)
        except ValueError:
            if code >= 0:
                raise
            continue    # a killed Lean stops in the middle of a line
        data = message["data"]
        if data.startswith("hence-open "):
            found.append(json.loads(data.removeprefix("hence-open ")))
        elif data.startswith("hence-report ") and message["severity"] == "information":
            report = json.loads(data.removeprefix("hence-report "))
        elif message["severity"] == "error":
            failures.append(plain(data))
    if short:
        # Lean writes each row to the progress as well. It says them itself only at the end.
        found = found or [json.loads(x.removeprefix("hence-open ")) for x in done.splitlines() if x.startswith("hence-open ") and x.endswith("}")]
        if not found:   # the other messages are only about what is missing now
            raise RuntimeError(f"{short}\n{unfinished(done)}")
        print(f"{main.name}: {short}, so more than this may be open", file=sys.stderr, flush=True)
        for row in found:
            if row["goal"] == "the normal form of the specification":
                row["goal"] = f"{CASES[2:]}: undecided, because checking them takes more memory than Lean may use here"
    if found:
        rejected = opened([r | {"contract": None} for r in found] if alone else found, main.hints, main.source)
        rejected.short = bool(short)
        raise rejected
    for start, reason in (("the specification does not parse: ", "source"), ("the loop annotations cannot be read: ", "hints")):
        refusal = next((x for x in failures if x.startswith(start)), None)
        if refusal:
            raise Rejected(reason, refusal)
    # The paths that were left out count as open, but have no report of their own.
    if scope and failures and all(re.fullmatch(r"[1-9]\d* open conditions", x) for x in failures):
        raise Partial
    if scope and not code and not failures:
        raise RuntimeError("the options left nothing out, although such a run may not end with a theorem")
    if code or failures or report is None and not alone:
        said = [x for x in failures or [out.strip(), err.strip()] if x] or [f"Lean ended with exit code {code} and said nothing"]
        raise RuntimeError("\n".join(["the certificate failed for no stated reason", *said, *([core_solvers.anew()] if core_solvers.anew() else [])]))
    return report


# What the lines of the progress are about: a path of a method, a part that several paths share, and a reason to revert.
# Before the paths of a method Lean writes out its cases, which is no part of its own.
CASES = ", the cases of the specification"
TASK = re.compile(rf"(?:\d+\.\d+/\d+ )?(\S.*? at pc \d+(?:, for \d+ paths?)?|\S.*?, whether the .+ can fail|\S.*?{CASES})$")


def progress_counts(progress):
    """A task repeats its label immediately before its result. An unsuccessful
    shared proof falls back to checking the individual callers in Session.paths."""
    lines, running = progress.splitlines(), Counter()
    ended = unresolved = deferred = 0
    for line, after in zip(lines, [*lines[1:], ""]):
        if not TASK.match(line):
            continue
        done = after == "  open like another path of the same function" or re.match(r"  [a-z][a-z ]*,? after \d+ ms", after) is not None
        running[line] += -1 if done else 1
        if done and not line.endswith(CASES):
            ended += 1
            if after.startswith("  open "):
                if re.search(r", for \d+ paths?$", line):
                    deferred += 1
                else:
                    unresolved += 1
    return +running, ended, unresolved, deferred


def pending(progress):
    """Unfinished tasks with multiplicity, and the number of completed parts."""
    return progress_counts(progress)[:2]


@contextmanager
def alive(name, progress, every=60, look=5):
    """Says once in EVERY seconds what the run for the contract NAME is doing, since one path can take many minutes. PROGRESS
    does not say when a task has begun, so its age counts from the first look that found it. All of it goes to stderr."""
    stop, start = threading.Event(), time.monotonic()

    def watch():
        told, since = start, {}
        while not stop.wait(look):
            now = time.monotonic()
            written = progress.read_text(errors="replace") if progress.exists() else ""
            tasks, ended, open_, deferred = progress_counts(written)
            since = {x: since.get(x, now) for x in tasks}
            if now - told < every:
                continue
            told, said = now, f"{name}: {int(now - start) // 60} min: {ended} parts ended, " + (f"{open_} open, " if open_ else "")
            if deferred:
                said += f"{deferred} shared {'proof' if deferred == 1 else 'proofs'} deferred to callers, "
            if since:
                oldest = min(since, key=since.get)
                more = sum(tasks.values()) - 1
                said += f"busy for {int(now - since[oldest])} s with {TASK.match(oldest)[1]}" + (f", and with {more} more" if more else "")
            else:
                said += "Lean reads the certificate" if not ended else "Lean puts the proofs together"
            print(said, file=sys.stderr, flush=True)
    thread = threading.Thread(target=watch, daemon=True)
    thread.start()
    try:
        yield
    finally:
        stop.set()
        thread.join()


def unfinished(progress):
    """What a run was working on when it was stopped, from the lines that Hence/Core/Tactic/Report.lean writes. A path has one
    line at its start and the same line with the result at its end."""
    begun, ended = {}, {}
    lines = progress.splitlines()
    for line, after in zip(lines, [*lines[1:], ""]):
        if m := re.match(r"\d+\.\d+/\d+ (.+?), \w+ at pc \d+$", line):
            begun[line] = m[1]
            if m := re.match(r"  (proved|open)\b", after):
                ended[line] = m[1]
    count = Counter(method for line, method in begun.items() if line not in ended)
    failed = dict.fromkeys(begun[line] for line, how in ended.items() if how == "open")
    said = [f"no proof was found for {', '.join(failed)}"] if failed else []
    if count:
        said.append("the search was still busy with " + ", ".join(f"{x} ({n} path{'s' * (n > 1)})" for x, n in count.most_common()))
    said += [f"Lean was busy with {x}" for x in pending(progress)[0] if x.endswith(CASES)]
    return "stopped without an answer" + "".join(f"\n  {x}" for x in said)


def meant(row):
    """What a row of Lean says about the state after the call in the words of the source, see Hence/Core/Exec/Blame.lean.
    `questions` is there if the path ended at the limit of hard questions."""
    return {k: row[k] for k in ("invariants", "unknown", "owes", "example", "questions") if row.get(k) is not None}


DECLARED = r"\b(invariant|state|entity|external|transition|constructor|event|error|const|abi)\b"


def quoted(source, line):
    """The invariant in this line as the author wrote it, or None if it cannot be told apart from what else stands there."""
    text = ""
    for x in source.splitlines()[line-1:line+9]:
        text = f"{text} {x.partition('//')[0].strip()}".strip()
        if sum(map(text.count, "({[")) <= sum(map(text.count, ")}]")) and not re.search(r"[-+*/<>=&|,]$", text):
            break
    found = re.fullmatch(r"invariant (.*)", text)
    return found[1] if found and not re.search(DECLARED, found[1]) else None


def opened(found, hints, source=""):
    """The rejection for the rows of Lean. SOURCE is the text of the contract, for the invariants in its own words."""
    foreign = [r for r in found if r.get("contract")]
    if foreign:
        rejected = Rejected("callee", "")
        rejected.open = [dict(method=r["method"], pc=r["pc"], path=r["path"], reason=r["reason"], contract=r["contract"],
                              **meant(r), **split(r["goal"])) for r in foreign]
        for r in rejected.open:     # a line would seem to belong to the source at hand
            r.update({k: [{"condition": i["condition"]} for i in r[k]] for k in ("invariants",) if k in r})
            r.get("owes", {}).pop("line", None)
        return rejected
    lines = sorted((pc, line) for pc, line in hints.get("lines", []))
    fail = hints.get("fail")

    def line(row):
        if row.get("line"):
            return row["line"]
        if row["method"] == "constructor" or row["pc"] in (0, fail):
            return None
        return next((n for pc, n in reversed(lines) if pc <= row["pc"]), None)

    for i in (i for r in found for i in [*r.get("invariants", ()), *filter(None, [r.get("owes")])]):
        if text := quoted(source, i["line"]):
            i["text"] = text
    rejected = Rejected(min((r["reason"] for r in found), key=ORDER.index), "")
    rejected.open = [dict(method=r["method"], line=line(r), pc=r["pc"], path=r["path"], reason=r["reason"],
                          **meant(r), **split(r["goal"])) for r in found]
    return rejected


def home(files, line):
    """The imported file, or None for the source itself, and the line in it for a line of the joined text."""
    for name, count in files[:-1]:
        if line <= count:
            return os.path.relpath(name), line
        line -= count
    return None, line


def placed(rows, files, *keys):
    """Names lines as they stand in the files of a source, and not in the joined text: the fields `line`, with the imported
    file as `file`, and each "line 7: " at the start of a line of the goal. With `keys` only at such starts in these fields."""
    def named(m):
        file, line = home(files, int(m[1]))
        return f"{file}, line {line}: " if file else f"line {line}: "

    for row in rows:
        if row.get("line") and not keys:
            file, row["line"] = home(files, row["line"])
            if file:
                row["file"] = file
        if not keys:
            placed([*row.get("invariants", ()), *filter(None, [row.get("owes")])], files)
        for key in keys or ("goal",):
            if key in row:
                row[key] = re.sub(r"^line (\d+): ", named, row[key], flags=re.M)


def settled(found, main, others):
    """The rows of a proof with the lines of the files. The source of another contract is named like an imported file."""
    def named(m):
        file, line = home(main.files, int(m[1]))
        return f"{os.path.basename(file)}, line {line}" if file else f"line {line}"

    for m in (found["constructor"], *found["methods"]):
        placed(m["reverts"], main.files)
        for row in m["reverts"]:
            # It names the calls that leave the method open, see Revert.condition in Hence/Core/Spec/Reverts.lean.
            if row["kind"] == "reentry":
                row["condition"] = re.sub(r"\bline (\d+)", named, row["condition"])
    for part in (main, *others):
        files = main.files if part is main else [*part.files, None]
        placed([row for key in ("premises", "computed", "ether") for row in found[key] if row["contract"] == part.name], files)


def needed(part, what, name, given=(), option="--callee SOURCE PACKAGE with the source and the package"):
    """The refusal if nobody has given the package of another contract."""
    return Rejected("callee", f"{part} {what} {name}, so its package is needed. Add {option} of {name}"
                    + (f". The packages given are for {', '.join(given)}" if given else ""))


def unlimited(rows, notes, clock, names={}):
    """Adds a hint to each open condition about 2^256 in a method that lets a field without a limit grow. NAMES has the name
    in the source for each signature."""
    for row in rows:
        method = names.get(row["method"], (row["method"] or "").partition("(")[0])
        found = [n.partition(", ")[2] for n in notes if n.startswith(f"{method}, ")
                 and "proved unique" not in n]      # the row says itself what is not unique
        if found and row.get("reason") == "condition" and not row.get("owes") and str(2**256) in row.get("goal", "") and not row.get("contract"):
            row["hint"] = "\n".join([*found, "If nothing limits such a field yet, declare it as uint256, or state an invariant and require it where the field grows",
                                     *["With --clock 64 the certificate assumes block times below 2^64 seconds, which limits them"] * ("timestamp" in row["goal"] and not clock)])


def timed(spec):
    """The methods that compute with the time of the block."""
    return {name for name, m in [("constructor", spec["constructor"]), *((m["signature"], m) for m in spec["methods"])]
            if '["ctx", "time"]' in json.dumps(m["body"])}


def undated(rows, spec, clock):
    """Adds a hint to a package that is refused in such a method. Nothing in the certificate remembers the --clock of its build."""
    for row in rows:
        if not clock and row.get("reason") == "condition" and row.get("method") in timed(spec) and not row.get("contract"):
            row["hint"] = "\n".join([*filter(None, [row.get("hint")]), "This method computes with the time of the block. If the package was built with --clock N, "
                                     "this command needs the same option"])


def timeless(rows, spec, clock):
    """Adds a hint to a search that ran out of its budget in a method that computes with the block time. Nothing limits a time, so
    products with it may need more than one word, and then the search has far more to do."""
    for row in rows:
        if row["method"] in timed(spec) and "ran out of its budget" in row["goal"] and not clock and not row.get("contract"):
            row["hint"] = "\n".join([*filter(None, [row.get("hint")]), "This method computes with the time of the block, which nothing limits here",
                                     "With --clock 64 the certificate assumes block times below 2^64 seconds. The proof is often much shorter then"])


def wordy(rows, spec):
    """Adds a hint to an open condition of a method with a long text among its arguments or results. Each 32 bytes are one more
    unknown for the proof."""
    most = {m["signature"]: max([s["type"][1] for s in [*m["inputs"], *m["outputs"]] if isinstance(s["type"], list) and s["type"][0] == "text"], default=0)
            for m in spec["methods"]}
    for row in rows:
        if row.get("reason") == "condition" and (n := most.get(row["method"], 0)) > 128 and not row.get("contract"):
            likely = "is likely" if "ran out of its budget" in row.get("goal", "") else "can be"
            row["hint"] = "\n".join([*filter(None, [row.get("hint")]), f"The longest text of this method has {n} bytes, and that {likely} the reason: every 32 bytes make the proof longer",
                                     "A lower limit in its type helps, for example String[128]"])


def unproved(rows):
    """Adds a hint where only the proof can be at fault and not the code: a path that ends in another way than the specification, a searched
    number for which it is missing, and a proof that the kernel does not check."""
    for row in rows:
        if "(kernel) " in row["goal"]:
            said = ["The search found a proof, but Lean's kernel could not check it. This is a fault of Hence, and the source and the code can be right. Please report it"]
        elif row["goal"] == IMPOSSIBLE and not row.get("example"):
            said = ["On this path the code and the specification end in different ways.",
                    "Either a call can take it, or it cannot happen and only the proof of that is missing. No example of such a call was found"]
        elif row["goal"].startswith("it is not proved that the code finds the number"):
            said = ["The source and the code can be right. The proof is often found if the condition of `max ?` or `min ?` is shorter",
                    "Compute with `let` above it what does not depend on the number, such as the product of the entries of a table that stay the same"]
        else:
            continue
        row["hint"] = "\n".join([*filter(None, [row.get("hint")]), *said])


def later(rows):
    """Adds a hint to an example that starts with a stored time after the block, in a field that the call sets to `now`."""
    for row in rows:
        if (x := row.get("example")) and "timestamp" in row["goal"]:
            now = int(dict(x["call"]).get("now", 0))
            fields = [f for f, old, new in x["state"] if None not in (old, new) and int(old) > now == int(new)]
            if fields:
                test = " && ".join(f"{f} <= now" for f in fields if "[" not in f) or "me.start <= now"
                row["hint"] = (f"Before this call {' and '.join(fields)} is later than the block, whose time is {now}. The proof of an invariant does not use\n"
                               f"that block times never decrease. If the field cannot be later, say so in the method, as in `require {test}`")


# What is open if the facts of a path have to contradict each other. Lean calls this goal `False`.
IMPOSSIBLE = "it is not proved that this path is impossible"


def plain(text):
    """A message of Lean without its advice for authors of Lean files. The options that it names do not exist in Hence."""
    text = re.sub(r"\(deterministic\) timeout(?: at `[^`]*`)?, maximum number of heartbeats \(\d+\) has been reached", "too many steps", text)
    text = re.sub(r"maximum recursion depth has been reached", "too deep terms", text)
    text = re.sub(r"\s*(?:Note: Use `set_option \S+ <num>` to set the limit\."
                  r"|Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command\."
                  r"|use `set_option maxRecDepth <num>` to increase limit|use `set_option diagnostics true` to get diagnostic information)", "", text)
    return text.replace("the search ran out of its budget: too many steps", "the search ran out of its budget")


def split(text):
    """Separates the open goal from the facts in front of it."""
    text = plain(text)
    head, mark, goal = text.partition("\n⊢ ")
    if not mark:
        return dict(goal=text.strip(), assumptions=[])
    return dict(goal=IMPOSSIBLE if goal.strip() == "False" else goal.strip(), assumptions=[x.strip() for x in head.strip().splitlines()])


# --- Packages -------------------------------------------------------------

def abi(spec):
    """The interface in the usual JSON form, for wallets and libraries."""
    def slot(s, i, **more):
        if s["abi"].startswith("("):
            parts = [dict(name=n, type=t) for n, t in zip(("high", "low"), s["abi"][1:].split(")")[0].split(","))]
            kind = "tuple" + s["abi"].split(")")[1]
            return dict(name=s.get("name", ""), type=kind, components=parts, **more)
        return dict(name=s.get("name", ""), type=s["abi"], **more)

    def slots(xs):
        return [slot(s, i) for i, s in enumerate(xs)]

    def state(m):
        return "payable" if m["payable"] else "view" if m["view"] else "nonpayable"

    first = spec["constructor"]
    out = [dict(type="constructor", inputs=slots(first["inputs"]), stateMutability=state(first))]
    out += [dict(type="function", name=m["signature"].partition("(")[0], inputs=slots(m["inputs"]), outputs=slots(m["outputs"]),
                 stateMutability=state(m)) for m in spec["methods"]]
    out += [dict(type="event", name=e["name"], anonymous=False,
                 inputs=[slot(s, i, indexed=s["indexed"]) for i, s in enumerate(e["inputs"])]) for e in spec["events"]]
    out += [dict(type="error", name=e["name"], inputs=slots(e["inputs"])) for e in spec["errors"]]
    if spec["receive"]:
        out.append(dict(type="receive", stateMutability="payable"))
    if spec.get("any"):
        out.append(dict(type="fallback", stateMutability="payable"))
    return out


def interface(source):
    """The text of abi.json for a source."""
    return json.dumps(abi(json.loads(specification(source.resolve()))), indent=1) + "\n"


def read_image(path):
    text = path.read_text(errors="replace")
    if not re.fullmatch(r"0x(?:[0-9a-f]{2})+\n?", text):
        raise Rejected("bytes", f"{path.name} is not a hexadecimal image")
    return bytes.fromhex(text.strip()[2:])


def read(package, files=FILES):
    missing = [f for f in files if not (package / f).is_file()]
    if missing and (package / "manifest.json").is_file() and (package / "plan.json").is_file():
        raise Rejected("bytes", "this package was made by Hence 0.1.0-alpha.3 or an older version. Build it again from its source")
    if missing:
        raise Rejected("hints" if missing == ["hints.json"] else "bytes", f"the package lacks {', '.join(missing)}")
    creation, runtime = read_image(package / "creation.hex"), read_image(package / "runtime.hex")
    try:
        hints = json.loads((package / "hints.json").read_text())
        for name, image in ("creation", creation), ("runtime", runtime):
            if hints[name]["size"] != len(image) or hints[name]["sha256"] != digest(image):
                raise Rejected("hints", f"the hints belong to a different {name}")
        offset = int(number(hints["creation"]["runtimeOffset"]))
        for pc, line in hints.get("lines", []):     # a report reads them after the proof
            number(pc), number(line)
    except (ValueError, KeyError, TypeError, RecursionError) as exc:
        raise Rejected("hints", f"hints.json does not describe a package: {type(exc).__name__}: {exc}") from exc
    if creation[offset:offset + len(runtime)] != runtime or creation.count(runtime) != 1:
        raise Rejected("bytes", "the creation code does not install runtime.hex")
    return creation, runtime, hints


def behind(package, hints):
    """The code behind a proxy, or nothing if the package is about no proxy. The hints and the files have to agree."""
    if (package / BEHIND).is_file() != ("implementation" in hints):
        raise Rejected("bytes", f"a package of a proxy has {BEHIND}, and its hints describe this code")
    if "implementation" not in hints:
        return b""
    code, known = read_image(package / BEHIND), hints["implementation"]
    if not isinstance(known, dict) or known.get("size") != len(code) or known.get("sha256") != digest(code):
        raise Rejected("hints", "the hints belong to a different implementation")
    return code


def steps(spec, op):
    """All steps of one kind in an exported specification."""
    if isinstance(spec, list):
        return [step for x in spec for step in steps(x, op)]
    if not isinstance(spec, dict):
        return []
    return ([spec] if spec.get("op") == op else []) + steps(list(spec.values()), op)


def created(spec):
    """The names of the contracts that a specification creates."""
    return sorted({step["contract"] for step in steps(spec, "create")})


def relied(spec):
    """The names of the contracts whose guarantee a specification uses."""
    return sorted({step["trust"][1] for step in steps(spec, "call") if step["trust"][0] == "certified"})


def unseen(spec):
    """The calls whose interface declares no answer, once for each line. A certified callee is known, so it needs no warning."""
    rows = {(step["line"], step["method"]["signature"]): None for step in steps(spec, "call")
            if not step["method"]["outputs"] and step["trust"][0] != "certified"}
    return [dict(contract=spec["name"], method=method, line=line) for line, method in sorted(rows)]


def ending(text, name):
    """The text up to the end of the contract NAME, which is its subject then, or None if there is none."""
    depth, inside = 0, None
    for m in re.finditer(r'//[^\n]*|"[^"\n]*"|[{}]|\bcontract\s+(\w+)', text):
        if m[1] and not depth:
            inside = m[1]
        elif m[0] in "{}":
            depth += 1 if m[0] == "{" else -1
            if not depth and inside == name:
                return text[:m.end()] + "\n"
            inside = inside if depth else None
    return None


def bare(x):
    """A specification without its lines."""
    if isinstance(x, dict):
        return {k: bare(v) for k, v in x.items() if k not in ("line", "files")}
    return [bare(v) for v in x] if isinstance(x, list) else x


def meaning(text):
    """What the last contract of a text says, wherever its lines stand."""
    with TemporaryDirectory(prefix="hence-meaning-") as tmp:
        path = Path(tmp) / "Text.hence"
        path.write_text(text)
        return bare(json.loads(specification(path, "--version")))


def same(name, text, other, source):
    """A contract that stands in the source `text` of NAME and has a package of its own has to be the same in both."""
    part = ending(text, other)
    if part not in (None, source) and meaning(part) != meaning(source):
        raise Rejected("callee", f"the package given for {other} was built from another {other} than the one in the source of {name}")


def member(source, package):
    """The package of one contract, as it belongs to this source."""
    text = joined(source)
    creation, runtime, hints = read(package)
    if (package / "source.hence").read_bytes() != text.encode():
        raise Rejected("source", "the package was built from a different source")
    # Wallets read this file, and the theorem does not mention it.
    if (package / "abi.json").read_bytes() != interface(source).encode():
        raise Rejected("bytes", "abi.json is not the interface of the source")
    version = json.loads(specification(source.resolve(), "--version"))
    spec, number = version["host"], version["number"] if version["upgradeable"] else 0
    if number and len(runtime) < upgrade.BEGIN:
        raise Rejected("bytes", "the code is shorter than its prologue")
    replaces = version["upgrade"]["from"] if version["upgrade"] else ""
    code = behind(package, hints)
    if code and (number or replaces):
        raise Rejected("unsupported", "a version with `upgradeable by` or `upgrade from` has its own way to other code, and no proxy in front of it")
    return Part(spec["name"], text, creation, code or runtime, hints, created(spec), relied(spec), number, replaces, version["readings"], version["files"],
                asked(package, spec["name"], hints), spec=spec, proxy=runtime if code else b"")


def asked(package, name, hints):
    """The library in a package. Its bytes were compiled with the contract, and nobody else should ask it."""
    if not hints.get("placement"):
        return None
    folder = package / "library"
    if not (folder / "source.hence").is_file():
        raise Rejected("callee", f"{name} asks a library, so its package is needed in {package.name}/library")
    try:
        creation, runtime, own = read(folder, LIBRARY_FILES)
    except Rejected as exc:
        raise Rejected("callee", f"the library of {name}: {exc.open[0]['goal']}") from exc
    return Part(own["name"], (folder / "source.hence").read_text(), creation, runtime, own)


CREATIONS = ("The theorem covers every creation with exactly this creation code{} and any bytes behind it. If they encode arguments "
             "that the constructor accepts, the contract gets these arguments. Otherwise the creation fails. Surplus bytes are ignored. "
             "The theorem says nothing about a contract with the same runtime code that was created in another way.")
ENGRAVED = ("The constructor writes these fields into the code. The theorem says that each of them stands in every place listed, with "
            "as many bytes as the list says, that no call changes it, and that all other bytes are those of runtime.hex. A place behind "
            "the end of runtime.hex makes the code of the contract longer than that file. So the code on the chain differs from "
            "runtime.hex in these places, and runtimeSha256 is the hash of the file, not of that code.")
DEPLOYMENT = ("The theorem covers a {caller} only if every contract that it calls as {callee} was created with the creation code "
              "of this package and any arguments. The certificate cannot see this, so check the transaction that created that contract. "
              "Equal runtime code is not enough: other creation code can install it with a state that {callee} never has. "
              "Check the values of these arguments too. The theorem holds for all of them, also for an owner or a limit that you would not accept.")

SILENT = ("no call was found in which the library answers. If there is none, the theorem says nothing about the methods that ask it.")

# What the certificate says about a library and cannot see for itself. Lasts in Hence/Core/Sound/Ages.lean is the reason.
STANDING = ("The code of {caller} asks this library at {address} and nowhere else. The theorem covers {caller} as long as that account has the "
            "runtime code of the library or no code at all. While it has none, a method that asks the library can revert without effect, "
            "so what {caller} holds may stay locked until the code is there, but it never does anything wrong. Under this condition neither {caller} nor any other contract of this certificate stands at that "
            "address, which is proved as well. Nothing is claimed once the account has other code. The code of the library cannot remove or "
            "replace itself. So under the rules of Cancun it stays, if the account was created with the creation code of this package or in "
            "an earlier transaction. Otherwise its creator may be able to delete it and put other code there. The certificate cannot see "
            "this, so check the transaction that created that account.")
SINGLE = ("The library was proved only for arguments within these bounds, and {caller} shows them at each call. It does not test them itself, so "
          "no other contract should ask it.")
DEEPEST = ("The EVM allows 1024 calls inside of each other. A method that asks the library and is called at that depth can revert without "
           "effect, whatever its gas.")

LASTING = ("Deploy the new version yourself with the creation code of this package, or check before the upgrade that its account has had this "
           "code since an earlier transaction. Other creation code can install the same bytes, delete the account at the end of the "
           "transaction and put other code there later, and then its creator controls the contract. The certificate cannot see this. The "
           "theorem covers the time after the upgrade only as long as that account keeps the code of this package. The code cannot remove "
           "or replace itself, so under the rules of Cancun it stays in the two cases above.")

PROXIED = ("{name} is a proxy: its own code, runtime.hex, passes every call on to {there}. The theorem covers {name} as long as that account "
           "has the code of implementation.hex, SHA-256 {code}, from the end of the creation of {name} on. Check that it has this code. The code "
           "cannot remove or replace itself, so under the rules of Cancun it stays, unless the account was created in the same transaction by creation code that "
           "can delete it. The certificate cannot see this.")
REPLACED = (" A call that changes `{field}` still does what the source says. After it other code runs, and nothing is claimed about the contract any "
            "more. The source says who can make such a call, and whoever can is trusted with the whole contract.")

UNLOCKED = ("The code of {} has no lock. While one of its methods waits for another contract, everybody can call every method, and "
            "receive() too if there is one. The theorem covers these calls. They begin in the state that the source has at this call: what the "
            "waiting method assigns before the call has happened, and what it does afterwards has not. The invariants of the source hold in "
            "that state too. A person has to judge whether others may act on it.")

UNPAYING = ("The theorem assumes that no transaction is sent by an account that holds the code of a {contract}. Between two transactions its ether can then only grow. "
            "Ethereum refuses a transaction from an account with the code of a contract (EIP-3607). Check this for another chain, and check "
            "that the account has the runtime code of this package itself. An account that only delegates to it (EIP-7702) can send "
            "transactions and spend the ether, and the theorem does not speak about it.")

UNSEEN = ("nobody looks at what {} answers, because its interface declares no result. If it can answer `false`, declare a `bool`. "
          "With `bool?` in the abi section an empty answer counts as true.")

UNCALLED = ("The package shows no successful call of {}. This does not say that there is none: when it is built, a search tries some "
            "arguments, senders and answers of other contracts, and gives up after a while. But if the conditions of a method contradict "
            "each other, it always fails, and the theorem says nothing else about it. So choose arguments for which none of the reasons "
            "above holds, and try this call on a test chain.")


def related(main, package, callees=(), others=None):
    """All contracts that the theorem about MAIN is about, by their names, and MAIN is the first. The CALLEES belong to them in
    any case. OTHERS are packages by the names of their contracts, and only those that somebody needs do."""
    family = {main.name: main}
    for path, folder in callees:
        try:
            part = member(path, folder)
        except Rejected as exc:
            raise Rejected("callee", f"{path.name}: {exc.open[0]['goal']}") from exc
        if part.name in family:
            raise Rejected("callee", f"two packages are named {part.name}")
        family[part.name] = part

    def named(part):
        return [*part.children, *(part.peers if others else ())]
    waiting = [name for part in family.values() for name in named(part)]
    while waiting:
        folder = package / "created" / (name := waiting.pop())
        if name in family:
            continue
        if folder.is_dir():
            if (folder / "source.hence").read_bytes() != (ending(main.source, name) or "").encode():
                raise Rejected("source", f"the package of {name} in created was built from a different source")
        elif others and name in others:
            folder = others[name]
        else:
            continue
        family[name] = member(folder / "source.hence", folder)
        waiting += named(family[name])
    given = [n for n in family if n != main.name] if others is None else sorted({*others} - {main.name})
    option = {} if others is None else {"option": "--package with the package"}
    for part in family.values():
        for names, what in (part.children, "creates"), (part.peers, "relies on"):
            for name in names:
                if name not in family:
                    raise needed(part.name, what, name, given, **option)
        if part.replaces and part is not main:
            raise Rejected("callee", f"{part.name} replaces another version, and only the contract itself can do that")
    if main.replaces and main.replaces not in family:
        raise needed(main.name, "replaces", main.replaces, given, **option)
    for part in family.values():
        for other in family.values():
            if other is not part:
                same(part.name, part.source, other.name, other.source)
    return family


def agreed(found, family, limit, clock):
    """The theorem has to be about these files, whatever the generated text looked like."""
    main, *others = family.values()
    said = found["source"], found["creation"], found["runtime"], found["blockGasLimit"], found["clock"]
    also = [(m["source"], m["creation"], m["runtime"]) for m in found["members"]]
    served = [(m["contract"], m["source"], m["creation"], m["runtime"]) for m in found["libraries"]]
    if said != (*main.said(), limit, clock) or also != [part.said() for part in others] or served != [
            (part.name, *part.library.said()) for part in family.values() if part.library]:
        raise RuntimeError("the theorem is about a different package")
    if found["engraved"] != [row for part in family.values() for row in part.written()]:
        raise RuntimeError("the theorem has other fields in the code than the package")


def engraving(family):
    """Where the code on the chain differs from runtime.hex, if a contract has such a place."""
    places = [row for part in family.values() for row in part.written()]
    return {"engraved": dict(places=places, meaning=ENGRAVED)} if places else {}


def surrounded(found, family):
    """The other contracts of a theorem, and what the reader has to check about them, since the certificate cannot see it."""
    callees = [dict(contract=m["name"], sourceSha256=digest(m["source"].encode()), creationSha256=digest(bytes.fromhex(m["creation"])),
                    runtimeSha256=digest(bytes.fromhex(m["runtime"]))) for m in found["members"]]
    deployment = [dict(contract=part.name, callee=name, condition=DEPLOYMENT.format(caller=part.name, callee=name))
                  for part in family.values() for name in part.peers]
    deployment += [dict(contract=row["contract"], callee=row["name"], condition=STANDING.format(caller=row["contract"], address=f"0x{row['address']}"))
                   for row in found["libraries"]]
    deployment += [dict(contract=row["contract"], condition=UNPAYING.format(contract=row["contract"])) for row in found["ether"]]
    return callees, deployment


def verify(source, package, limit, callees=(), first=False, clock=None, scope=None, search=False, questions=0):
    main = member(source, package)
    if scope and (main.version or main.replaces or main.proxy):
        raise ValueError("a contract with upgrades or behind a proxy is always checked as a whole")
    if scope and scope.only and scope.only not in [m["signature"] for m in main.hints.get("methods", ())] + ["receive()"] * ("receive" in main.hints):
        # Otherwise every path would be left out, and nothing would be open.
        raise ValueError(f"{main.name} has no method {scope.only}")
    # One theorem covers the whole family, so all of its packages are proved together.
    family = related(main, package, callees)
    others = list(family.values())[1:]
    for part in family.values():
        if part.proxy and (others or part.library):
            raise Rejected("unsupported", f"{part.name} stands behind a proxy, and such a contract cannot belong to a family or ask a library yet")
    if main.replaces and (len(others) != 1 or not others[0].version):
        raise Rejected("callee", f"{main.name} belongs to a family of two, itself and the version {main.replaces} that it replaces")
    if main.replaces and (main.hints.get("calls") or main.hints.get("loops")):
        raise Rejected("unsupported", "a version that replaces another one cannot call other contracts or have loops yet")
    try:
        found = check(main, others, limit, first, clock, scope=scope, search=search, questions=questions)
    except Rejected as exc:
        placed(exc.open, main.files)
        raise
    agreed(found, family, limit, clock)
    hidden = unobserved(main, found)
    written = [row for part in family.values() for row in part.written()]
    front = found["behind"]
    if (bytes.fromhex(front["proxy"].removeprefix("0x")) if front else b"") != main.proxy:
        raise RuntimeError("the theorem has another proxy than the package")
    if found["engraved"] != written:
        raise RuntimeError("the theorem has other fields in the code than the package")
    settled(found, main, others)
    bound, deployment = surrounded(found, family)
    libraries = [dict(contract=row["contract"], name=row["name"], address=f"0x{row['address']}", sourceSha256=digest(row["source"].encode()),
                      creationSha256=digest(bytes.fromhex(row["creation"])), runtimeSha256=digest(bytes.fromhex(row["runtime"])), calls=row["calls"],
                      methods=row["methods"], bounds=SINGLE.format(caller=row["contract"]), depth=DEEPEST) for row in found["libraries"]]
    if main.replaces:
        previous = family[main.replaces]
        requirement = (f"Check that {previous.name} was created with the original package, creation code SHA-256 {digest(previous.creation)}. "
                 "Another build of the same specification can assign different storage slots. ")
        if previous.written():
            requirement += "Compare the deployed code using the constructor fields listed under engraved. "
        else:
            requirement += f"The original runtime code must have SHA-256 {digest(previous.runtime)}. "
        deployment.append(dict(contract=main.replaces, callee=main.name, condition=requirement + LASTING))
    if front:
        there = f"0x{front['address']:040x}" if front["address"] is not None else f"the address in `{front['field']}`, slot 0x{front['slot']:064x}"
        deployment.append(dict(contract=main.name, callee=None, condition=PROXIED.format(name=main.name, there=there, code=digest(main.runtime)) + (
            REPLACED.format(field=front["field"]) if front["field"] else "")))
        front = dict(address=front["address"] and f"0x{front['address']:040x}", slot=front["slot"] and f"0x{front['slot']:064x}", field=front["field"],
                     implementationSha256=digest(main.runtime))
    missed = uncalled(found)
    made = [main.name, *[*family][1+len(callees):]]      # not the callees, which have packages of their own
    unchecked = [row | {"condition": UNSEEN.format(row["method"])} for name in made for row in unseen(family[name].spec)]
    for name in made:
        placed([row for row in unchecked if row["contract"] == name], family[name].files)
    return {"schema": "hence.core.report.v1", "status": "verified", "theorem": found["theorem"], "histories": found["histories"],
            "sourceSha256": digest(main.source.encode()), "creationSha256": digest(main.creation), "runtimeSha256": digest(main.proxy or main.runtime),
            # only for a proxy: whose code the specification is about
            **({"behind": front} if front else {}),
            "blockGasLimit": limit, "clock": clock, "moments": found["moments"], "upgradeable": found["upgradeable"], "upgrade": found["upgrade"], "constructor": found["constructor"],
            "creations": CREATIONS.format(f", or with that of {main.replaces} and upgraded later" if main.replaces else ""), "example": found["example"], "methods": found["methods"],
            "uncalled": UNCALLED.format(", ".join(missed)) if missed else None,
            "idle": found["idle"], "idleAfterUpgrade": found["idleAfterUpgrade"], "storage": found["storage"] | {"shared": together(main.hints["places"])}, "computed": found["computed"], **({"ether": found["ether"]} if found["ether"] else {}), **engraving(family), "unobserved": hidden, "callees": bound, **({"libraries": libraries} if libraries else {}), "deployment": deployment, "premises": found["premises"],
            "readings": main.readings, "unseen": unchecked,
            # only if there is such a contract
            **({"unlocked": [dict(contract=n, meaning=UNLOCKED.format(n)) for n in found["unlocked"]]} if found.get("unlocked") else {}),
            "axioms": found["axioms"], "native": found["native"],
            "solvers": found["solvers"], "tactics": "compiled" if compiled else "interpreted"}


def earlier(since, package):
    """The runtime of an earlier version, for --since. Its paths were proved for its own source, storage and loops, and only the
    code is compared later. So nothing else may differ, except what a control of the code alters: the hashes, the claimed gas,
    and loops that the new code does not have."""
    if (since / "source.hence").read_bytes() != (package / "source.hence").read_bytes():
        raise ValueError("--since needs a package of the same source, use --only for another one")
    new, old = (json.loads((x / "hints.json").read_text()) for x in (package, since))
    entries = lambda hints: [{k: v for k, v in m.items() if k != "gas"} for m in (*hints["methods"], hints.get("receive", {}))]
    differ = [k for k in sorted(new.keys() | old.keys()) if k not in ("runtime", "creation", "methods", "receive", "cuts", "loops", "example", "examples")
              and new.get(k) != old.get(k)]
    differ += ["methods"] * (entries(new) != entries(old)) + [k for k in ("cuts", "loops") if any(x not in old.get(k, []) for x in new.get(k, []))]
    if differ:
        raise ValueError(f"--since needs a package with the same hints, but these differ: {', '.join(differ)}")
    return read_image(since / "runtime.hex")


def portion(text):
    """The value of --part. There are ten digits to divide."""
    k, n = map(int, text.split("/"))
    if not 1 <= k <= n or not 2 <= n <= 10:
        raise ValueError(text)
    return k, n


def sample(text):
    """The value of --example. What it leaves out is zero or the default of the search."""
    try:
        x = {"value": 0, "time": 1_800_000_000, "sender": 0xde9107e5} | json.loads(text)
        if x.keys() != {"arguments", "value", "time", "sender"} or not all(type(n) is int for n in (*x["arguments"], x["value"], x["time"], x["sender"])):
            raise ValueError
        return possible(x)
    except (TypeError, ValueError) as exc:
        raise argparse.ArgumentTypeError("it has the form {\"arguments\": [1, 2], \"value\": 0, \"sender\": 3735928559, \"time\": 1800000000}, with numbers "
                                         "that fit, and only the arguments are needed") from exc


def address(text):
    """The value of --library."""
    if not re.fullmatch(r"0x[0-9a-fA-F]{1,40}", text) or int(text, 16) <= 0xFFFF:
        raise argparse.ArgumentTypeError("it is an address as 0x and hexadecimal digits, and the first ones are kept for precompiled contracts")
    return int(text, 16)


def limits(parser, args):
    """Refuses limits that make no theorem, or one about nothing."""
    if args.clock is not None and not 32 <= args.clock <= 256:
        # The block time is above 2^30 already, so a theorem for less would say nothing about a real chain.
        parser.error("--clock is a number of bits from 32 on, since 2^31 seconds end in 2038, and up to 256, since every block time is below 2^256")
    if not 21_000 <= args.block_gas_limit <= 2**32:
        parser.error("--block-gas-limit is a number from 21000, which is the least that a transaction costs, to 2^32")


def build(source, package, limit, callees=(), first=False, clock=None, runs=None, address=None, example=None, scope=None, apart=False, estimates=True):
    if os.path.lexists(package):    # also a link that leads nowhere
        free = next(x for n in itertools.count(2) if not os.path.lexists(x := package.with_name(f"{package.name}-{n}")))
        raise FileExistsError(f"{package} exists, and a build never overwrites anything. Choose a new folder, for example {free}")
    package.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=package.parent, prefix=f".{package.name}-") as tmp:
        folder = Path(tmp) / "package"
        folder.mkdir()
        try:
            report = made(source, folder, limit, callees, first, clock, runs, address, example, scope, apart, estimates)
        except Partial:
            stored(folder, package)
            raise
        stored(folder, package)
    return report


def stored(folder, package):
    """Moves the finished package to its place, unless another build was faster."""
    try:
        folder.rename(package)
    except OSError as exc:
        if not os.path.lexists(package):
            raise
        raise FileExistsError(f"{package} exists now, although it did not when this build began. It stays as it is") from exc


def offspring(source, version, folder, callees, *options):
    """Builds the contracts that SOURCE creates and those that they create in turn, each in FOLDER under its name. The
    result has pairs of a source and a package, and those of the callees that a contract needs come before it."""
    text, pairs, needs = joined(source), {}, {}

    def known(path, package):
        spec = json.loads(specification(path.resolve()))
        pairs[spec["name"]], needs[spec["name"]] = (path, package), {*created(spec), *relied(spec)}
        return spec["name"]

    def add(names, above=()):
        for name in names:
            part = ending(text, name)
            if name in pairs or name in above or part is None:
                continue  # verify says what is missing
            place = folder.parent.with_name(f"{name}.hence")  # beside the package, and gone with it
            place.write_text(part)
            spec = json.loads(specification(place.resolve()))
            add(created(spec), (*above, name))
            wanted = [*created(spec), *relied(spec)]
            for x in wanted:
                wanted += sorted(needs.get(x, set()) - {*wanted})
            try:
                build(place, folder / name, *options[:1], [pairs[x] for x in wanted if x in pairs], *options[1:])
            except Rejected as exc:
                for row in exc.open:
                    row["contract"] = row.get("contract") or name
                placed(exc.open, version["files"])
                placed(exc.open, version["files"], "hint")
                raise
            known(folder / name / "source.hence", folder / name)

    for pair in callees:
        name = known(*pair)
        same(version["host"]["name"], text, name, joined(pair[0]))
    add(created(version["host"]))
    return [*pairs.values()]


def written(folder, out, second, text, example, reasons=None):
    """Writes what the compiler has made into FOLDER and returns the hints. REASONS says what an open proof has changed: `parted`
    why no fields share a slot, and `stored` why the fields that only the constructor writes do not stand in the code. `long` says
    which of both the length of the code has changed."""
    from backend.core import ir
    (folder / "creation.hex").write_text(f"0x{out.creation.hex()}\n")
    (folder / "runtime.hex").write_text(f"0x{out.runtime.hex()}\n")
    hints = out.hints | ({"example": example} if example else {}) | ({"kept": out.program.kept} if out.program.kept else {}) | (reasons or {})
    (folder / "hints.json").write_text(json.dumps(hints, indent=1) + "\n")
    (folder / "ir.json").write_text(json.dumps(ir.to_json(out.program), indent=1) + "\n")
    if second:
        (folder / "library").mkdir(exist_ok=True)
        (folder / "library/source.hence").write_text(text)
        (folder / "library/creation.hex").write_text(f"0x{second.creation.hex()}\n")
        (folder / "library/runtime.hex").write_text(f"0x{second.runtime.hex()}\n")
        (folder / "library/hints.json").write_text(json.dumps(second.hints, indent=1) + "\n")
    return hints


def shares(out):
    """Whether fields share a storage slot."""
    return any(len(word) > 1 for family in out.program.families.values() for word in family.words)


def stuck(exc):
    """Whether another code can help a proof that stayed open. Only Lean leaves a proof open. A package that is missing
    or too much gas needs something else. With an example that breaks a rule the source is wrong, whatever the code. After a
    run that lacked time or memory this stays open: the code must not depend on the machine."""
    proofs = any(row.get("reason") in ("condition", "layout") and not row.get("contract") for row in exc.open)
    return proofs and not exc.short and not any(row.get("example") for row in exc.open)


def simpler(out, hints, exc):
    """What the compiler can do without where a proof stays open, in the order in which it is tried: fields that share a slot,
    each field in the code if there are few, all of these, and both. Each comes with the fields that go back into the storage,
    and with the reasons for the package. Of the fields in the code the one with the fewest places goes first, since the calls
    lose the least by it. Which method stayed open does not matter: that can depend on what else the machine does."""
    from backend.core.hints import named
    methods = sorted({row["method"] for row in exc.open if row.get("method")})
    most = max((row["questions"] for row in exc.open if row.get("questions")), default=0)
    reason = lambda fields: {"fields": fields, "methods": methods} | ({"questions": most} if most else {})
    parted = {"parted": reason(together(hints["places"]))} if shares(out) else {}
    count = Counter((family, field) for _, _, (family, field, _) in out.holes)
    stored = lambda fields: {"stored": reason([named(out.program, *f) for f in fields])}
    # A two-word constant can only move as a unit. Charge all uses together
    # and report both physical fields, including on the first retry.
    owner = {(t+end, t+end): (t, t) for t in out.program.limbs for end in (".lo", ".hi")}
    groups = {}
    for f in sorted(count):
        groups.setdefault(owner.get(f, f), []).append(f)
    ordered = sorted(groups.values(), key=lambda group: (sum(count[f] for f in group), group))
    fields = [f for group in ordered for f in group]
    ways = [((), parted)] if parted else []
    if 1 < len(ordered) <= FEW:
        ways += [(tuple(group), stored(group)) for group in ordered]
    if fields:
        ways.append((tuple(fields), stored(fields)))
    return ways + ([(tuple(fields), parted | stored(fields))] if parted and fields else [])


def lengthy(out):
    """What the compiler does without because the code would be too long for the chain: the fields that only the constructor
    writes and that have slots for this reason, and whether each field has a slot of its own."""
    from backend.core import codegen, opt
    from backend.core.hints import named
    if not out.left:
        return {}
    fields = codegen.engraved(out.program, opt.Names()) if "fixed" in out.left else ()
    return {"long": {"fields": sorted(named(out.program, *f) for f in fields), "apart": "packing" in out.left}}


def changed(reasons):
    """What the user hears when another attempt begins."""
    where = [f"where fields share a slot ({'; '.join(map(', '.join, reasons['parted']['fields']))})"] if "parted" in reasons else []
    where += [f"where the code has what only the constructor writes ({', '.join(reasons['stored']['fields'])})"] if "stored" in reasons else []
    most = next(iter(reasons.values())).get("questions")
    return (f"a proof stays open {' and '.join(where)}" + f", since one path asks {most} hard questions" * bool(most) + ". "
            + ("Each field gets a slot of its own now, which --apart does at once" if "stored" not in reasons else "Each of them gets a slot now"))


def made(source, folder, limit, callees, first, clock, runs, address, example, scope, apart=False, estimates=True):
    """Fills the empty FOLDER with the package of SOURCE and verifies it. With APART no fields share a storage slot."""
    from backend.core import choose, codegen, ir, placement, share
    version = json.loads(specification(source.resolve(), "--version"))
    spec = version["host"]
    try:
        was = None
        if version["upgrade"]:
            old = version["upgrade"]["from"]
            before = next((f for path, f in callees if json.loads(specification(path.resolve()))["name"] == old), None)
            if before is None:
                raise needed(spec["name"], "replaces", old)
            was = json.loads((before / "hints.json").read_text())
        program, places = upgrade.lower(version, was, clock, estimates=estimates)
        # A contract creates others with the bytes of their packages.
        library = {json.loads(specification(path.resolve()))["name"]: SimpleNamespace(creation=read_image(folder / "creation.hex"))
                   for path, folder in offspring(source, version, folder / "created", callees, limit, first, clock)}
        for name in codegen.children(program):
            if name not in library:
                raise needed(spec["name"], "creates", name)
        if address is not None and places:
            raise Rejected("unsupported", "a version that replaces another one cannot use a library yet")

        def compiled(lowered, packing, stored=()):
            program, places = lowered
            options = codegen.Options(packing=packing, stored=stored, **({} if runs is None else {"runs": runs, "search": True}))
            if address is None:
                made = codegen.compile(program, options, places=places, library=library), None, None
            else:
                made = placement.compile(program, address, options, library)
            if endless := [m for m in made[0].hints["methods"] if m["gas"]["max"] is None]:
                # `verify` accepts this for code that exists already. New code has no reason to need it.
                rejected = Rejected("gas", "")
                rejected.open = [dict(method=m["signature"], goal=f"the compiler finds no gas bound: {m['gas'].get('why')}") for m in endless]
                raise rejected
            return made
        lowered = program, places
        out, second, text = compiled(lowered, not apart)
    except ir.IRError as exc:
        rejected = Rejected("unsupported" if "support" in str(exc) else "unrepresentable", str(exc))
        placed(rejected.open, version["files"])
        raise rejected from exc
    except (Rejected, OSError):
        raise
    except Exception as exc:
        method, line = getattr(exc, "where", ("", 0))
        rejected = Rejected("unsupported", (f"line {line}: " if line else "") + f"the compiler itself fails{f' in {method}' if method else ''} "
                            f"({type(exc).__name__}: {exc}). This is a mistake in Hence and not in the source. Please report it with the source")
        placed(rejected.open, version["files"])
        raise rejected from exc
    (folder / "source.hence").write_bytes(joined(source).encode())
    (folder / "abi.json").write_text(interface(source))
    kept, reasons = (), lengthy(out)
    hints = written(folder, out, second, text, example, reasons)
    if reasons:
        import core_explain     # it imports this file
        for row in core_explain.lengthy(reasons):
            print(f"{spec['name']}: {row}", file=sys.stderr, flush=True)
    try:
        try:
            limited = QUESTIONS if shares(out) or out.holes else 0
            report = verify(source, folder, limit, callees, first, clock, scope, search=True, questions=limited)
        except Rejected as exc:
            if not stuck(exc):
                raise
            ways = [(False, kept, why) for kept, why in simpler(out, hints, exc)]
            # An estimate and its neighbours add branches to the proof at loop entry. Try the general
            # search on the same layout first. Never change the search for a subset of its paths.
            if estimates and not scope and out.program.estimated and any(
                row.get("reason") == "condition" and not row.get("contract") and (row.get("path") or "").startswith("start of the loop ")
                for row in exc.open):
                ways.insert(0, (True, (), {}))
            for n, (direct, kept, reasons) in enumerate(ways, 1):
                last = n == len(ways)
                try:
                    # Keep a change of root search for later layouts only if it compiles.
                    candidate = upgrade.lower(version, was, clock, estimates=False) if direct else lowered
                    out, *rest = compiled(candidate, not apart and "parted" not in reasons, kept)
                    lowered = candidate
                except (ir.IRError, Rejected):
                    if last:
                        raise exc from None
                    continue
                message = "a loop proof stays open. Trying the general root search without trial rounds" if direct else changed(reasons)
                print(f"{spec['name']}: {message}", file=sys.stderr, flush=True)
                reasons = reasons | lengthy(out)
                hints = written(folder, out, *rest, example, reasons)
                try:
                    # only the last attempt tells the user what is open, so each other one ends at the first open condition
                    report = verify(source, folder, limit, callees, first or not last, clock, scope, search=True, questions=0 if last else QUESTIONS)
                    break
                except Rejected as other:
                    if last or not stuck(other):
                        raise
            else:
                raise
        if "parted" in reasons:
            report["storage"]["apart"] = reasons["parted"]["methods"]
        report["storage"] |= reasons
        if not apart and "parted" not in reasons and "packing" not in out.left and (closer := share.closer(out.bare, codegen.Options(packing=True, stored=kept, fixed=bool(out.holes)), spec)):
            placed([at for row in closer for at in row["limits"]], version["files"])
            report["storage"]["closer"] = closer
        if apart:
            report["storage"]["asked"] = True
        if names := choose.untried(out, codegen.Options(search=runs is not None)):
            report["engraved"]["untried"] = names
    except Rejected as exc:
        file, line = home(version["files"], spec["constructor"]["line"])
        for row in exc.open:
            if line and row["method"] == "constructor" and not row.get("line") and not row.get("contract"):
                row |= {"line": line} | ({"file": file} if file else {})
        unlimited(exc.open, out.program.notes, clock, {m["signature"]: m["name"] for m in spec["methods"]})
        timeless(exc.open, spec, clock)
        wordy(exc.open, spec)
        unproved(exc.open)
        later(exc.open)
        placed(exc.open, version["files"], "hint")
        raise
    # With the examples in the package, the next check does not have to search.
    calls = {m["signature"]: m["example"] for m in report["methods"] if m["example"]}
    (folder / "hints.json").write_text(json.dumps(hints | {"example": report["example"], "examples": calls}, indent=1) + "\n")
    return report


def unobserved(main, found):
    """The fields whose writes only cost gas, see core_unobserved.py. The next version of a contract may read what this one stores."""
    if main.version or main.replaces or not main.spec:
        return []
    open_ = {(m["signature"], r["line"]) for m in found["methods"] for r in m["reverts"] if r["kind"] in ("debit", "undefined", "no-solution")}
    rows = core_unobserved.unobserved(main.spec, open_, {x["table"] for x in found["computed"] if x["contract"] == main.name},
                                      main.hints.get("kept", {}))
    for row in rows:
        placed(row["rules"] + [row["limit"]] * bool(row["limit"]), main.files)
    return rows


def uncalled(report):
    """The methods for which no successful call was found. A method that upgrades needs code that the search does not have."""
    upgrades = {(report[key] or {}).get("method") for key in ("upgradeable", "upgrade")}
    return [m["signature"] for m in report["methods"] if not m["example"] and m["signature"] not in upgrades]


def text():
    """The reports for a reader. That file imports this one, so it is not needed before."""
    import core_explain
    return core_explain


def refusal(exc):
    return {"schema": "hence.core.rejection.v1", "status": "rejected", "reason": exc.reason,
            "open": [{"method": None, "line": None, "path": "", "assumptions": [], **r} for r in exc.open]}


def main(argv=None, command=None):
    """`command` is the name of the installed command that runs this program for a user."""
    name = command or "core"
    parser = argparse.ArgumentParser(prog=command and f"{command} {argv[0]}", description=__doc__ if command is None else ABOUT,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    if command is None:
        parser.add_argument("action", choices=("build", "verify"))
    else:
        parser.set_defaults(action=argv[0])
        argv = argv[1:]
    parser.add_argument("source", type=Path)
    parser.add_argument("package", type=Path)
    parser.add_argument("--block-gas-limit", type=int, default=BLOCK, metavar="N", help="default: %(default)s")
    parser.add_argument("--clock", type=int, metavar="N", help="assume block times below 2^N, which the theorem then states")
    parser.add_argument("--callee", type=Path, nargs=2, action="append", default=[], metavar=("SOURCE", "PACKAGE"))
    parser.add_argument("--first", action="store_true", help="stop at the first open condition")
    parser.add_argument("--jobs", type=int, metavar="N",
                        help="paths of a method to prove at the same time, for a long contract on a large machine (default: 6 to 14, "
                             "by its threads and free memory)")
    parser.add_argument("--memory", type=float, metavar="GB",
                        help="how much memory Lean may use for a proof (default: what is free, but at least three quarters of the whole)")
    parser.add_argument("--runs", type=int, metavar="N",
                        help="build: calls expected per deployment, few for short code and many for cheap calls")
    parser.add_argument("--no-estimates", action="store_true",
                        help="build: use the general root search directly, skipping trial values")
    parser.add_argument("--apart", action="store_true",
                        help="build: a storage slot for each field, for a long contract whose proof stays open where fields share a slot")
    parser.add_argument("--library", type=address, metavar="ADDRESS",
                        help="build: place shared mathematics in a library at this address")
    parser.add_argument("--example", type=sample, metavar="JSON",
                        help="build: a creation that succeeds, if none is found, for example "
                             "'{\"arguments\": [1, 2], \"value\": 0, \"sender\": 3735928559, \"time\": 1800000000}'")
    parser.add_argument("--tactics", choices=("compiled", "interpreted"),
                        help="default: compiled. The other way is several times slower")
    parser.add_argument("--show-proof", action="store_true",
                        help="also print what was open in the proof, in the words of Lean, where an example shows what is wrong")
    if command is None:
        parser.add_argument("--since", type=Path, metavar="PACKAGE", help="verify, for tests: leave out the paths that this package of the same source has as well")
        parser.add_argument("--only", metavar="METHOD", help="for tests: leave out all other methods, for example 'pay(address,uint256)'")
        parser.add_argument("--part", type=portion, metavar="K/N", help="for tests: check the K-th of N parts of all paths, N from 2 to 10")
    parser.add_argument("--json", action="store_true", default=command is None,
                        help="print the report as one line of JSON" + (", which this program always does" if command is None else ""))
    args = parser.parse_args(argv)
    if args.library is not None and args.action != "build":
        parser.error("--library is for build, the package keeps it")
    if args.example is not None and args.action != "build":
        parser.error("--example is for build, the package keeps it")
    if args.runs is not None and (args.action != "build" or args.runs < 1):
        parser.error("--runs is a positive number for build")
    if args.no_estimates and args.action != "build":
        parser.error("--no-estimates is for build, the package keeps it")
    if args.apart and args.action != "build":
        parser.error("--apart is for build, the package keeps it")
    if args.jobs is not None and not 1 <= args.jobs <= 64:
        parser.error("--jobs is a number from 1 to 64")
    if args.memory is not None and not 3 <= args.memory <= 4096:
        parser.error("--memory is a number of gigabytes from 3 on, since the engine alone takes 2")
    limits(parser, args)
    since, only, part = (getattr(args, x, None) for x in ("since", "only", "part"))
    if only and part:
        parser.error("--only and --part exclude each other")
    if since is not None and args.action != "verify":
        parser.error("--since is for verify, a new package has no earlier version")
    present(parser, args.source, *(source for source, _ in args.callee),
            packages=[*[args.package] * (args.action == "verify"), *(package for _, package in args.callee)])
    core_stop.ready()
    core_solvers.find()
    make = command is not None
    global jobs, memory
    jobs, memory = args.jobs, args.memory
    try:
        built(name, *(core_native.ROOTS if make else MODULES), make=make)
        tactics(args.tactics or "compiled", name, make)
        scope = Scope(earlier(since, args.package) if since else b"", only or "", part or ()) if since or only or part else None
        shared = args.source, args.package, args.block_gas_limit, args.callee, args.first, args.clock
        report = build(*shared, args.runs, args.library, args.example, scope, args.apart, estimates=not args.no_estimates) if args.action == "build" else verify(*shared, scope)
    except KeyboardInterrupt as exc:
        print(f"{name}: {str(exc) or 'stopped'}", file=sys.stderr)
        return 130
    except Partial:
        print(json.dumps({"schema": "hence.core.partial.v1", "status": "partial", "since": since and str(since), "only": only, "part": part}))
        return 4
    except Rejected as exc:
        if args.action == "verify" and exc.reason == "condition":
            undated(exc.open, json.loads(specification(args.source.resolve())), args.clock)
        print(json.dumps(refusal(exc), ensure_ascii=False) if args.json else "\n".join(text().rejection(exc, args.show_proof)))
        return 3
    except (OSError, RuntimeError, ValueError) as exc:
        print(f"{name}: {exc}", file=sys.stderr)
        return 1
    if report["example"].get("asks", True) is None:
        print(f"{name}: warning: {SILENT}", file=sys.stderr, flush=True)
    if report["uncalled"] and args.json:
        print(f"{name}: warning: {report['uncalled']}", file=sys.stderr, flush=True)
    for row in report["unseen"] if args.json else ():
        print(f"{name}: warning: {text().place(row)}: {row['condition']}", file=sys.stderr, flush=True)
    print(json.dumps(report, ensure_ascii=False) if args.json else "\n".join(text().report(report, args.package)))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
