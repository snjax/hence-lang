#!/usr/bin/env python3
"""Search example calls for a contract without proving anything.

    core_tries.py SOURCE [--callee SOURCE]... [--calls] [--seed N]

Prints the methods for which the search of the report finds no successful call. It takes seconds to minutes where the
certificate can take much longer, so use it while you write a contract. The code is the one that `core.py build --apart`
makes. Name every contract that SOURCE creates or calls as certified with --callee. With --calls it also
prints the calls in the form of the report. --seed tries other calls: a method that few seeds find is a gap of the search.
The exit code is 1 if a method has no example. A version that replaces another one is refused, since its examples begin
with the upgrade.
"""
import argparse
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import pickle
import re
import sys
from tempfile import NamedTemporaryFile, TemporaryDirectory
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "scripts")]
import core
import core_unproved
from backend.core import codegen, upgrade

SEARCH = """#eval show IO Unit from do
  let need := Exec.startGas package.runtime creation 1000000
  let some x ← package.sample creation need | IO.println "SEARCH none"
  let (rows,states,runs) ← package.searched (← package.starts creation need x) (seed := SEED)
  let names := package.spec.methods.map (·.canonical) ++ package.spec.receive.toList.map fun _ => "receive()"
  for (n,r) in names.zip rows do
    match r with
    | none => IO.println s!"MISSED {n}"
    | some r => IO.println s!"FOUND {n} {r.json.compress}"
  IO.println s!"CREATION {need} {x.json.compress}"
  IO.println s!"SEARCH {states.length} {runs}"
"""


# A folder that several processes share. Then no contract is compiled twice.
STORE = None


@lru_cache(None)
def exported(path):
    """What Lean says about a source. Every call reads it again, because the compiler changes its input."""
    return core.specification(path, "--version")


def compiled(source, children, make, *options):
    """What MAKE returns for this source, which creates CHILDREN, or what another process has stored about it."""
    if STORE is None:
        return make()
    path = Path(STORE) / sha256(repr((source, sorted((name, c.creation) for name, c in children.items()), options)).encode()).hexdigest()
    if not path.exists():
        with NamedTemporaryFile(dir=STORE, delete=False) as out:
            pickle.dump(make(), out)
        Path(out.name).replace(path)
    return pickle.loads(path.read_bytes())


def family(source, callees, packing=False):
    """The contract and its callees, compiled. A contract holds the creation code of those that it creates. The limit of the block
    times is the one of the proof, and with PACKING fields share a slot, which the driver does unless a proof stays open then."""
    todo, library, parts = [source, *callees], {}, {}
    clock = core_unproved.options(source)["clock"]
    while todo:
        path = todo.pop()
        version = json.loads(exported(path))
        if version["upgrade"]:
            raise SystemExit(f"{path.name}: the examples of a version that replaces another one begin with the upgrade")
        spec = version["host"]
        program, places = upgrade.lower(version, None, clock)
        children = codegen.children(program)
        missing = [name for name in children if name not in library]
        if missing:
            if not todo or todo[0] == path:
                raise SystemExit(f"{spec['name']} creates {', '.join(missing)}, name its source with --callee")
            todo.insert(0, path)
            continue
        def make():
            out = codegen.compile(program, codegen.Options(packing=packing), places=places, library=library)
            return core.Part(spec["name"], text, out.creation, out.runtime, out.hints, core.created(spec), core.relied(spec), program.version)
        text = core.joined(path)
        parts[path] = library[spec["name"]] = compiled(text, {name: library[name] for name in children}, make, packing, clock)
    for part in parts.values():
        for name in part.peers:
            if name not in library:
                raise SystemExit(f"{part.name} calls {name} as certified, name its source with --callee")
    return [parts[path] for path in (source, *callees)]


def run(parts, commands):
    """What Lean prints for COMMANDS after the definitions of these contracts. Nothing is proved about them."""
    main, *others = parts
    text = core.certificate(main, others, core.BLOCK, False)
    text = re.sub(r"^core_member .*\n", "", text[:re.search(r"^core_(verified|replaceable) ", text, re.M).start()], flags=re.M)
    with TemporaryDirectory(prefix="hence-tries-") as tmp:
        path = Path(tmp) / "Search.lean"
        path.write_text(text + commands + "end Certificate\n")
        out, err, code = core.lean(path)
    if code:
        raise RuntimeError(out + err)
    return out


def search(parts, seed=0):
    """The examples by method, None where there is none, the number of states and that of calls, the gas bound of the creation,
    and the creation of those examples that name none. None without a creation."""
    out = run(parts, SEARCH.replace("SEED", str(seed)))
    end = re.search(r"^SEARCH (.*)$", out, re.M)
    if end[1] == "none":
        return None
    rows = {name: json.loads(call) if call else None for _, name, call in re.findall(r"^(FOUND|MISSED) (\S+) ?(.*)$", out, re.M)}
    need, first = re.search(r"^CREATION (\d+) (.*)$", out, re.M).groups()
    return rows, *map(int, end[1].split()), int(need), json.loads(first)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("source", type=Path)
    ap.add_argument("--callee", type=Path, action="append", default=[], metavar="SOURCE")
    ap.add_argument("--calls", action="store_true")
    ap.add_argument("--seed", type=int, default=0, metavar="N", help="try other calls than `hence build`, which uses 0")
    args = ap.parse_args()
    core.tactics("compiled")
    found = search(family(args.source.resolve(), [path.resolve() for path in args.callee]), args.seed)
    if found is None:
        print("no successful creation found")
        return 1
    rows, states, runs, *_ = found
    for name, call in rows.items():
        if args.calls and call:
            print(f"{name}: {json.dumps(call)}")
    # A method that upgrades needs code that the search does not have.
    gate = json.loads(core.specification(args.source.resolve(), "--version"))["upgradeable"]
    rows = {name: call for name, call in rows.items() if not gate or name != gate["method"]}
    missed = [name for name, call in rows.items() if not call]
    print(f"{len(rows) - len(missed)} of {len(rows)} methods have an example, after {runs} calls and {states} states")
    if missed:
        print("no successful call of " + ", ".join(missed))
    return bool(missed)


if __name__ == "__main__":
    raise SystemExit(main())
