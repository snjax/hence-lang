#!/usr/bin/env python3
"""Search example calls for a contract without proving anything.

    core_tries.py SOURCE [--callee SOURCE]... [--calls]

Prints the methods for which the search of the report finds no successful call. It takes seconds to minutes where the
certificate can take much longer, so use it while you write a contract. The code is the one that `core.py build` makes
without options. Name every contract that SOURCE creates or calls as certified with --callee. With --calls it also
prints the calls. The exit code is 1 if a method has no example. A version that replaces another one is refused, since its
examples begin with the upgrade.
"""
import argparse
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "scripts")]
import core
from backend.core import codegen, stock

SEARCH = """
#eval show IO Unit from do
  let need := Exec.startGas package.runtime creation 1000000
  let some x ← package.sample creation need | IO.println "SEARCH none"
  let (rows,states,runs) ← package.trials (← package.starts creation need x)
  let names := package.spec.methods.map (·.canonical) ++ package.spec.receive.toList.map fun _ => "receive()"
  for (n,r) in names.zip rows do
    match r with
    | none => IO.println s!"MISSED {n}"
    | some r => IO.println s!"FOUND {n} {(repr r).pretty 1000000}"
  IO.println s!"SEARCH {states.length} {runs}"
end Certificate
"""


def family(source, callees):
    """The contract and its callees, compiled. A contract holds the creation code of those that it creates."""
    todo, library, parts = [source, *callees], {}, {}
    while todo:
        path = todo.pop()
        version = json.loads(core.specification(path, "--version"))
        if version["upgrade"]:
            raise SystemExit(f"{path.name}: the examples of a version that replaces another one begin with the upgrade")
        spec = version["host"]
        program = stock.lower(spec)[0]
        missing = [name for name in codegen.children(program) if name not in library]
        if missing:
            if not todo or todo[0] == path:
                raise SystemExit(f"{spec['name']} creates {', '.join(missing)}, name its source with --callee")
            todo.insert(0, path)
            continue
        out = codegen.compile(program, codegen.Options(packing=False), library=library)
        library[spec["name"]] = SimpleNamespace(creation=out.creation)
        parts[path] = core.Part(spec["name"], core.joined(path), out.creation, out.runtime, out.hints, core.created(spec), core.relied(spec))
    for part in parts.values():
        for name in part.peers:
            if name not in library:
                raise SystemExit(f"{part.name} calls {name} as certified, name its source with --callee")
    return [parts[path] for path in (source, *callees)]


def search(source, callees=()):
    """The examples by method, None where there is none, the number of states and that of calls. None without a creation."""
    main, *others = family(source.resolve(), [path.resolve() for path in callees])
    text = core.certificate(main, others, core.BLOCK, False)
    text = re.sub(r"^core_member .*\n", "", text[:text.index("\ncore_verified ")], flags=re.M) + SEARCH
    with TemporaryDirectory(prefix="hence-tries-") as tmp:
        path = Path(tmp) / "Search.lean"
        path.write_text(text)
        out, err, code = core.lean(path)
    end = re.search(r"^SEARCH (.*)$", out, re.M)
    if code or not end:
        raise RuntimeError(out + err)
    if end[1] == "none":
        return None
    rows = {name: call or None for _, name, call in re.findall(r"^(FOUND|MISSED) (\S+) ?(.*)$", out, re.M)}
    return rows, *map(int, end[1].split())


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("source", type=Path)
    ap.add_argument("--callee", type=Path, action="append", default=[], metavar="SOURCE")
    ap.add_argument("--calls", action="store_true")
    args = ap.parse_args()
    core.tactics("compiled")
    found = search(args.source, args.callee)
    if found is None:
        print("no successful creation found")
        return 1
    rows, states, runs = found
    for name, call in rows.items():
        if args.calls and call:
            print(f"{name}: {call}")
    missed = [name for name, call in rows.items() if not call]
    print(f"{len(rows) - len(missed)} of {len(rows)} methods have an example, after {runs} calls and {states} states")
    if missed:
        print("no successful call of " + ", ".join(missed))
    return bool(missed)


if __name__ == "__main__":
    raise SystemExit(main())
