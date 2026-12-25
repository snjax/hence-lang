#!/usr/bin/env python3
"""Compare the gas that the compiler promises for each method of the milestones with what it was when it was stored.

    python3 -B scripts/core_prices.py [--jobs J] [--write] [SOURCE ...]

A change of the compiler can make a method dearer, and its certificate still holds, so no other check notices it.
The run fails if a method needs more than 2 % more gas than tests/core/prices.json says, or has no promise any more.
One that got cheaper by as much is named. If a higher price is worth it, or the source has changed, store the new numbers
with --write. Nothing is proved here: the suites of the milestones check the promises.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
import json
import os
from pathlib import Path
import sys
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "scripts")]
import core
from backend.core import codegen, upgrade

STORE = ROOT / "tests/core/prices.json"
NOTED = 1.02


def milestones():
    """The sources of all milestones."""
    data = json.loads((ROOT / "tests/core/milestones.json").read_text())["milestones"]
    return sorted({case["source"] for m in data for case in m["cases"]})


def compiled(source, known):
    """The output of the compiler. KNOWN has the sources of the contracts that others create or replace, by name."""
    version, was = json.loads(core.specification(ROOT / source, "--version")), None
    if version["upgrade"]:
        was = compiled(known[version["upgrade"]["from"]], known).hints
    program, places = upgrade.lower(version, was)
    library = {name: SimpleNamespace(creation=compiled(known[name], known).creation) for name in codegen.children(program)}
    return codegen.compile(program, codegen.Options(packing=False), places=places, library=library)


def prices(source, known):
    hints = compiled(source, known).hints
    rows = {m["signature"]: m["gas"]["max"] for m in hints["methods"]}
    return rows | ({"receive()": hints["receive"]["gas"]["max"]} if hints.get("receive") else {})


def name(source):
    return json.loads(core.specification(ROOT / source, "--version"))["host"]["name"]


def compare(source, now, before):
    """The methods that got dearer or differ from the stored ones, and those that got cheaper."""
    if before is None:
        return [f"{source} is not stored yet"], []
    worse, better = [f"{source}: {m} is {word}" for word, rows in (("not stored yet", now.keys() - before.keys()), ("gone", before.keys() - now.keys()))
                     for m in sorted(rows)], []
    for m in sorted(now.keys() & before.keys()):
        new, old = now[m], before[m]
        text = f"{source}: {m} needs {new} gas, before {old}" + (f", {100 * (new / old - 1):+.1f} %" if new and old else "")
        if old is not None and (new is None or new > NOTED * old):
            worse.append(text)
        elif new is not None and (old is None or old > NOTED * new):
            better.append(text)
    return worse, better


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("sources", nargs="*", help="sources of milestones, all unless given")
    parser.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 2))
    parser.add_argument("--write", action="store_true", help="store the numbers of this run")
    args = parser.parse_args(argv)
    every = milestones()
    if unknown := set(args.sources) - {*every}:
        parser.error(f"no milestone has {', '.join(sorted(unknown))}")
    chosen, stored = args.sources or every, json.loads(STORE.read_text()) if STORE.exists() else {}
    with ProcessPoolExecutor(args.jobs) as pool:
        known = dict(zip(pool.map(name, every), every))
        now = dict(zip(chosen, pool.map(prices, chosen, [known] * len(chosen))))
    if args.write:
        rows = {k: v for k, v in sorted((stored | now).items()) if k in every}
        STORE.write_text(json.dumps(rows, indent=1) + "\n")
        print(f"{len(now)} sources stored, {sum(map(len, now.values()))} methods")
        return 0
    rows = [compare(source, now[source], stored.get(source)) for source in chosen]
    faults = [line for worse, _ in rows for line in worse]
    if not args.sources:
        faults += [f"{source} is stored, but no milestone has it" for source in sorted(stored.keys() - {*every})]
    for line in (x for _, better in rows for x in better):
        print("cheaper:", line)
    for line in faults:
        print("DEARER:", line)
    print(f"{len(chosen)} sources, {sum(map(len, now.values()))} methods, {len(faults)} faults")
    return bool(faults)


if __name__ == "__main__":
    sys.exit(main())
