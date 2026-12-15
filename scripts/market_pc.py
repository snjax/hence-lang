"""Preview or apply Market layout references before relocating an existing runtime.

Run on the *old* checked image and its Lean sources, then rebuild the edited
modules. Only opt into --continuation NAME for files where that jump label
denotes the last return address in literal stack tails.
"""
import argparse
from collections import defaultdict
import difflib
import json
from pathlib import Path
import re
import sys

import lake_build
from segments import ROOT, boundaries, read_code

MARKET = ROOT / "FormalEVM/Market"
IMPORT = b"import FormalEVM.Market.Layout\n"


def layout(root=ROOT):
    labels = json.loads((root / "backend/market.json").read_text())
    code = read_code(root / "backend/market.runtime.hex")
    lean = root / "FormalEVM/Market"
    entries = re.findall(r"^def «([^»]+)» : Nat := ([0-9]+)$",
                         (lean / "Layout.lean").read_text(), re.M)
    if len(entries) != len(labels) or {k: int(pc) for k, pc in entries} != labels:
        raise ValueError("Layout.lean disagrees with market.json")
    image = re.search(r"^def code : EVM.Bytes := \[([\d,\s]+)\]",
                      (lean / "Code.lean").read_text(), re.M)
    if not image or bytes(map(int, image[1].split(","))) != code:
        raise ValueError("Code.lean disagrees with market.runtime.hex")
    return labels, code


def references(labels, code, continuations=()):
    """An ambiguous or absent label cannot anchor a block or a jump."""
    pcs = list(boundaries(code))
    if pcs.pop() != len(code) or not set(labels.values()).issubset(pcs):
        raise ValueError("invalid Market instruction boundaries")
    names = defaultdict(list)
    for name, pc in labels.items():
        names[pc].append(name)
    result = {}
    anchor = None
    for pc in pcs:
        if pc in names or code[pc] == 0x5b:
            anchor = pc if len(names[pc]) == 1 else None
        if anchor is not None:
            name = names[anchor][0]
            ref = "Layout." + (name if name.isidentifier() else f"«{name}»")
            result["pc", pc] = ref if pc == anchor else f"({ref} + {pc - anchor})"
            if code[pc] == 0x5b:
                result["jump", pc] = ref
        if code[pc] in (0x00, 0x56, 0x57, 0xf3, 0xfd, 0xfe, 0xff):
            anchor = None
    for name in continuations:
        pc = labels.get(name)
        if ("jump", pc) not in result:
            raise ValueError(f"expected unique JUMPDEST for continuation {name!r}")
        result["tail", pc] = result["jump", pc]
    return result


def candidates(path, env):
    proc = lake_build.read(["lean", "--run", "scripts/MarketPC.lean", path],
                           cwd=ROOT, env=env, text=True, capture_output=True)
    if proc.returncode:
        raise ValueError(f"{path}: {proc.stderr or proc.stdout}")
    return proc.stdout.splitlines()


def rewrite(source, rows, refs):
    # Lean's offsets count UTF-8 bytes. Multiple macro expansions may refer to
    # the same original literal. Require agreement before making any edit.
    sites = defaultdict(set)
    for row in rows:
        kind, start, number = row.split()
        pos = int(start)
        if source[pos:pos + len(number)] != number.encode():
            raise ValueError("source changed during elaboration")
        sites[pos].add((kind, int(number)))
    edited = source
    for pos in sorted(sites, reverse=True):
        if len(sites[pos]) == 1:
            kind, n = next(iter(sites[pos]))
            if ref := refs.get((kind, n)):
                edited = edited[:pos] + ref.encode() + edited[pos + len(str(n)):]
    if edited != source and IMPORT.rstrip() not in source.splitlines():
        edited = IMPORT + edited
    return edited


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sources", nargs="+", type=Path)
    parser.add_argument("--write", action="store_true", help="apply the displayed diff")
    parser.add_argument("--continuation", action="append", default=[], metavar="NAME")
    args = parser.parse_args()
    refs = references(*layout(), args.continuation)
    env = lake_build.lean_environment(ROOT)
    changes = {}
    for source in args.sources:
        path = source.resolve()
        if path.suffix != ".lean" or not path.is_relative_to(MARKET):
            parser.error(f"expected a Market Lean proof source: {path}")
        old = path.read_bytes()
        if old.startswith(b"-- Generated"):
            parser.error(f"cannot edit generated file {path}")
        new = rewrite(old, candidates(path, env), refs)
        if new != old:
            changes[path] = old, new
            sys.stdout.writelines(difflib.unified_diff(
                old.decode().splitlines(True), new.decode().splitlines(True),
                fromfile=str(source), tofile=str(source)))
    if args.write:
        if any(path.read_bytes() != old for path, (old, _) in changes.items()):
            parser.error("sources changed during elaboration")
        for path, (_, new) in changes.items():
            path.write_bytes(new)


if __name__ == "__main__":
    try:
        main()
    except ValueError as exc:
        sys.exit(str(exc))
