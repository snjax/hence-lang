"""Prove code that exists already: read what it does, and join it with a specification.

    python3 -m backend.lift lift INPUT -o WORK          INPUT has runtime.hex, creation.hex and build.json, see tests/compiled
    python3 -m backend.lift show INPUT [METHOD]         the paths of each method, for people
    python3 -m backend.lift draft INPUT                 a first specification
    python3 -m backend.lift link WORK SOURCE -o PACKAGE

`link` writes the five files that `hence verify SOURCE PACKAGE` reads. WORK/link.json says what it cannot find itself: which
table of the code a table of the specification is, and what loops keep if that is not found (`loops.py`).

`--proxy FOLDER` says that the contract is a proxy, with its runtime.hex and creation.hex in FOLDER, and that WORK is the code behind it.
A field of the specification that the code does not have is then the one where the proxy has the address.
"""
import argparse
import json
import sys
from pathlib import Path
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
from . import draft, files, loops, walk
from .declared import constants, declared, sources


def main():
    ap = argparse.ArgumentParser(prog="python3 -m backend.lift", description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="what", required=True)
    for name in ("lift", "show", "draft", "link"):
        p = sub.add_parser(name)
        p.add_argument("folder", type=Path)
        if name == "link":
            p.add_argument("source", type=Path)
            p.add_argument("--proxy", type=Path)
        else:
            p.add_argument("--behind", action="store_true", help="the code stands behind a proxy, so its constructor says nothing about the storage")
        if name == "show":
            p.add_argument("method", nargs="?", default="")
        elif name != "draft":
            p.add_argument("-o", "--output", type=Path, required=True)
    a = ap.parse_args()
    if a.what == "link":
        import core
        lifted = json.loads((a.folder/"lift.json").read_text())
        if a.proxy and lifted.get("still"):
            sys.exit("Behind a proxy the storage is not what the constructor of this code has written. Read it again with `lift --behind`")
        link = json.loads(p.read_text()) if (p := a.folder/"link.json").is_file() else {}
        runtime, creation = files.image(a.folder/"runtime.hex"), files.image((a.proxy or a.folder)/"creation.hex")
        proxy = files.image(a.proxy/"runtime.hex") if a.proxy else None
        spec = json.loads(core.specification(a.source.resolve()))
        found = loops.look(a.folder, spec)
        link |= {k: link.get(k, [])+found[k] for k in ("cuts", "loops", "counted")} | {"gas": found["gas"] | link.get("gas", {})}
        # an outer loop stands before the ones inside, as in the heads of the lifter
        place = {pc: i for i, pc in reversed(list(enumerate(h["pc"] for h in lifted["heads"])))}
        place = {c["id"]: place.get(c["pc"], len(place)) for c in link["cuts"]}
        link["cuts"].sort(key=lambda c: place[c["id"]])
        link["loops"].sort(key=lambda x: place.get(x["cut"], len(place)))
        for x in found["missing"]:
            print(f"  {x['method']}, the loop at pc {x['pc']}: {x['why']}", file=sys.stderr)
        try:
            hints = files.hints(lifted, spec, link, runtime, creation, proxy)
        except files.Unlinked as e:
            sys.exit(str(e))
        # A loop that no call gets to, such as the one for long texts if the text is short, needs no invariant.
        while (pc := core.endless(SimpleNamespace(runtime=runtime, hints=hints))) in lifted["unreached"]:
            hints["counted"].append(pc)
        a.output.mkdir(parents=True, exist_ok=True)
        (a.output/"source.hence").write_text(core.joined(a.source))
        (a.output/"abi.json").write_text(core.interface(a.source))
        (a.output/"creation.hex").write_text(f"0x{creation.hex()}\n")
        (a.output/"runtime.hex").write_text(f"0x{(proxy or runtime).hex()}\n")
        if proxy:
            (a.output/"implementation.hex").write_text(f"0x{runtime.hex()}\n")
        (a.output/"hints.json").write_text(json.dumps(hints, indent=1)+"\n")
        return
    build = json.loads(p.read_text()) if (p := a.folder/"build.json").is_file() else {}
    texts = sources(a.folder, build)
    build.setdefault("declared", declared(texts))
    build.setdefault("constants", constants(texts))
    runtime = files.image(a.folder/"runtime.hex")
    if (a.folder/"creation.hex").is_file():
        runtime = files.compiled(runtime, files.image(a.folder/"creation.hex"), build)
    # The constructor of code behind a proxy has written its own storage and not that of the proxy.
    first, unread = None, None
    if (a.folder/"creation.hex").is_file() and not a.behind:
        try:
            first = walk.Walk(files.image(a.folder/"creation.hex"), creation=True).run(None)
        except walk.Lost as e:
            unread = {"method": "constructor", "pc": e.pc, "why": e.why}
    lifted, trees, tables, way = files.lift(runtime, build, first=first)
    if unread:
        lifted["problems"].append(unread)
    if a.what == "show":
        for signature, tree in trees.items():
            if signature.startswith(a.method):
                print(f"{signature}\n{walk.outline(tree, 1)}\n")
    elif a.what == "draft":
        print(draft.draft(build, trees, tables, way, first, lifted), end="")
    else:
        a.output.mkdir(parents=True, exist_ok=True)
        lifted["decodes"], mixed = draft.reading(build, trees, first)
        for x in mixed:
            print(f"  the code {x}", file=sys.stderr)
        (a.output/"lift.json").write_text(json.dumps(lifted, indent=1)+"\n")
        (a.output/"runtime.hex").write_text(f"0x{runtime.hex()}\n")
        if (a.folder/"creation.hex").is_file():
            (a.output/"creation.hex").write_text((a.folder/"creation.hex").read_text())
        print(f"{len(lifted['methods'])} methods, {len(lifted['tables'])} tables, {len(lifted['heads'])} loops, {len(lifted['problems'])} problems")
    for p in lifted["problems"]:
        print(f"  {p['method']}, pc {p['pc']}: {p['why']}", file=sys.stderr)


main()
