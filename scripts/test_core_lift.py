#!/usr/bin/env python3
"""The drafts that the lifter makes of the contracts in tests/compiled, against the stored list of what it cannot say yet.

    test_core_lift.py [FILTER]      some builds of each contract, one to two minutes
    test_core_lift.py --all         every build, --jobs 14 for a large machine
    test_core_lift.py --all --write stores the list again

tests/compiled/drafts.json has the gaps of each build. A complete draft has none. All complete drafts of a contract from the
same source are the same text for all versions and optimisations, except for what the compiler itself adds. This compares the
builds with each other and not with the behaviour of the code: scripts/core_compare.py does that."""
import argparse
import collections
import hashlib
import json
import re
import sys
import tempfile
from multiprocessing import Pool
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT/"scripts")]
import core  # noqa: E402
from backend.lift import draft, families, files, walk  # noqa: E402

FOLDER = ROOT/"tests/compiled"
STORED = FOLDER/"drafts.json"
SOME = ("solc-0.4.24-legacy-200", "solc-0.7.6-legacy-off", "solc-0.8.13-ir-200", "solc-0.8.36-legacy-200", "vyper-0.3.10-legacy-gas", "vyper-0.4.3-venom-gas")


def short(text):
    """A gap without the numbers that differ between builds."""
    text = re.sub(r"0x[0-9a-f]+|\b\d+\b", "#", text.replace("// TODO ", ""))
    return re.sub(r"\(.*", "(…)", text)[:80].strip()


def gaps(folder):
    """What is missing in the draft of a build, and the draft."""
    build, out, first = json.loads((folder/"build.json").read_text()), set(), None
    try:
        try:
            first = walk.Walk(files.image(folder/"creation.hex"), creation=True).run(None)
        except walk.Lost as e:
            out.add(f"constructor: {short(e.why)}")
        lifted, trees, tables, way = files.lift(files.image(folder/"runtime.hex"), build, first=first)
        out |= {f"problem: {short(p['why'])}" for p in lifted["problems"]}
        text = draft.draft(build, trees, tables, way, first, lifted)
    except (LookupError, TypeError, ValueError, ArithmeticError, AttributeError, RecursionError, walk.Lost, core.Rejected) as e:
        return sorted(out | {f"failed: {type(e).__name__}"}), ""
    out |= {short(line.strip().partition("// TODO ")[2]) for line in text.split("\n") if "// TODO " in line}
    with tempfile.TemporaryDirectory() as d:
        path = Path(d)/"Draft.hence"
        path.write_text(text)
        try:
            core.specification(path)
        except core.Rejected as e:
            out.add("rejected: " + short(re.sub(r"^line \d+: ", "", e.open[0]["goal"])))
    return sorted(out), text


def rest():
    """What several ways have in common stands once behind them, and each way gets to it exactly once, also if they left different things behind."""
    Block, x, y = walk.Block, ("calldataload", 4), ("calldataload", 36)
    end = Block(9, [("store", 9, 1, 7)], ("stop",))
    inner = Block(3, [], ("if", y, Block(4, [("store", 4, 0, 5)], ("join", end)), Block(5, [], ("join", end))))
    tree = Block(1, [], ("if", x, inner, Block(6, [], ("join", end))))
    inputs = [{"name": n, "type": "uint256"} for n in ("a", "b")]
    build = {"contract": "Ways", "abi": [{"type": "function", "name": "f", "inputs": inputs, "outputs": [], "stateMutability": "nonpayable"}]}
    tables = [{"name": n, "type": "uint256", "offset": i, "shift": 0, "bits": 256, "root": 0, "steps": (), "keys": ()} for i, n in enumerate(("first", "second"))]
    text = draft.draft(build, {"f(uint256,uint256)": tree}, tables, None)
    got = [line.strip() for line in text.partition("external f(")[2].splitlines()[1:-2]]
    want = ["if a != 0 {", "if b != 0 {", "first = 5", "}", "}", "second = 7"]
    return [] if got == want else [f"ways with a common rest: {got} instead of {want}"]


def structs():
    """The ABI has a struct as `tuple` with its fields apart. A signature needs the fields, and they lie one behind the other."""
    pair = {"name": "p", "type": "tuple", "components": [{"name": "who", "type": "address"}, {"name": "n", "type": "uint256"}]}
    deep = {"name": "q", "type": "tuple[]", "components": [{"name": "x", "type": "bool"}, pair]}
    m = {"type": "function", "name": "f", "inputs": [pair, {"name": "z", "type": "uint256"}], "outputs": []}
    got = families.spelt(m), families.spelt({"name": "g", "inputs": [deep]}), draft.Draft({"abi": []}, [], None).arguments(m)[0]
    want = "f((address,uint256),uint256)", "g((bool,(address,uint256))[])", {4: ("p_who", "address"), 36: ("p_n", "uint256"), 68: ("z", "uint256")}
    return [] if got == want else [f"structs: {got}"]


def shared():
    """`x = a != 0 ? b : 7; require(x < 10)`. With 7 the end of the test is known, so the code of that way has no test. The common
    test has to be about x, since b can be anything there."""
    code = bytes.fromhex("600435" "600d57" "6007" "601456" "0000" "5b" "602435" "601456" "5b" "600a8110" "602057" "5f5ffd" "00" "5b" "5f5500")
    tree = walk.Walk(code).run(0x12345678)
    inputs = [{"name": n, "type": "uint256"} for n in ("a", "b")]
    build = {"contract": "Choice", "abi": [{"type": "function", "name": "f", "inputs": inputs, "outputs": [], "stateMutability": "payable"}]}
    tables = [{"name": "first", "type": "uint256", "offset": 0, "shift": 0, "bits": 256, "root": 0, "steps": (), "keys": ()}]
    text = draft.draft(build, {"f(uint256,uint256)": tree}, tables, None)
    got = [line.strip() for line in text.partition("external payable f(")[2].splitlines()[1:-2]]
    want = ["let x1 = if a != 0 then b else 7", "require x1 < 10", "first = x1"]
    return [] if got == want else [f"a test that only one way makes: {got} instead of {want}"]


def behind():
    """`x = a != 0 ? b : 0; r = t.g(); require(x != r+1)`. Without x the test is about r alone, so it is a choice between two tests, and
    both need the answer. Its line has to stand behind the call."""
    code = bytes.fromhex("600435600a575f6011565b6024356011565b63e2179b8e5f5260205f6004601c6044355afa602b575f5ffd5b60203d106040575f5160010181146040575f55005b5f5ffd")
    tree = walk.Walk(code).run(0x12345678)
    inputs = [{"name": n, "type": t} for n, t in (("a", "uint256"), ("b", "uint256"), ("t", "address"))]
    view = {"type": "function", "name": "g", "inputs": [], "outputs": [{"name": "", "type": "uint256"}], "stateMutability": "view"}
    build = {"contract": "Late", "abi": [{"type": "function", "name": "f", "inputs": inputs, "outputs": [], "stateMutability": "payable"}, view]}
    tables = [{"name": "first", "type": "uint256", "offset": 0, "shift": 0, "bits": 256, "root": 0, "steps": (), "keys": ()}]
    text = draft.draft(build, {"f(uint256,uint256,address)": tree}, tables, None)
    got = [line.strip() for line in text.partition("external payable f(")[2].splitlines()[1:-2]]
    call = next((i for i, x in enumerate(got) if x.startswith("let answer1 = call t.g()")), len(got))
    return [] if call < len(got) and all("answer1" not in x for x in got[:call]) and "TODO" not in text else [f"a choice that needs an answer: {got}"]


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("filter", nargs="?", default="")
    p.add_argument("--all", action="store_true")
    p.add_argument("--write", action="store_true")
    p.add_argument("--jobs", type=int, default=1)
    a = p.parse_args()
    folders = [f.parent for f in sorted(FOLDER.glob("*/*/build.json")) if a.filter in str(f.parent) and (a.all or f.parent.name in SOME)]
    if not folders:
        sys.exit("no build has this name")
    with Pool(a.jobs) as pool:
        found = pool.map(gaps, folders, chunksize=2)
    stored = json.loads(STORED.read_text()) if STORED.is_file() else {}
    now, texts, wrong = {}, collections.defaultdict(set), rest() + structs() + shared() + behind()
    for f, (missing, text) in zip(folders, found):
        name = f"{f.parent.name}/{f.name}"
        now[name] = missing
        if not missing:
            source = json.loads((f/"build.json").read_text())["sources"]["0"]
            texts[f.parent.name, source].add(hashlib.sha256(text.encode()).hexdigest())
        if stored.get(name) != missing and not a.write:
            wrong.append(f"{name}: now {missing}, stored {stored.get(name)}")
    for contract in sorted({f.parent.name for f in folders}):
        mine = [m for n, m in now.items() if n.startswith(contract+"/")]
        print(f"{contract}: {sum(not m for m in mine)} of {len(mine)} drafts complete, different texts:",
              ", ".join(f"{s.partition('/')[0]} {len(t)}" for (c, s), t in sorted(texts.items()) if c == contract) or "none")
    print(f"{sum(not m for m in now.values())} of {len(now)} complete")
    if a.write:
        rows = {n: m for n, m in sorted((stored | now).items())}
        STORED.write_text("{\n" + ",\n".join(f" {json.dumps(n)}: {json.dumps(m, ensure_ascii=False)}" for n, m in rows.items()) + "\n}\n")
    for w in wrong:
        print(w)
    sys.exit(bool(wrong))


if __name__ == "__main__":
    main()
