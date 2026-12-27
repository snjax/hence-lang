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
from backend.core.evm import selector  # noqa: E402
from backend.lift import draft, families, files, term, texts, walk  # noqa: E402
from backend.lift.declared import constants, declared, sources  # noqa: E402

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
    texts = sources(folder, build)
    build |= {"declared": declared(texts), "constants": constants(texts)}
    try:
        try:
            first = files.constructor(files.image(folder/"creation.hex"), build)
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


def live():
    lines = ["let x1 = count", "if busy {", "  let answer1 = call a.read()", "  emit Read(answer1)",
             "} else {", "  let answer1 = call b.read()", "  let x2 = answer1", "}",
             "let (answer2_1, answer2_2) = call c.pair()", "return answer2_2"]
    want = ["if busy {", "  let answer1 = call a.read()", "  emit Read(answer1)", "} else {",
            "  let _ = call b.read()", "}", "let (_, answer2_2) = call c.pair()", "return answer2_2"]
    got = draft.live_lines(lines)
    return [] if got == want else [f"unused bindings: {got} instead of {want}"]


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


def reads(build):
    """How the compiler of a build reads arguments that are not properly encoded. The lifter finds it in the bytes, without the version."""
    name, version, *_ = build.split("-")
    minor = int(version.split(".")[1])
    if name == "solc":
        return "short wide" if minor < 5 else "wide" if minor < 8 else ""
    return "short" if minor < 3 else "short constructor"


def mixed():
    """Methods that do not agree about short calldata have no common word, so the draft says so."""
    Block, short = walk.Block, ("lt", ("calldatasize",), 36)
    good, bad = Block(2, [], ("stop",)), Block(3, [], ("revert", ()))
    asks = Block(1, [], ("if", ("or", ("callvalue",), short), bad, good))
    build = {"abi": [{"type": "function", "name": n, "inputs": [{"name": "a", "type": "uint256"}], "outputs": []} for n in "fgh"]}
    one, two, wrong = {"f(uint256)": asks}, {"g(uint256)": good}, []
    # a method that always fails says nothing, and one that asks for the length on one of its ways only has no word either
    some = {"h(uint256)": Block(6, [], ("if", ("load", 1, 0), good, asks))}
    for trees, want in ((one, ""), (two, "short"), ({**one, **two}, "short"), ({"h(uint256)": bad}, ""), (some, ""), ({**some, **two}, "short")):
        word, more = draft.reading(build, trees)
        if word != want or bool(more) != (len(trees) == 2 or trees is some):
            wrong.append(f"reading {sorted(trees)}: {word!r} and {more}")
    # `require token.transfer(a, b)`: one kind of code takes every answer but 0 for true, the other one refuses all but 0 and 1
    answer, args = ("replyword", 1, 0), (selector("transfer(address,uint256)").to_bytes(4, "big"), ("caller",), 1)
    call = ("call", 1, ("call", 1), 77, 0, args, ("gas", 1))
    loose = Block(4, [call], ("if", answer, good, bad))
    strict = Block(4, [call], ("if", ("lt", 1, answer), bad, Block(5, [], ("if", answer, good, bad))))
    for tree, want in ((loose, "wide answers"), (strict, "")):
        if (got := draft.reading({"abi": []}, {"f()": tree})[0]) != want:
            wrong.append(f"reading an answer: {got!r} instead of {want!r}")
    return wrong


def structs():
    """The ABI has a struct as `tuple` with its fields apart. A signature needs the fields, and they lie one behind the other."""
    pair = {"name": "p", "type": "tuple", "components": [{"name": "who", "type": "address"}, {"name": "n", "type": "uint256"}]}
    deep = {"name": "q", "type": "tuple[]", "components": [{"name": "x", "type": "bool"}, pair]}
    m = {"type": "function", "name": "f", "inputs": [pair, {"name": "z", "type": "uint256"}], "outputs": []}
    got = families.spelt(m), families.spelt({"name": "g", "inputs": [deep]}), draft.Draft({"abi": []}, [], None).arguments(m)[0]
    want = "f((address,uint256),uint256)", "g((bool,(address,uint256))[])", {4: ("p_who", "address"), 36: ("p_n", "uint256"), 68: ("z", "uint256")}
    return [] if got == want else [f"structs: {got}"]


def assembled(text):
    """Hexadecimal bytes, where `A:` is a jump target and `@A` pushes its place."""
    words, at, size = text.split(), {}, 0
    for w in words:
        at |= {w[:-1]: size} if w[-1] == ":" else {}
        size += 1 if w[-1] == ":" else 2 if w[0] == "@" else len(w)//2
    return bytes.fromhex("".join("5b" if w[-1] == ":" else f"60{at[w[1:]]:02x}" if w[0] == "@" else w for w in words))


def identity():
    """A gas hint for a copy through address 4 must cover the same account cost as symEcho."""
    bad = []
    for size in (0, 1, 32, 33):
        for opcode, value in (("f1", "6000"), ("fa", "")):
            # Six or five PUSH1 instructions, GAS, CALL or STATICCALL, POP, STOP.
            code = bytes.fromhex(f"60{size:02x}600060{size:02x}6000{value}60045a{opcode}5000")
            expected = 3*(6 if value else 5) + 2 + 2600 + 15 + 3*((size+31)//32) + 2 + files.memory(size)
            got = files.price(walk.Walk(code).run(data=False))
            if got != expected:
                bad.append(f"copy {size} bytes via {opcode}: gas {got}, expected {expected}")
    return bad


def fallback():
    """Comparing the effects of empty, short and unknown calls also catches changes of storage."""
    bad = []
    for code, want in (("36 @long 57 60015f5500 long: 60015f5500", True),
                       ("60033611 @long 57 60015f5500 long: 60015f5500", True),
                       ("36 @long 57 60015f5500 long: 60025f5500", False),
                       ("36 @long 57 00 long: 5f5ffd", False),
                       ("60043610 @short 57 00 short: 36 @bad 57 00 bad: 60015f5500", False)):
        w = walk.Walk(assembled(code))
        gas = files.idle(w, set(), w.run(data=False))
        if gas.get("any", False) != want or gas["others"] < gas["idle"]:
            bad.append(f"receive any() for {code}: {gas}, expected {want}")
    return bad


def shared():
    """`x = a != 0 ? b : 7; require(x < 10)`. With 7 the end of the test is known, so the code of that way has no test. The common
    test has to be about x, since b can be anything there."""
    code = assembled("600435 @A 57 6007 @M 56 A: 602435 M: 600a 81 10 @B 57 5f5ffd B: 5f 55 00")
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
    code = assembled("600435 @A 57 5f @M 56 A: 602435 M: 63e2179b8e 5f 52 6020 5f 6004 601c 604435 5a fa @B 57 5f5ffd "
                     "B: 6020 3d 10 @C 57 5f 51 6001 01 81 14 @C 57 5f 55 00 C: 5f5ffd")
    tree = walk.Walk(code).run(0x12345678)
    inputs = [{"name": n, "type": t} for n, t in (("a", "uint256"), ("b", "uint256"), ("t", "address"))]
    view = {"type": "function", "name": "g", "inputs": [], "outputs": [{"name": "", "type": "uint256"}], "stateMutability": "view"}
    build = {"contract": "Late", "abi": [{"type": "function", "name": "f", "inputs": inputs, "outputs": [], "stateMutability": "payable"}, view]}
    tables = [{"name": "first", "type": "uint256", "offset": 0, "shift": 0, "bits": 256, "root": 0, "steps": (), "keys": ()}]
    text = draft.draft(build, {"f(uint256,uint256,address)": tree}, tables, None)
    got = [line.strip() for line in text.partition("external payable f(")[2].splitlines()[1:-2]]
    call = next((i for i, x in enumerate(got) if x.startswith("let answer1 = call t.g()")), len(got))
    return [] if call < len(got) and all("answer1" not in x for x in got[:call]) and "TODO" not in text else [f"a choice that needs an answer: {got}"]


def filled():
    """The code of an account has the values of its immutables. Without them it is what the compiler has written."""
    wrong, tried = [], set()
    for f in sorted((FOLDER/"Owned").glob("*/build.json")):
        build, runtime, creation = json.loads(f.read_text()), *(files.image(f.parent/f"{x}.hex") for x in ("runtime", "creation"))
        code, behind = bytearray(runtime), 0
        for x in families.fixed(build).values():
            for start, size in x["places"]:
                code[start:start+size] = b"\x5b"*size
            behind = max(behind, x["behind"]+x["size"] if x["behind"] is not None else 0)
        code += b"\x5b"*behind
        if code != runtime:
            tried.add(build["compiler"]["name"])
        if files.compiled(bytes(code), creation, build) != runtime:
            wrong.append(f"{f.parent.name}: the immutables")
    return wrong or [f"immutables only of {sorted(tried)}"]*(len(tried) != 2)


def named():
    """Two methods call the contract that their argument names, each another method of it. Every type that the draft uses is declared."""
    def ask(selector):
        return walk.Walk(assembled(f"63{selector} 5f 52 5f 5f 6004 601c 5f 600435 5a f1 @A 57 5f5ffd A: 00")).run(0x12345678)
    one = {"type": "function", "outputs": [], "stateMutability": "nonpayable"}
    build = {"contract": "Named", "abi": [{**one, "name": n, "inputs": [{"name": "to", "type": "address"}]} for n in ("f", "g")],
             "interfaces": {"Other": [{**one, "name": n, "inputs": []} for n in ("ping", "pong")]}}
    text = draft.draft(build, {"f(address)": ask("5c36b186"), "g(address)": ask("bc9748a1")}, [], None)
    used, there = set(re.findall(r"\bto: (\w+)", text)), set(re.findall(r"endpoint (\w+) using", text))
    return [] if len(used) == 2 and used == there else [f"types of arguments {sorted(used)}, declared {sorted(there)}"]


def folded():
    """An optimiser has computed the slot of has[MINTER][who] for the key MINTER itself. The checker gets its input, the words in
    the order of the hash, else it reads outside the layout."""
    place = FOLDER/"Roles/solc-0.8.19-legacy-200"
    import compiled_score
    import subprocess
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        source = compiled_score.specification(json.loads((place/"build.json").read_text()))
        (tmp/source.name).write_text(compiled_score.decoded(source.read_text(), place.name))
        for command in (["lift", place, "-o", tmp/"work"], ["link", tmp/"work", tmp/source.name, "-o", tmp/"package"]):
            said = subprocess.run([sys.executable, "-B", "-m", "backend.lift", *map(str, command)], cwd=ROOT, text=True, capture_output=True)
            if said.returncode:
                return [f"Roles with a computed hash: {said.stderr.strip()[-300:]}"]
        hashes = json.loads((tmp/"work/lift.json").read_text())["folded"]
        named = json.loads((tmp/"package/hints.json").read_text())["layout"].get("named", [])
    want = [{"words": words} for _, *words in hashes]
    right = all(int(h, 16) == families.hash_words(*(int(w, 16) for w in words)) for h, *words in hashes)
    return [] if hashes and named == want and right else [f"Roles with a computed hash: folded {hashes}, named {named}"]


def spelt():
    """Compilers ask in several ways whether a sum or a product is a word. The draft has one, and only if the code computes the sum."""
    op, top = term.op, term.MAX
    a, b = ("calldataload", 4), ("calldataload", 36)
    d = draft.Draft({"abi": []}, [], "key-slot")
    p = draft.Path(d, {4: ("a", "uint256"), 36: ("b", "uint256")})
    wrong = []
    d.sums = {op("add", a, 5), op("add", a, 1)}
    p.positive.add(a)
    for c, truth, want in ((op("lt", op("add", a, 5), 5), False, "a + 5 < 2^256"), (op("lt", a, top-4), True, "a + 5 < 2^256"), (op("lt", top-5, a), False, "a + 5 < 2^256"),
                           (op("eq", a, top), False, "a + 1 < 2^256"), (op("add", a, 1), True, "a + 1 < 2^256"), (op("eq", b, top), False, "b != (2^256 - 1)"),
                           (op("lt", op("div", top, a), b), False, "a * b < 2^256")):
        if (got := p.test(c, truth)) != want:
            wrong.append(f"{term.show(c)} is written as {got}")
    # `if (d == 0) return 0; c = d * 10; require(c / d == 10)` with d = a - b: behind both ways the product is a word.
    d_, one, two = op("sub", a, b), p.copy(), p.copy()
    one.learn(d_, False)
    two.learn(d_, True)
    two.learn(op("eq", op("div", op("mul", d_, 10), d_), 10), True)
    for q, want in ((two, "((a - b) * 10)"), (p.merged([one, two]), "((a - b) * 10)"), (p, "((a - b) * 10 % 2^256)")):
        q.exact.add(d_)
        if (got := q.value(op("mul", d_, 10))) not in (want, want.replace("(a - b) * 10", "10 * a - 10 * b")):
            wrong.append(f"10 * a - 10 * b is written as {got} instead of {want}")
    return wrong


def apart():
    """`if (x == y) {}  return x-y == 0 ? 2 : 1`. Behind the first test both ways are in the same state, but what they know decides the
    second one. So they must not go on in the same block."""
    code = bytes.fromhex("600435602435818114600c575b0315601b5760015f5260205ff3005b60025f5260205ff3")
    one, other = (b for b in walk.Walk(code).run(0x12345678).end if isinstance(b, walk.Block))
    got = [sorted({b.end[1][0][-1] for b in walk.nodes(x) if b.end[0] == "return"}) for x in (one, other)]
    return [] if got == [[2], [1]] else [f"a fact that decides a test behind a common place: {got} instead of [[2], [1]]"]


def asked():
    """`require(first >= a); t.g(); first -= a` without a test of the subtraction. An ordinary call lets others change `first`, also if the
    ABI calls g a view, as solc 0.4 does it. Then the subtraction can wrap around. A static call leaves the first test true.
    And f writes, so it is no view, whatever its ABI says."""
    out = []
    for value, way, line, head in (("5f", "f1", "first = ((2^256 + first - a) % 2^256)", "  g(): uint256"), ("", "fa", "first -= a", "  view g(): uint256")):
        code = assembled(f"34 15 @P 57 5f5ffd P: 600435 5f54 10 15 @A 57 5f5ffd A: 63e2179b8e 5f 52 6020 5f 6004 601c {value} 602435 5a {way} @B 57 5f5ffd "
                         "B: 6020 3d 10 15 @C 57 5f5ffd C: 600435 5f54 03 5f 55 00")
        tree = walk.Walk(code).run(0x12345678)
        inputs = [{"name": n, "type": t} for n, t in (("a", "uint256"), ("t", "address"))]
        view = {"type": "function", "name": "g", "inputs": [], "outputs": [{"name": "", "type": "uint256"}], "stateMutability": "view"}
        build = {"contract": "Late", "abi": [{"type": "function", "name": "f", "inputs": inputs, "outputs": [], "stateMutability": "view"}, view]}
        tables = [{"name": "first", "type": "uint256", "offset": 0, "shift": 0, "bits": 256, "root": 0, "steps": (), "keys": ()}]
        lifted = {"methods": [{"signature": "f(uint256,address)", "selector": "0x12345678"}], "problems": []}
        got = draft.draft(build, {"f(uint256,address)": tree}, tables, None, lifted=lifted).splitlines()
        out += [f"a call with {way}: no line `{x.strip()}` in {got}" for x in (4*" "+line, head, "  external f(a: uint256, t: T) {") if x not in got]
    return out


def ordered():
    """Two names of one place, where the first one needs the second: y = a != 0 ? of[q] + 1 : of[q], and of[q] was read behind
    `of[p] -= x` with x = a < b ? a : b."""
    word = lambda i: ("calldataload", 4+32*i)
    cell = lambda i: ("hash", term.op("and", word(i), (1 << 160)-1), 1)
    a, b, x, y = word(0), word(1), ("left", 9), ("left", 8)
    one, two = ("load", 1, cell(2)), ("load", 2, cell(3))
    tree = walk.Block(0)
    tree.steps = [("read", 1, one), ("store", 2, cell(2), term.op("sub", one, x)), ("read", 3, two), ("meet",),
                  ("let", 8, ("either", a, term.op("add", two, 1), two), ""), ("let", 9, ("either", term.op("lt", a, b), a, b), ""), ("store", 4, 0, y)]
    tree.end = ("stop",)
    inputs = [{"name": n, "type": t} for n, t in (("a", "uint256"), ("b", "uint256"), ("p", "address"), ("q", "address"))]
    build = {"contract": "Fee", "abi": [{"type": "function", "name": "f", "inputs": inputs, "outputs": [], "stateMutability": "payable"}]}
    tables = [{"name": "last", "type": "uint256", "offset": 0, "shift": 0, "bits": 256, "root": 0, "steps": (), "keys": ()},
              {"name": "of", "type": "uint256", "offset": 0, "shift": 0, "bits": 256, "root": 1, "steps": (("map", "key-slot"),), "keys": ("address",)}]
    text = draft.draft(build, {"f(uint256,uint256,address,address)": tree}, tables, None)
    got = [line.strip() for line in text.partition("external payable f(")[2].splitlines()[1:-2]]
    return [] if "TODO" not in text and got[0].endswith("= if a < b then a else b") and "last = " in got[-1]+got[-2] else [f"a name that needs a later one: {got}"]


def closed():
    """A creation code with its arguments at the end, as it stands on the chain. The code copies everything from there on, however long
    that is, and the first word is 7 all the same."""
    code = bytes.fromhex("6010380380" "60105f39" "5f515f55" "5f5ff3" f"{7:064x}")
    try:
        got = [x[2:] for b in walk.nodes(walk.Walk(code, creation=True).run(None)) for x in b.steps if x[0] == "store"]
    except walk.Lost as e:
        got = e.why
    return [] if got == [(0, 7)] else [f"arguments that belong to the creation code: {got} instead of [(0, 7)]"]


def lengths():
    """What texts.py says about words of the storage and about pieces of the memory. A text that is cut, that has something behind it, or
    whose length is that of another one is no argument."""
    wrong = []
    for apart in (False, True):
        for n in (0, 1, 5, 31, 32, 33, 64):
            c = texts.Case({4: ("a", "string"), 36: ("b", "string")}, {"a": n, "b": 40}, {}, apart, None)
            parts = {i: ("calldataload", 100+32*i) for i in range(texts.words(n))}
            first = n if apart else 2*n+1 if n > 31 else 0 if n == 0 else ("or", 2*n, ("calldataload", 100))
            rest = parts if apart or n > 31 else {}
            name = f"text of {n} bytes, {'Vyper' if apart else 'Solidity'}"
            if (got := c.stored(first, rest)) != ("args", "a"):
                wrong.append(f"{name}: {got}")
            if n > 32 and (got := c.stored(first, {0: rest[0]})) is not None:
                wrong.append(f"{name} without its last word: {got}")
            if n > 1 and not isinstance(first, tuple) and (got := c.stored(first-(1 if apart else 2), rest)) is not None:
                wrong.append(f"{name}, cut by one byte: {got}")
            if (got := c.text([("calldata", 100, n)])) != ("args", "a") or n and c.text([("calldata", 100, n), b"\0"]) is not None:
                wrong.append(f"{name} in the memory: {got}")
            answer = lambda size: [b"\0"*31+b"\x20", n.to_bytes(32, "big"), ("calldata", 100, size)]
            if (got := c.coded(answer(32*texts.words(n)), [0])) != [("args", "a")]:
                wrong.append(f"{name} in an answer: {got}")
            if n % 32 and (got := c.coded(answer(n), [0])) is not None:
                wrong.append(f"{name} in an answer without the zeros behind it: {got}")
    wrong += [f"the longest text of {want}: {got}" for want in (0, 31, 32, 64, 1000, None) if (got := texts.limit(lambda n: want is not None and n > want)) != want]
    # Two texts with limits of their own, and an old text that its field can hold.
    some = list(texts.cases({4: ("a", "string"), 36: ("b", "string")}, {"a": 64, "b": 32}, {"b": (7, 32)}, True, None))
    seen = [(c.places["a"][1], c.places["b"][1], c.kept["b"]) for c in some]
    if any(a == b or a > 64 or b > 32 or k > 32 for a, b, k in seen) or not {63, 64} <= {a for a, _, _ in seen} or not {31, 32} <= {b for _, b, _ in seen} \
            or not {0, 32} <= {k for _, _, k in seen}:
        wrong.append(f"the lengths of two texts: {seen}")
    # A text behind a hash, as in Vyper up to 0.2.12: the length and two words.
    head = {"root": 6, "steps": (("hash", 1),), "offset": 0}
    parts = {"root": 6, "steps": (("hash", 1), ("field", 1), ("row", 1, 2)), "offset": 0}
    got = [(families.keys(term.add(("hash", 6), i), head), families.keys(term.add(("hash", 6), i), parts)) for i in range(4)]
    if got != [((), None), (None, (0,)), (None, (1,)), (None, None)]:
        wrong.append(f"the places of a text behind a hash: {got}")
    slot = "hash", ("caller",), 0
    wrong += [f"{a} and {b} are {'' if walk.related(a, b) else 'not '}related" for a, b, want in (
        (slot, ("hash", 4), False), (slot, ("hash", ("caller",), 1), False), (slot, ("hash", ("address",), 0), True), (slot, 7, False),
        (slot, ("calldataload", 4), True), (("hash", ("hash", ("caller",), 0)), ("hash", 4), True)) if walk.related(a, b) != want]
    return wrong


def little():
    """The most gas that a payment names. solc writes `2300 * iszero(value)`, since the EVM adds 2300 by itself if ether goes along, and Vyper 0."""
    op, value = term.op, ("calldataload", 4)
    want = {2300: 2300, op("mul", 2300, op("iszero", value)): 2300, op("mul", op("iszero", op("iszero", value)), 2300): 2300, 0: 0,
            op("add", 5, op("mul", 10, op("lt", value, 7))): 15}
    wrong = [f"most gas of {term.show(x) if isinstance(x, tuple) else x}: {term.most(x)} instead of {n}" for x, n in want.items() if term.most(x) != n]
    for x in (value, op("sub", 0, op("iszero", value)), op("add", 2300, value)):
        if term.most(x) < 2**255:
            wrong.append(f"{term.show(x)} seems to be at most {term.most(x)}")
    return wrong


def rounds():
    """A loop that copies a constant text of 40 bytes. It writes to the place 160, and the code also has a function that goes back to 160. That is no
    other loop, so `link` names it as one with a known number of rounds."""
    folder = FOLDER/"Named/solc-0.8.36-legacy-200"
    build = json.loads((folder/"build.json").read_text())
    first = files.constructor(files.image(folder/"creation.hex"), build)
    lifted, *_ = files.lift(files.image(folder/"runtime.hex"), build, first=first)
    return [] if lifted["counted"] == [250] and not lifted["heads"] else [f"rounds of a constant text: {lifted['counted']} and {lifted['heads']}"]


def housed():
    """The places of texts of Solidity: up to 31 bytes one slot, and for longer ones also the words behind the hash of the slot."""
    def table(name, offset, steps=()):
        return {"name": name, "type": "string", "root": 3, "offset": offset, "shift": 0, "bits": 256, "steps": list(steps), "keys": ["address"]*len(steps), "shown": []}
    of = {"map": "key-slot"}
    lifted = {"tables": [table("short", 0), table("long", 1), table("Item.note", 2, [of])]}
    spec = {"methods": [], "tables": [{"name": n, "keys": k, "value": ["text", most]} for n, k, most in (
        ("short", [], 31), ("long", [], 40), ("Item.note", [["word", 160]], 32))]}
    layout, places = files.entries(lifted, spec, {})
    want = [{"scalar": [3, 4]}, {"root": 3, "steps": [of], "fields": 3},
            {"root": 4, "steps": [{"list": 1, "size": 2}], "fields": 1}, {"root": 3, "steps": [of, {"field": 2}, {"list": 1, "size": 1}], "fields": 1}]
    parts = {n: (p["entry"], p["field"], p["part"]) for n, p in places.items()}
    if layout["entries"] != want or parts != {"short": (0, 0, "head"), "long": (0, 1, "head"), "long.words": (2, 0, "long"),
                                              "Item.note": (1, 2, "head"), "Item.note.words": (3, 0, "long")}:
        return [f"places of texts: {layout['entries']} and {parts}"]
    core.ways(layout, places)       # and the checker can read them
    return []


def exchange():
    """The Uniswap V1 exchange, from Vyper of 2018. The price has both reserves in its divisor, and contracts that are called with
    ether accept it."""
    here = ROOT/"experiment/uniswap/upstream"
    code = lambda path: bytes.fromhex(path.read_text().strip().removeprefix("0x"))
    abi = [m | {"stateMutability": "view" if m.get("constant") else "payable" if m.get("payable") else "nonpayable"} for m in
           json.loads((here/"uniswap_exchange.json").read_text()) if m["name"] != "__default__"]
    names = [f"{m['name']}({','.join(i['type'] for i in m['inputs'])})" for m in abi if m["type"] == "function"]
    find = {"name": "getExchange", "type": "function", "inputs": [{"name": "token", "type": "address"}], "outputs": [{"name": "", "type": "address"}], "stateMutability": "view"}
    build = {"contract": "Exchange", "compiler": {"name": "vyper", "version": "0.1.0b4"}, "abi": abi, "methods": {s: f"{selector(s):08x}" for s in names},
             "interfaces": {"Factory": [find]}}
    first = walk.Walk(code(here/"exchange.txt"), creation=True).run(None)
    lifted, trees, tables, way = files.lift(code(here.parent/"original.hex"), build, first=first)
    text = draft.draft(build, trees, tables, way, first, lifted)
    wrong = [f"exchange: {x}" for x in lifted["problems"]]
    price = "(3 * 2^256 + 1000 * self.balance - 3 * paid) % 2^256"
    method = text.partition("external payable ethToTokenSwapInput(")[2].partition("\n  }\n")[0]
    if f" / ({price}))" not in method:
        wrong.append("exchange: the price is not divided by both reserves")
    with tempfile.TemporaryDirectory() as d:
        path = Path(d)/"Exchange.hence"
        path.write_text(text)
        try:
            core.specification(path)
        except core.Rejected as e:
            wrong.append(f"exchange: the draft is refused, {e.open[0]['goal']}")
    return wrong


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
    now, texts, wrong = {}, collections.defaultdict(set), live() + rest() + mixed() + structs() + identity() + fallback() + shared() + behind() + named() + filled() + folded() + spelt() + apart() + closed() + lengths() + little() + rounds() + housed() + asked() + ordered() + exchange()
    for f, (missing, text) in zip(folders, found):
        name = f"{f.parent.name}/{f.name}"
        now[name] = missing
        if not missing:
            source = json.loads((f/"build.json").read_text())["sources"]["0"]
            body, word = re.sub(r"^  decodes (.*)\n", "", text, flags=re.M), re.search(r"^  decodes (.*)$", text, re.M)
            texts[f.parent.name, source].add(hashlib.sha256(body.encode()).hexdigest())
            if f.parent.name in ("Counter", "Late", "Owned", "Token"):       # they have narrow arguments, and two of them a constructor with some
                want = reads(f.name) if f.parent.name in ("Owned", "Token") else reads(f.name).replace("short constructor", "")
                if (word[1] if word else "") != want:
                    wrong.append(f"{name}: decodes {word[1] if word else 'nothing'}, but the compiler {want or 'nothing'}")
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
