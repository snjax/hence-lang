"""Fields that stand in the code: small contracts written by hand, and the same with a fault.

    python3 -B scripts/test_core_engraved.py [NAME] [--jobs N]

Solidity leaves room in the code for its immutable variables, and the constructor fills it. Vyper puts them behind the code. Each
contract has to verify as it is, and each change of its code, its specification or its hints has to be refused for the reason that
stands beside it. None of this code comes from a compiler, so nothing here depends on a version.

The compiler of Hence uses two more forms: a place as narrow as the type of its field, and a table whose places are the entries
of a field with keys, from which a call selects one. A narrow place also stands beside storage in the form of ERC-7201, which
imported code uses.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import core
from backend.core.evm import keccak, push
import test_core_malicious

CODES = test_core_malicious.CODES | dict(CODESIZE=0x38, CODECOPY=0x39, MCOPY=0x5e)

SOURCE = """contract Store {
  state rate: uint256
  state token: address
  state total: uint256

  constructor(first: uint256, who: address) {
    rate = first
    token = who
  }

  external mark() {
    require caller == token
    total = rate
  }
}
"""
TABLE = """contract Store {
  enum Coin { one, two }

  state rate: uint256[Coin]
  state total: uint256

  constructor(first: uint256, second: uint256) {
    rate[one] = first
    rate[two] = second
  }

  external mark(i: Coin) {
    total = rate[i]
  }
}
"""
# SOURCE with a promise about its ether. An account whose code begins with 0xef belongs to somebody, so no field may stand there.
OWING = SOURCE.replace("  constructor", "  invariant total <= self.balance\n\n  constructor").replace(
    "    total = rate", "    require rate <= self.balance\n    total = rate")
# What a compiler appends. Read as instructions it would hand the contract to somebody else, but nothing runs there.
METADATA = bytes.fromhex("fea264697066735822f4f2ff00")


def assembled(text, **numbers):
    """`:x` is a label, `@x` pushes its place, that of the first room for the field x, or a number given by name, `?x` is the room for a field, `?x/n` one of
    n bytes, `!x` and `!x/n` are that room without an instruction in front of it, a number is pushed, the rest are instructions.
    Returns the code, and for each field where its bytes begin and how many there are."""
    def room(w):
        name, _, n = w[1:].partition("/")
        return name, int(n or 32)
    words, at, holes, pc = text.split(), dict(numbers), {}, 0
    for w in words:
        if w[0] == ":":
            at[w[1:]] = pc
        elif w[0] == "?":
            holes.setdefault(room(w)[0], []).append((pc + 1, room(w)[1]))
            at.setdefault(room(w)[0], pc + 1)
        elif w[0] == "!":
            holes.setdefault(room(w)[0], []).append((pc, room(w)[1]))
        pc += 3 if w[0] == "@" else 1 + room(w)[1] if w[0] == "?" else room(w)[1] if w[0] == "!" else 1 if w[0] == ":" or w in CODES else len(push(int(w, 0)))
    at["end"] = pc
    return b"".join(b"\x5b" if w[0] == ":" else b"\x61" + at[w[1:]].to_bytes(2) if w[0] == "@" else bytes([0x5f + room(w)[1]]) + bytes(room(w)[1]) if w[0] == "?" else bytes(room(w)[1]) if w[0] == "!" else
                    bytes([CODES[w]]) if w in CODES else push(int(w, 0)) for w in words), holes


SELECTOR = int.from_bytes(keccak(b"mark()")[:4])
MARK = (f"CALLVALUE @fail JUMPI 4 CALLDATASIZE LT @fail JUMPI 0 CALLDATALOAD 224 SHR {SELECTOR} EQ @run JUMPI "
        ":fail 0 0 REVERT :run CALLER {token} EQ ISZERO @fail JUMPI {rate} 0 SSTORE STOP")
INSIDE = MARK.format(token="?token", rate="?rate")
NARROW = MARK.format(token="?token/20", rate="?rate")
# The table stands behind the code as two PUSH32, so its places are 33 bytes apart.
PICK = (f"CALLVALUE @fail JUMPI 36 CALLDATASIZE LT @fail JUMPI 0 CALLDATALOAD 224 SHR {int.from_bytes(keccak(b'mark(uint256)')[:4])} EQ "
        "@run JUMPI :fail 0 0 REVERT :run 2 4 CALLDATALOAD LT ISZERO @fail JUMPI "
        "32 4 CALLDATALOAD 33 MUL @table ADD 2 ADD 0 CODECOPY 0 MLOAD 0 SSTORE STOP :table ?rate.0 ?rate.1")
# The number stands in one byte, although its type has 32. That is right only for a constructor that refuses larger ones.
SMALL = """contract Store {
  state rate: uint256
  state token: address
  state total: uint256
  invariant rate < 256

  constructor(first: uint256, who: address) {
    require first < 256
    rate = first
    token = who
  }

  external mark() {
    require caller == token
    require rate < 1000
    total = rate
  }
}
"""
ONE_BYTE = MARK.format(token="?token/20", rate="1000 ?rate/1 LT ISZERO @fail JUMPI ?rate/1")
TWICE = MARK.format(token="?token/20", rate="?rate ?rate OR")
# The slot of ERC-7201 for the name hence.store, as `named` in scripts/core.py computes it.
NAMED = int.from_bytes(keccak((int.from_bytes(keccak(b"hence.store")) - 1).to_bytes(32))) >> 8 << 8
APART = NARROW.replace(" 0 SSTORE", f" {NAMED} SSTORE")
BEHIND = MARK.format(token="32 @end 32 ADD 0 CODECOPY 0 MLOAD", rate="32 @end 0 CODECOPY 0 MLOAD")
# Memory: the two arguments, and from byte 64 on the code.
START = ("CALLVALUE @fail JUMPI 64 @args CODESIZE SUB LT @fail JUMPI 64 @args 0 CODECOPY {check} "
         "@size @code 64 CODECOPY {fill} @whole 64 RETURN :fail 0 0 REVERT")


class Case:
    """CODE is the runtime and TAIL what follows it. A fault changes the runtime, the constructor or the source, as a pair of texts, or
    the hints, as a function. ARGS says where the argument for each field is in the memory of the constructor. `rate.1` is the entry of
    `rate` with the key 1."""
    def __init__(self, code, tail, faults, source=SOURCE, method="mark()", args={"rate": 0, "token": 32}, check="32 MLOAD 160 SHR @fail JUMPI",
                 entry={"scalar": [0]}):
        self.code, self.tail, self.faults, self.source, self.method = code, tail, faults, source, method
        self.args, self.check, self.entry = args, check, entry


def places(**change):
    def alter(h):
        for name, how in change.items():
            h["places"][name] = how(h["places"])
    return alter


def moved(name, by):
    return places(**{name: lambda p: {"code": [[at + by, n] for at, n in p[name]["code"]]}})


def keyed(how):
    """Other keys for the places of the table."""
    return places(rate=lambda p: {"code": how([[at, n, k] for at, n, k in sorted(p["rate"]["code"])])})


def swapped(h):
    h["places"].update(rate=h["places"]["token"], token=h["places"]["rate"])


CHANGED = ("source", "total = rate", "total = rate\n    rate = 0")
MORE = ("start", "0 MLOAD", "1 0 MLOAD ADD")
CASES = {
    "inside": Case(INSIDE, METADATA, {
        "the fields change places": swapped,
        "both fields in one place": places(token=lambda p: p["rate"]),
        "a place one byte too far": moved("rate", 1),
        "a place that covers the instruction": moved("rate", -1),
        # core-audit: the first byte decides whether the machine takes the code at all, so no place may begin there.
        "a place at the first byte": places(rate=lambda p: {"code": [[0, 32]]}),
        "a place that nobody fills": places(rate=lambda p: {"code": [*p["rate"]["code"], [3, 32]]}),
        "a place behind the code": places(rate=lambda p: {"code": [*p["rate"]["code"], [4096, 32]]}),
        "a field without a place": lambda h: h["places"].pop("rate"),
        "a field in the storage too": places(rate=lambda p: {"entry": 0, "field": 0, "shift": 0}),
        "half of a word": places(rate=lambda p: {"code": [[at, 16] for at, _ in p["rate"]["code"]]}),
        "the constructor stores one more": MORE,
        "the constructor leaves a place empty": ("start", "0 MLOAD", "0"),
        "the specification changes the field": CHANGED,
        "the code reads the other field": ("code", "?rate 0 SSTORE", "?rate POP ?token 0 SSTORE"),
        # The runtime has zeros where the field stands. A copy of the code that covers the field must not read them: here the
        # method reverts unless the rate is zero, which the specification does not say.
        "a copy of the code that covers a field": ("code", "?rate 0 SSTORE STOP", ":r ?rate 0 SSTORE 32 @r 2 ADD 0 CODECOPY 0 MLOAD @fail JUMPI STOP"),
        "the code before the metadata goes on": ("code", "0 SSTORE STOP", "0 SSTORE"),
        "a call that fails jumps into a place": ("code", ":fail 0 0 REVERT", ":fail @rate JUMP"),
        "the code goes on where another contract runs": ("code", "0 SSTORE STOP", "0 SSTORE @more JUMP :more 0 0 0 0 CALLER GAS DELEGATECALL POP STOP")}),
    "behind": Case(BEHIND, b"", {
        "the fields change places": swapped,
        "a place one word too far": places(token=lambda p: {"behind": 64}),
        "a place one byte too far": places(rate=lambda p: {"behind": 1}),
        "a field without a place": lambda h: h["places"].pop("token"),
        "the constructor stores one more": MORE,
        "a call that fails jumps into a place": ("code", ":fail 0 0 REVERT", ":fail @end JUMP"),
        "the constructor returns the code alone": ("start", "@whole 64 RETURN", "@size 64 RETURN"),
        "the specification changes the field": CHANGED,
        "the code reads the other field": ("code", "32 @end 0 CODECOPY", "32 @end 32 ADD 0 CODECOPY")}),
    "narrow": Case(NARROW, METADATA, {
        "a place that is too wide": places(token=lambda p: {"code": [[at, 32] for at, _ in p["token"]["code"]]}),
        "a place one byte too wide": places(token=lambda p: {"code": [[at, 21] for at, _ in p["token"]["code"]]}),
        "a place without the first byte": places(token=lambda p: {"code": [[at + 1, 19] for at, _ in p["token"]["code"]]}),
        "a place without the last byte": places(token=lambda p: {"code": [[at, 19] for at, _ in p["token"]["code"]]}),
        "a place without bytes": places(token=lambda p: {"code": [[at, 0] for at, _ in p["token"]["code"]]}),
        "the constructor copies the wrong end": ("start", "20 44", "20 32"),
        "the constructor leaves the last byte out": ("start", "20 44", "19 44"),
        "the constructor accepts every word": ("start", "32 MLOAD 160 SHR @fail JUMPI ", ""),
        "the code reads fewer bytes": ("code", "?token/20 EQ", "?token/20 8 SHR EQ"),
        "two fields share bytes": places(rate=lambda p: {"code": [*p["rate"]["code"], [p["token"]["code"][0][0] + 4, 16]]}),
        "two places of a field share bytes": places(rate=lambda p: {"code": [*p["rate"]["code"], [p["rate"]["code"][0][0] + 8, 16]]})}),
    # `total` stands in a slot of ERC-7201, the layout names it by its text: the path of imported code, from a root without steps.
    "narrow beside a named slot": Case(APART, METADATA, {
        "a place one byte too wide": places(token=lambda p: {"code": [[at, 21] for at, _ in p["token"]["code"]]}),
        "the constructor accepts every word": ("start", "32 MLOAD 160 SHR @fail JUMPI ", ""),
        "the code stores in slot 0": ("code", f"{NAMED} SSTORE", "0 SSTORE"),
        "the code stores in the slot before": ("code", f"{NAMED} SSTORE", f"{NAMED - 1} SSTORE"),
        "the layout names another text": lambda h: h["layout"]["entries"][0].update(root={"erc7201": "hence.other"}),
        "the field of the code has the named slot too": places(token=lambda p: {"entry": 0, "field": 0, "shift": 0})},
        entry={"root": {"erc7201": "hence.store"}, "steps": []}),
    "small": Case(ONE_BYTE, METADATA, {
        "the source says nothing about the limit": [("source", "    require first < 256\n", ""), ("source", "  invariant rate < 256\n", "")],
        "the constructor cuts the number": ("start", "0 MLOAD 8 SHR @fail JUMPI ", ""),
        "the constructor cuts the number, and the source allows it": [("start", "0 MLOAD 8 SHR @fail JUMPI ", ""), ("source", "    require first < 256\n", ""), ("source", "  invariant rate < 256\n", "")],
        "the source has a lower limit than the place": ("source", "require rate < 1000", "require rate < 255"),
        "the code has a lower limit than the source": ("code", "1000 ?rate/1 LT", "200 ?rate/1 LT"),
        "the place has two bytes": places(rate=lambda p: {"code": [[at, 2] for at, _ in p["rate"]["code"]]})},
        SMALL, check="32 MLOAD 160 SHR @fail JUMPI 0 MLOAD 8 SHR @fail JUMPI"),
    "twice": Case(TWICE, METADATA, {
        "the second place holds another value": ("start", "0 MLOAD {rate.1} MSTORE", "1 0 MLOAD ADD {rate.1} MSTORE"),
        "the second place stays empty": ("start", "0 MLOAD {rate.1} MSTORE", ""),
        "the second place is not named": places(rate=lambda p: {"code": p["rate"]["code"][:1]}),
        "the second place holds the other field": ("start", "0 MLOAD {rate.1} MSTORE", "32 MLOAD {rate.1} MSTORE")}),
    "table": Case(PICK, METADATA, {
        "the keys change places": keyed(lambda r: [[r[0][0], 32, 1], [r[1][0], 32, 0]]),
        "one key for both places": keyed(lambda r: [[at, n, 0] for at, n, _ in r]),
        "an entry without a place": keyed(lambda r: r[:1]),
        "a key that the table does not have": keyed(lambda r: [r[0], [r[1][0], 32, 2]]),
        "places without keys": keyed(lambda r: [[at, n] for at, n, _ in r]),
        "a key too many": keyed(lambda r: [[at, n, k, 0] for at, n, k in r]),
        "the constructor stores one more": MORE,
        "the constructor takes one argument twice": ("start", "32 MLOAD", "0 MLOAD"),
        "the specification changes an entry": ("source", "total = rate[i]", "total = rate[i]\n    rate[one] = 0"),
        "the code selects the other entry": ("code", "4 CALLDATALOAD 33 MUL", "4 CALLDATALOAD 1 SUB 33 MUL"),
        "the code goes past the table": ("code", ":run 2 4", ":run 3 4"),
        "the code reads between two places": ("code", "@table ADD 2 ADD", "@table ADD 1 ADD")},
        TABLE, "mark(uint256)", {"rate.0": 0, "rate.1": 32}, ""),
    "ether": Case(INSIDE.replace("?rate 0", "?rate DUP1 SELFBALANCE LT @fail JUMPI 0"), METADATA, {
        "a field in the first byte": ("code", "CALLVALUE @fail JUMPI 4", "!rate CALLVALUE @fail JUMPI 4"),
        "a place in the first byte": places(rate=lambda p: {"code": [*p["rate"]["code"], [0, 32]]}),
        "it owes more than it has": ("code", "DUP1 SELFBALANCE LT @fail JUMPI", "DUP1 POP")}, OWING),
}


def package(case, folder, fault=None):
    """Writes the package of a case, with its fault if there is one."""
    texts = {"source": case.source, "code": case.code, "start": START}
    changes = fault if isinstance(fault, list) else [fault] if isinstance(fault, tuple) else []
    for where, old, new in changes:
        if where != "start":
            assert old in texts[where], f"no {old} in the {where}"
            texts[where] = texts[where].replace(old, new)
    code, holes = assembled(texts["code"])
    runtime = code + case.tail
    if holes:
        at, starts, whole = {}, holes, len(runtime)
        for name, ks in holes.items():
            field, *keys = name.split(".")
            at.setdefault(field, {"code": []})["code"] += [[k, n, *map(int, keys)] for k, n in ks]
    else:
        at = {"rate": {"behind": 0}, "token": {"behind": 32}}
        starts, whole = {"rate": [(len(runtime), 32)], "token": [(len(runtime) + 32, 32)]}, len(runtime) + 64
    fill = " ".join(f"{arg} MLOAD {64 + k} MSTORE" if n == 32 else f"{n} {arg + 32 - n} {64 + k} MCOPY"
                    for name, arg in case.args.items() for k, n in starts.get(name, ()))
    start = texts["start"].format(fill=fill, check=case.check)
    for change in changes:
        if change[0] != "start":
            continue
        # `{rate.1}` is where the constructor builds the second place of this field.
        for name, ks in starts.items():
            for i, (k, _) in enumerate(ks):
                change = tuple(x.replace(f"{{{name}.{i}}}", str(64 + k)) for x in change)
        assert change[1] in start, f"no {change[1]} in the constructor"
        start = start.replace(*change[1:], 1)
    size = len(assembled(start, args=0, code=0, size=0, whole=0)[0])
    first, _ = assembled(start, args=size + len(runtime), code=size, size=len(runtime), whole=whole)
    creation = first + runtime
    folder.mkdir(parents=True)
    source = folder / "Store.hence"
    source.write_text(texts["source"])

    def about(b):
        return {"size": len(b), "sha256": hashlib.sha256(b).hexdigest()}
    hints = {"format": "hence-core-hints/1", "name": "Store", "runtime": about(runtime),
             "creation": about(creation) | {"runtimeOffset": size, "argsOffset": len(creation)},
             "layout": {"entries": [case.entry], "tagBytes": 32, "fieldBits": 0}, "places": {"total": {"entry": 0, "field": 0, "shift": 0}, **at},
             "methods": [{"name": "mark", "signature": case.method, "gas": {"max": 90_000}}],
             "idle": 1000, "cuts": [], "loops": [], "functions": [], "calls": [], "lines": []}
    if callable(fault):
        fault(hints)
    out = folder / "package"
    out.mkdir()
    (out / "source.hence").write_text(core.joined(source))
    (out / "abi.json").write_text(core.interface(source))
    (out / "creation.hex").write_text(f"0x{creation.hex()}\n")
    (out / "runtime.hex").write_text(f"0x{runtime.hex()}\n")
    (out / "hints.json").write_text(json.dumps(hints))
    return source, out, sorted((k, name.split(".")[0]) for name, ks in starts.items() for k, _ in ks)


def said(source, out, places):
    """Nothing if the package verifies and the report names the places, otherwise why not."""
    try:
        report = core.verify(source, out, core.BLOCK)
    except core.Rejected as exc:
        row = (exc.open or [{}])[0]
        return exc.reason, f"{row.get('path')}: {' '.join(str(row.get('goal')).split())}"
    except ValueError as exc:
        return "hints", str(exc)
    named = [(x["start"], x["field"]) for x in report["engraved"]["places"]]
    return (None, "") if named == places else ("report", str(named))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("name", nargs="?", default="")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    core.tactics("compiled")
    if not core.compiled:
        sys.exit("no compiled tactics for this build: python3 -B scripts/core_native.py")
    todo = [(name, fault, how) for name, case in CASES.items() if args.name in name for fault, how in [("as it is", None), *case.faults.items()]]
    with TemporaryDirectory(prefix="hence-engraved-") as tmp, ThreadPoolExecutor(args.jobs) as pool:
        def one(k):
            name, fault, how = todo[k]
            reason, row = said(*package(CASES[name], Path(tmp) / str(k), how))
            right = reason is None if how is None else reason in ("condition", "layout", "unsupported", "hints")
            print(f"{'ok   ' if right else 'WRONG'} {name}, {fault}: {reason or 'verified'} {row[:170]}", flush=True)
            return right
        rows = list(pool.map(one, range(len(todo))))
    print(f"{len(rows)} packages, {rows.count(False)} wrong")
    return rows.count(False) > 0 or not rows


if __name__ == "__main__":
    sys.exit(main())
