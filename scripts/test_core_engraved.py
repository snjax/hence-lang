"""Fields that stand in the code: small contracts written by hand, and the same with a fault.

    python3 -B scripts/test_core_engraved.py [NAME] [--jobs N]

Solidity leaves room in the code for its immutable variables, and the constructor fills it. Vyper puts them behind the code. Each
contract has to verify as it is, and each change of its code, its specification or its hints has to be refused for the reason that
stands beside it. None of this code comes from a compiler, so nothing here depends on a version.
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

CODES = test_core_malicious.CODES | dict(CODESIZE=0x38, CODECOPY=0x39)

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
# What a compiler appends. Read as instructions it would hand the contract to somebody else, but nothing runs there.
METADATA = bytes.fromhex("fea264697066735822f4f2ff00")


def assembled(text, **numbers):
    """`:x` is a label, `@x` pushes its place or a number given by name, `?x` is the room for a field, a number is pushed, the rest
    are instructions. Returns the code, and for each field where its 32 bytes begin."""
    words, at, holes, pc = text.split(), dict(numbers), {}, 0
    for w in words:
        if w[0] == ":":
            at[w[1:]] = pc
        elif w[0] == "?":
            holes.setdefault(w[1:], []).append(pc + 1)
        pc += 3 if w[0] == "@" else 33 if w[0] == "?" else 1 if w[0] == ":" or w in CODES else len(push(int(w, 0)))
    at["end"] = pc
    return b"".join(b"\x5b" if w[0] == ":" else b"\x61" + at[w[1:]].to_bytes(2) if w[0] == "@" else b"\x7f" + bytes(32) if w[0] == "?" else
                    bytes([CODES[w]]) if w in CODES else push(int(w, 0)) for w in words), holes


SELECTOR = int.from_bytes(keccak(b"mark()")[:4])
MARK = (f"CALLVALUE @fail JUMPI 4 CALLDATASIZE LT @fail JUMPI 0 CALLDATALOAD 224 SHR {SELECTOR} EQ @run JUMPI "
        ":fail 0 0 REVERT :run CALLER {token} EQ ISZERO @fail JUMPI {rate} 0 SSTORE STOP")
INSIDE = MARK.format(token="?token", rate="?rate")
BEHIND = MARK.format(token="32 @end 32 ADD 0 CODECOPY 0 MLOAD", rate="32 @end 0 CODECOPY 0 MLOAD")
# Memory: the two arguments, and from byte 64 on the code.
START = ("CALLVALUE @fail JUMPI 64 @args CODESIZE SUB LT @fail JUMPI 64 @args 0 CODECOPY 32 MLOAD 160 SHR @fail JUMPI "
         "@size @code 64 CODECOPY {fill} @whole 64 RETURN :fail 0 0 REVERT")


class Case:
    """CODE is the runtime and TAIL what follows it. A fault changes the runtime, the constructor or the source, as a pair of texts, or
    the hints, as a function."""
    def __init__(self, code, tail, faults):
        self.code, self.tail, self.faults = code, tail, faults


def places(**change):
    def alter(h):
        for name, how in change.items():
            h["places"][name] = how(h["places"])
    return alter


def moved(name, by):
    return places(**{name: lambda p: {"code": [[at + by, n] for at, n in p[name]["code"]]}})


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
        "the code goes on where another contract runs": ("code", "0 SSTORE STOP", "0 SSTORE @more JUMP :more 0 0 0 0 CALLER GAS DELEGATECALL POP STOP")}),
    "behind": Case(BEHIND, b"", {
        "the fields change places": swapped,
        "a place one word too far": places(token=lambda p: {"behind": 64}),
        "a place one byte too far": places(rate=lambda p: {"behind": 1}),
        "a field without a place": lambda h: h["places"].pop("token"),
        "the constructor stores one more": MORE,
        "the constructor returns the code alone": ("start", "@whole 64 RETURN", "@size 64 RETURN"),
        "the specification changes the field": CHANGED,
        "the code reads the other field": ("code", "32 @end 0 CODECOPY", "32 @end 32 ADD 0 CODECOPY")}),
}


def package(case, folder, fault=None):
    """Writes the package of a case, with its fault if there is one."""
    texts = {"source": SOURCE, "code": case.code, "start": START}
    if isinstance(fault, tuple):
        where, old, new = fault
        if where != "start":
            assert old in texts[where], f"no {old} in the {where}"
            texts[where] = texts[where].replace(old, new)
    code, holes = assembled(texts["code"])
    runtime = code + case.tail
    if holes:
        at = {name: {"code": [[k, 32] for k in ks]} for name, ks in holes.items()}
        starts, whole = {name: ks for name, ks in holes.items()}, len(runtime)
    else:
        at = {"rate": {"behind": 0}, "token": {"behind": 32}}
        starts, whole = {"rate": [len(runtime)], "token": [len(runtime) + 32]}, len(runtime) + 64
    fill = " ".join(f"{arg} MLOAD {64 + k} MSTORE" for name, arg in (("rate", 0), ("token", 32)) for k in starts.get(name, ()))
    start = texts["start"].format(fill=fill)
    if isinstance(fault, tuple) and fault[0] == "start":
        assert fault[1] in start, f"no {fault[1]} in the constructor"
        start = start.replace(*fault[1:], 1)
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
             "layout": {"entries": [{"scalar": [0]}], "tagBytes": 32, "fieldBits": 0}, "places": {"total": {"entry": 0, "field": 0, "shift": 0}, **at},
             "methods": [{"name": "mark", "signature": "mark()", "gas": {"max": 90_000}}],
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
    return source, out, sorted((k, name) for name, ks in starts.items() for k in ks)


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
