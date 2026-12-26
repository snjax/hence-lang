#!/usr/bin/env python3
"""Code that copies its memory with a call of address 4: honest code passes, and every usual mistake is refused.

    python3 -B scripts/test_core_echo.py [NAME] [--jobs N]

The machine itself answers a call of address 4 with what it was sent, for 15 gas and 3 for each word. Vyper up to 0.3.10 copies
memory so, and often throws the flag away. No specification mentions such a call. The contracts here are written by hand: one
returns its two arguments, the other stores its argument, and each value goes through address 4 on the way. Code that copies the
wrong bytes, or that somebody else could answer, has to be refused. So have specifications that say something else than the code.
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

CODES = dict(STOP=0, LT=0x10, EQ=0x14, ISZERO=0x15, SHR=0x1c, CALLVALUE=0x34, CALLDATALOAD=0x35, CALLDATASIZE=0x36, RETURNDATASIZE=0x3d,
             RETURNDATACOPY=0x3e, POP=0x50, MLOAD=0x51, MSTORE=0x52, SLOAD=0x54, SSTORE=0x55, JUMPI=0x57, GAS=0x5a, SWAP1=0x90,
             CALL=0xf1, RETURN=0xf3, DELEGATECALL=0xf4, STATICCALL=0xfa, REVERT=0xfd)
PAIR = """contract Pair {{
  constructor() payable {{}}

  external view pair(n: uint256, m: uint256): (uint256, uint256) = ({})
}}
"""
KEEP = """contract Keep {{
  state last: uint256

  constructor() payable {{}}

  external put(n: uint256) {{
    last = {}
  }}
}}
"""
# The arguments stand at 128 and 160. The method returns the two words from 256 on.
TAKE, GIVE = "4 CALLDATALOAD 128 MSTORE 36 CALLDATALOAD 160 MSTORE ", " 64 256 RETURN"
STORE = "4 CALLDATALOAD 128 MSTORE {} 256 MLOAD 0 SSTORE STOP"
FOUND, REFUSED = "condition", "unsupported"
CASES = {
    # name: contract, what the specification says, the code, why it is refused
    "a static call, the flag is thrown away": (PAIR, "n, m", TAKE + "64 256 64 128 4 GAS STATICCALL POP" + GIVE, None),
    "a call, the flag is thrown away": (PAIR, "n, m", TAKE + "64 256 64 128 0 4 GAS CALL POP" + GIVE, None),
    "the flag is tested": (PAIR, "n, m", TAKE + "64 256 64 128 4 GAS STATICCALL ISZERO @fail JUMPI" + GIVE, None),
    "a wrong answer that no call can get, because then the gas is gone": (
        PAIR, "n, m", TAKE + "64 256 64 128 4 GAS STATICCALL ISZERO @wrong JUMPI" + GIVE + " :wrong 64 0 RETURN", None),
    "asks for less than it sends": (PAIR, "n, m", TAKE + "160 MLOAD 288 MSTORE 32 256 64 128 4 GAS STATICCALL POP" + GIVE, None),
    "both ranges overlap": (PAIR, "n, m", TAKE + "64 160 64 128 4 GAS STATICCALL POP 64 160 RETURN", None),
    "the flag is 1": (PAIR, "n, 1", TAKE + "64 256 64 128 4 GAS STATICCALL 288 MSTORE" + GIVE, None),
    "the flag is not 0": (PAIR, "n, 0", TAKE + "64 256 64 128 4 GAS STATICCALL ISZERO 288 MSTORE" + GIVE, None),
    "the stored value": (KEEP, "n", STORE.format("32 256 32 128 0 4 GAS CALL POP"), None),

    # Honest, but the proof does not know the size of the answer yet.
    "the size of the answer": (PAIR, "n, 64", TAKE + "64 256 64 128 4 GAS STATICCALL POP RETURNDATASIZE 288 MSTORE" + GIVE, FOUND),

    "the last byte is not asked for": (PAIR, "n, m", TAKE + "63 256 64 128 4 GAS STATICCALL POP" + GIVE, FOUND),
    "copies from the wrong place": (PAIR, "n, m", TAKE + "64 256 64 160 4 GAS STATICCALL POP" + GIVE, FOUND),
    "sends nothing": (PAIR, "n, m", TAKE + "0 256 0 128 4 GAS STATICCALL POP" + GIVE, FOUND),
    "the specification exchanges the values": (PAIR, "m, n", TAKE + "64 256 64 128 4 GAS STATICCALL POP" + GIVE, FOUND),
    "the specification says that the call failed": (PAIR, "n, 1", TAKE + "64 256 64 128 4 GAS STATICCALL ISZERO 288 MSTORE" + GIVE, FOUND),
    "the specification has another size": (PAIR, "n, 32", TAKE + "64 256 64 128 4 GAS STATICCALL POP RETURNDATASIZE 288 MSTORE" + GIVE, FOUND),
    "another word is stored": (KEEP, "n", STORE.format("32 256 32 96 0 4 GAS CALL POP"), FOUND),
    "another address": (PAIR, "n, m", TAKE + "64 256 64 128 3 GAS STATICCALL POP" + GIVE, FOUND),
    "the address of the caller": (PAIR, "n, m", TAKE + "64 256 64 128 4 CALLDATALOAD GAS STATICCALL POP" + GIVE, FOUND),
    "sends ether": (KEEP, "n", STORE.format("32 256 32 128 1 4 GAS CALL POP"), FOUND),
    "in the frame of the caller": (PAIR, "n, m", TAKE + "64 256 64 128 4 GAS DELEGATECALL POP" + GIVE, REFUSED),
    # With 10 gas the call fails, and the code goes on with memory that nobody has filled.
    "too little gas for the copy": (PAIR, "n, m", TAKE + "64 256 64 128 4 10 STATICCALL POP" + GIVE, REFUSED),
    "asks for more than it sends": (PAIR, "n, m", TAKE + "96 256 64 128 4 GAS STATICCALL POP" + GIVE, REFUSED),
    # An instruction for 1 gas may still run after the gas of the copy was gone. The proof does not cover that.
    "a label behind the call": (PAIR, "n, m", TAKE + "64 256 64 128 4 GAS STATICCALL :here POP" + GIVE, REFUSED),
}


def assembled(text):
    """`:x` is a label, `@x` pushes its place, a number is pushed, the rest are instructions."""
    words, at, pc = text.split(), {}, 0
    for w in words:
        if w[0] == ":":
            at[w[1:]] = pc
        pc += 3 if w[0] == "@" else 1 if w[0] == ":" or w in CODES else len(push(int(w, 0)))
    return b"".join(b"\x5b" if w[0] == ":" else b"\x61" + at[w[1:]].to_bytes(2) if w[0] == "@" else bytes([CODES[w]]) if w in CODES
                    else push(int(w, 0)) for w in words)


def package(folder, contract, says, body):
    name, signature, size = ("Pair", "pair(uint256,uint256)", 68) if contract is PAIR else ("Keep", "put(uint256)", 36)
    selector = int.from_bytes(keccak(signature.encode())[:4])
    code = assembled(f"CALLVALUE @fail JUMPI {size} CALLDATASIZE LT @fail JUMPI 0 CALLDATALOAD 224 SHR {selector} EQ @run JUMPI "
                     f":fail 0 0 REVERT :run {body}")
    start = b"\x61" + len(code).to_bytes(2) + b"\x80\x60\x0a\x3d\x39\x3d\xf3"     # PUSH2 n DUP1 PUSH1 10 RETURNDATASIZE CODECOPY RETURNDATASIZE RETURN
    creation = start + code
    out = folder / "package"
    out.mkdir(parents=True)
    text = folder / f"{name}.hence"
    text.write_text(contract.format(says))

    def about(b):
        return {"size": len(b), "sha256": hashlib.sha256(b).hexdigest()}
    keep = contract is KEEP
    hints = {"format": "hence-core-hints/1", "name": name, "runtime": about(code),
             "creation": about(creation) | {"runtimeOffset": len(start), "argsOffset": len(creation)},
             "layout": {"entries": [{"scalar": [0]}] if keep else [], "tagBytes": 32, "fieldBits": 0},
             "places": {"last": {"entry": 0, "field": 0, "shift": 0, "bits": 256}} if keep else {},
             "methods": [{"name": signature.split("(")[0], "signature": signature, "gas": {"max": 90_000}}],
             "idle": 1000, "cuts": [], "loops": [], "functions": [], "calls": [], "lines": []}
    (out / "source.hence").write_text(core.joined(text))
    (out / "abi.json").write_text(core.interface(text))
    (out / "creation.hex").write_text(f"0x{creation.hex()}\n")
    (out / "runtime.hex").write_text(f"0x{code.hex()}\n")
    (out / "hints.json").write_text(json.dumps(hints))
    return text, out


def said(text, out):
    try:
        core.verify(text, out, core.BLOCK)
    except core.Rejected as exc:
        row = (exc.open or [{}])[0]
        return exc.reason, f"{row.get('path')}: {' '.join(str(row.get('goal')).split())}"
    return None, ""


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("name", nargs="?", default="")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    core.tactics("compiled")
    if not core.compiled:
        sys.exit("no compiled tactics for this build: python3 -B scripts/core_native.py")
    todo = [name for name in CASES if args.name in name]
    with TemporaryDirectory(prefix="hence-echo-") as tmp, ThreadPoolExecutor(args.jobs) as pool:
        def one(k):
            *case, wanted = CASES[todo[k]]
            reason, row = said(*package(Path(tmp) / str(k), *case))
            print(f"{'ok   ' if reason == wanted else 'WRONG'} {todo[k]}: {reason or 'verified'} {row[:200]}", flush=True)
            return reason == wanted
        rows = list(pool.map(one, range(len(todo))))
    print(f"{len(rows)} packages, {rows.count(False)} wrong")
    return rows.count(False) > 0


if __name__ == "__main__":
    sys.exit(main())
