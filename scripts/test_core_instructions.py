"""Signed and modular arithmetic, EXP and MSTORE8 in a certificate: the true results pass, the usual wrong ones do not.

    python3 -B scripts/test_core_instructions.py [NAME] [--jobs N]

A contract written by hand computes each value from constants and returns all of them. Its specification states the true
results and has to verify. For each value a second specification states the result of a common mistake: division that
rounds down instead of towards zero, a remainder with the sign of the divisor, a sum that wraps before the remainder, a
shift that forgets the sign, a byte taken from the wrong end. Each of these has to be refused. So the certificate holds
only if the model of the EVM computes these instructions as Cancun does, whatever the engine does with them.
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

WORD = 2**256
CODES = dict(STOP=0, ADD=1, SDIV=5, MOD=6, SMOD=7, ADDMOD=8, EXP=0xa, SIGNEXTEND=0xb, LT=0x10, EQ=0x14, ISZERO=0x15, SHR=0x1c, SAR=0x1d,
             CALLVALUE=0x34, CALLDATALOAD=0x35, CALLDATASIZE=0x36, MLOAD=0x51, MSTORE=0x52, MSTORE8=0x53, JUMPI=0x57,
             RETURN=0xf3, REVERT=0xfd)

# Each value: the code that leaves it on the stack, its true value, and the value of a mistake.
VALUES = {
    "SDIV rounds towards zero": (f"2 {WORD - 7} SDIV", WORD - 3, WORD - 4),
    "SMOD has the sign of the dividend": (f"2 {WORD - 7} SMOD", WORD - 1, 1),
    "the least number divided by -1 is itself": (f"{WORD - 1} {2**255} SDIV", 2**255, 0),
    "SAR rounds down": (f"{WORD - 7} 1 SAR", WORD - 4, WORD - 3),
    "SAR by more than 255 leaves the sign": (f"{WORD - 7} 300 SAR", WORD - 1, 0),
    "ADDMOD does not wrap the sum": (f"7 2 {WORD - 1} ADDMOD", (WORD + 1) % 7, 1),
    "SIGNEXTEND fills with the sign": ("255 0 SIGNEXTEND", WORD - 1, 255),
    "SIGNEXTEND keeps only the low bytes": ("383 0 SIGNEXTEND", 127, 383),
    "SIGNEXTEND beyond the word leaves it": (f"{WORD - 7} 40 SIGNEXTEND", WORD - 7, WORD - 1),
    "EXP is taken modulo 2^256": ("256 2 EXP", 0, WORD - 1),
    "MSTORE8 writes the lowest byte": ("4660 512 MSTORE8 512 MLOAD", 0x34 << 248, 0x12 << 248),
}
SIGNATURE = "values()"

# A remainder is below its divisor only if the divisor is not zero. Each case: code that returns `x % y < y` for the
# arguments x and y, the specification that it always returns 1, and whether that has to verify.
REST = "36 CALLDATALOAD 36 CALLDATALOAD 4 CALLDATALOAD MOD LT 0 MSTORE 32 0 RETURN"
REMAINDERS = {
    "a remainder by a divisor that is not zero is below it": (f"36 CALLDATALOAD ISZERO @fail JUMPI {REST}", "require y > 0\n    ", True),
    "a remainder by a divisor that may be zero is below it": (REST, "", False),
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


def runtime(rest=None):
    signature, size = ("rest(uint256,uint256)", 68) if rest else (SIGNATURE, 4)
    selector = int.from_bytes(keccak(signature.encode())[:4])
    body = REMAINDERS[rest][0] if rest else (" ".join(f"{code} {32 * k} MSTORE" for k, (code, _, _) in enumerate(VALUES.values()))
                                             + f" {32 * len(VALUES)} 0 RETURN")
    return assembled(f"CALLVALUE @fail JUMPI {size} CALLDATASIZE LT @fail JUMPI 0 CALLDATALOAD 224 SHR {selector} EQ @run JUMPI "
                     f":fail 0 0 REVERT :run {body}")


def source(wrong=None):
    """The specification, with the value of a mistake in place of one true value."""
    if wrong in REMAINDERS:
        return (f"contract Store {{\n  constructor() payable {{}}\n\n  external view rest(x: uint256, y: uint256): uint256 {{\n"
                f"    {REMAINDERS[wrong][1]}return 1\n  }}\n}}\n")
    said = [str(bad if name == wrong else true) for name, (_, true, bad) in VALUES.items()]
    kinds = ", ".join("uint256" for _ in VALUES)
    return (f"contract Store {{\n  constructor() payable {{}}\n\n  external view values(): ({kinds}) =\n"
            f"    ({', '.join(said)})\n}}\n")


def package(folder, wrong=None):
    rest = wrong if wrong in REMAINDERS else None
    code = runtime(rest)
    start = b"\x61" + len(code).to_bytes(2) + b"\x80\x60\x0a\x3d\x39\x3d\xf3"     # PUSH2 n DUP1 PUSH1 10 RETURNDATASIZE CODECOPY RETURNDATASIZE RETURN
    creation = start + code
    folder.mkdir(parents=True)
    text = folder / "Store.hence"
    text.write_text(source(wrong))

    def about(b):
        return {"size": len(b), "sha256": hashlib.sha256(b).hexdigest()}
    hints = {"format": "hence-core-hints/1", "name": "Store", "runtime": about(code),
             "creation": about(creation) | {"runtimeOffset": len(start), "argsOffset": len(creation)},
             "layout": {"entries": [], "tagBytes": 32, "fieldBits": 0}, "places": {},
             "methods": [{"name": "rest", "signature": "rest(uint256,uint256)", "gas": {"max": 90_000}} if rest else
                         {"name": "values", "signature": SIGNATURE, "gas": {"max": 90_000}}],
             "idle": 1000, "cuts": [], "loops": [], "functions": [], "calls": [], "lines": []}
    out = folder / "package"
    out.mkdir()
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
    todo = [None, *(name for name in [*VALUES, *REMAINDERS] if args.name in name)]
    with TemporaryDirectory(prefix="hence-instructions-") as tmp, ThreadPoolExecutor(args.jobs) as pool:
        def one(k):
            wrong = todo[k]
            reason, row = said(*package(Path(tmp) / str(k), wrong))
            right = reason is None if wrong is None or REMAINDERS.get(wrong, (0, 0, False))[2] else reason == "condition"
            print(f"{'ok   ' if right else 'WRONG'} {wrong or 'all true values'}: {reason or 'verified'} {row[:150]}", flush=True)
            return right
        rows = list(pool.map(one, range(len(todo))))
    print(f"{len(rows)} packages, {rows.count(False)} wrong")
    return rows.count(False) > 0


if __name__ == "__main__":
    sys.exit(main())
