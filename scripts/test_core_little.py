"""A payment with little gas: the gas that the code names has to be the one that the specification names.

    python3 -B scripts/test_core_little.py [NAME] [--jobs N]

tests/core/little/Payout.hence pays with `send(to, amount) with 2300 gas`, as `transfer` of Solidity does. The theorem
then says that the receiver gets at most 2300 gas and the stipend, and for every other send that the receiver gets all
gas. A contract written by hand makes the CALL with a gas argument of its own, and each pair of code and specification
below has to end as it says. solc names `2300 * iszero(amount)`, since the stipend comes with any ether. A specification
without `with` must not fit code that names little gas, and one with `with` must not fit code that passes all gas or
can name more than the specification.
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

ROOT = Path(__file__).resolve().parents[1]
SOURCE = (ROOT / "tests/core/little/Payout.hence").read_text()
CODES = dict(STOP=0, MUL=2, LT=0x10, EQ=0x14, ISZERO=0x15, SHR=0x1c, CALLVALUE=0x34, CALLDATALOAD=0x35, CALLDATASIZE=0x36,
             JUMPI=0x57, GAS=0x5a, TLOAD=0x5c, TSTORE=0x5d, DUP1=0x80, DUP2=0x81, DUP5=0x84, DUP7=0x86, CALL=0xf1, REVERT=0xfd)
SOLC = "DUP2 ISZERO 2300 MUL"
# What the code passes as gas, what the specification writes behind the send, and whether the pair has to verify.
CASES = {
    "all gas for a send without gas": ("GAS", "", True),
    "the gas of solc for a send with 2300 gas": (SOLC, " with 2300 gas", True),
    "2300 gas for a send with 2300 gas": ("2300", " with 2300 gas", True),
    "no gas for a send with 2300 gas": ("0", " with 2300 gas", True),
    "2300 gas for a send without gas": ("2300", "", False),
    "the gas of solc for a send without gas": (SOLC, "", False),
    "no gas for a send without gas": ("0", "", False),
    "all gas for a send with 2300 gas": ("GAS", " with 2300 gas", False),
    "2301 gas for a send with 2300 gas": ("2301", " with 2300 gas", False),
    "the gas of solc for a send with 2299 gas": (SOLC, " with 2299 gas", False),
    "2300 gas for a send with 0 gas": ("2300", " with 0 gas", False),
}


def selector(signature):
    return int.from_bytes(keccak(signature.encode())[:4])


def assembled(text):
    """`:x` is a label, `@x` pushes its place, a number is pushed, the rest are instructions."""
    words, at, pc = text.split(), {}, 0
    for w in words:
        if w[0] == ":":
            at[w[1:]] = pc
        pc += 3 if w[0] == "@" else 1 if w[0] == ":" or w in CODES else len(push(int(w, 0)))
    return b"".join(b"\x5b" if w[0] == ":" else b"\x61" + at[w[1:]].to_bytes(2) if w[0] == "@" else bytes([CODES[w]]) if w in CODES
                    else push(int(w, 0)) for w in words)


def runtime(gas):
    """The amount to the address in the calldata, with this gas; a failed CALL reverts, as `transfer` does. The transient word
    0 closes the method during the payment, as the compiler does it. GAS comes last, so that it names all gas."""
    return assembled(
        f"CALLVALUE @fail JUMPI 4 CALLDATASIZE LT @fail JUMPI 0 CALLDATALOAD 224 SHR {selector('pay(address,uint256)')} EQ @pay JUMPI "
        f":fail 0 0 REVERT "
        f":pay 68 CALLDATASIZE LT @fail JUMPI 4 CALLDATALOAD DUP1 160 SHR @fail JUMPI 36 CALLDATALOAD "
        f"0 TLOAD @fail JUMPI 1 0 TSTORE 0 0 0 0 DUP5 DUP7 {gas} CALL ISZERO @fail JUMPI 0 0 TSTORE STOP")


def package(folder, gas, written):
    code = runtime(gas)
    start = b"\x61" + len(code).to_bytes(2) + b"\x80\x60\x0a\x3d\x39\x3d\xf3"     # PUSH2 n DUP1 PUSH1 10 RETURNDATASIZE CODECOPY RETURNDATASIZE RETURN
    creation = start + code
    folder.mkdir(parents=True)
    text = folder / "Payout.hence"
    text.write_text(SOURCE.replace(" with 2300 gas", written))

    def about(b):
        return {"size": len(b), "sha256": hashlib.sha256(b).hexdigest()}
    hints = {"format": "hence-core-hints/1", "name": "Payout", "runtime": about(code),
             "creation": about(creation) | {"runtimeOffset": len(start), "argsOffset": len(creation)},
             "layout": {"entries": [], "tagBytes": 32, "fieldBits": 0}, "places": {},
             "methods": [{"name": "pay", "signature": "pay(address,uint256)", "gas": {"max": 60_000}}],
             "idle": 1000, "cuts": [], "loops": [], "functions": [], "lines": [], "lock": {"slot": 0, "windows": []},
             "calls": [{"pc": code.index(bytes([CODES["CALL"], CODES["ISZERO"]])), "kind": "call", "line": 6, "signature": "", "results": []}]}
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
    todo = [name for name in CASES if args.name in name]
    with TemporaryDirectory(prefix="hence-little-") as tmp, ThreadPoolExecutor(args.jobs) as pool:
        def one(k):
            name = todo[k]
            gas, written, fits = CASES[name]
            reason, row = said(*package(Path(tmp) / str(k), gas, written))
            right = reason is None if fits else reason is not None and reason != "broken"
            print(f"{'ok   ' if right else 'WRONG'} {name}: {reason or 'verified'} {row[:150]}", flush=True)
            return right
        rows = list(pool.map(one, range(len(todo))))
    print(f"{len(rows)} packages, {rows.count(False)} wrong")
    return rows.count(False) > 0 or not rows


if __name__ == "__main__":
    sys.exit(main())
