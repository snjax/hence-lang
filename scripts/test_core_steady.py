"""Words of the storage that never change, such as the name of a token: a small contract written by hand, and the same with a fault.

    python3 -B scripts/test_core_steady.py [--jobs N]

The method that returns the name goes through it byte by byte, as many rounds as the word in the storage says. The constructor clears
what an old name may have left behind, and in a new account there is nothing. So the first loop ends because an invariant fixes the
word, and the second one because the storage of a new account is empty. Without these facts neither of them has a bound.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import core
from backend.core.evm import keccak
from test_core_layouts import CODES, assembled, push

NAME = int.from_bytes(b"Name") << 224 | 2*len(b"Name")      # as Solidity keeps a text of up to 31 bytes


def head(text):
    """Where the label `:round` of TEXT stands once it is assembled: the head of the loop over the name."""
    pc = 0
    for w in text.split():
        if w == ":round":
            return pc
        pc += 3 if w[0] == "@" else 1 if w[0] == ":" or w in CODES else len(push(int(w, 0)))
    raise ValueError("no :round")


def selector(signature):
    return int.from_bytes(keccak(signature.encode())[:4])


RUNTIME = f"""CALLVALUE @fail JUMPI 4 CALLDATASIZE LT @fail JUMPI 0 CALLDATALOAD 224 SHR DUP1 {selector('name()')} EQ @name JUMPI
    {selector('bump()')} EQ @bump JUMPI :fail 0 0 REVERT
    :bump 1 SLOAD 1 ADD DUP1 ISZERO @fail JUMPI 1 SSTORE STOP
    :name 32 0 MSTORE 0 SLOAD DUP1 255 AND 1 SHR 32 MSTORE
    :round 32 MLOAD 128 MLOAD LT ISZERO @done JUMPI
    DUP1 255 128 MLOAD 3 SHL 248 SUB SHL AND 64 MLOAD OR 64 MSTORE 1 128 MLOAD ADD 128 MSTORE @round JUMP
    :done 96 0 RETURN"""
CONSTRUCTOR = f"""CALLVALUE @fail JUMPI 0 SLOAD 255 AND
    :round DUP1 ISZERO @done JUMPI 1 SWAP1 SUB 0 DUP2 100 ADD SSTORE @round JUMP
    :fail 0 0 REVERT :done {NAME} 0 SSTORE"""
SOURCE = f"""contract Named {{
  state word: uint256
  state count: uint256
  invariant word == {NAME}

  constructor() {{ word = {NAME} }}

  external bump() {{
    require count + 1 < 2^256
    count += 1
  }}
  external view name() = "Name"
}}
"""
# What changes in the constructor, the runtime, the source or the places, and why the package is refused: the reason and a part of
# the path and its goal. Path 1000 is the creation, 2 is bump() and 3 is name().
FAULTS = {
    "another name": {"why": ("condition", " 1000."), "constructor": (f"{NAME} 0 SSTORE", f"{NAME ^ 1 << 224} 0 SSTORE")},
    "a longer name": {"why": ("condition", " 1000."), "constructor": (f"{NAME} 0 SSTORE", f"{NAME + 2} 0 SSTORE")},
    "a method changes the name": {"why": ("condition", " 2."), "runtime": ("1 SSTORE STOP", "1 SSTORE 0 0 SSTORE STOP")},
    "a method changes the name after it was read": {"why": ("condition", "view = false"), "runtime": (":name 32 0 MSTORE 0 SLOAD", ":name 32 0 MSTORE 0 SLOAD 0 0 SSTORE")},
    "a read after a write": {"why": ("condition", "view = false"), "runtime": (":name 32 0 MSTORE", ":name 32 0 MSTORE 6 0 SSTORE")},
    "the word beside it": {"why": ("condition", " 3."), "runtime": ("MSTORE 0 SLOAD", "MSTORE 1 SLOAD")},
    "the answer has another name": {"why": ("condition", " 3."), "source": ('= "Name"', '= "Fame"')},
    "no invariant": {"why": ("condition", " 3."), "source": (f"invariant word == {NAME}", "")},
    "an invariant that does not fix the word": {"why": ("condition", " 3."), "source": (f"word == {NAME}\n", f"word >= {NAME}\n")},
    "an invariant about another field": {"why": ("condition", " 1000."), "source": (f"invariant word == {NAME}", f"invariant count == {NAME}")},
    "the fields are exchanged": {"why": ("condition", " 1000."), "places": {"word": 1, "count": 0}},
    "the constructor reads what it has written": {"why": ("layout", "write outside the layout"), "constructor": ("0 SLOAD 255 AND", "CALLER 0 SSTORE 0 SLOAD 255 AND")},
    "the constructor writes behind the name": {"why": ("layout", "write outside the layout"), "constructor": (":done", ":done 1 7 SSTORE")},
}


def package(folder, fault):
    texts = {"constructor": CONSTRUCTOR, "runtime": RUNTIME, "source": SOURCE}
    places = {"word": 0, "count": 1} | fault.get("places", {})
    for part, change in fault.items():
        if part in texts:
            assert texts[part].count(change[0]) == 1, f"{part}: {change[0]}"
            texts[part] = texts[part].replace(*change)
    runtime, front = assembled(texts["runtime"]), assembled(texts["constructor"])
    # PUSH2 size DUP1 PUSH2 start PUSH0 CODECOPY PUSH0 RETURN
    start = len(front) + 11
    creation = front + b"\x61" + len(runtime).to_bytes(2) + b"\x80\x61" + start.to_bytes(2) + b"\x5f\x39\x5f\xf3" + runtime
    folder.mkdir()
    source, out = folder / "Named.hence", folder / "package"
    source.write_text(texts["source"])

    def about(b):
        return {"size": len(b), "sha256": hashlib.sha256(b).hexdigest()}
    out.mkdir()
    (out / "source.hence").write_text(core.joined(source))
    (out / "abi.json").write_text(core.interface(source))
    (out / "creation.hex").write_text(f"0x{creation.hex()}\n")
    (out / "runtime.hex").write_text(f"0x{runtime.hex()}\n")
    (out / "hints.json").write_text(json.dumps({
        "format": "hence-core-hints/1", "name": "Named", "runtime": about(runtime),
        "creation": about(creation) | {"runtimeOffset": start, "argsOffset": len(creation)},
        "layout": {"entries": [{"scalar": [0, 1]}], "tagBytes": 32, "fieldBits": 0},
        "places": {k: {"entry": 0, "field": f} for k, f in places.items()},
        "methods": [{"name": n, "signature": f"{n}()", "gas": {"max": 90_000}} for n in ("bump", "name")],
        # The engine follows the loop over the name round by round, as many as the invariant allows.
        "idle": 1000, "cuts": [], "loops": [], "counted": [head(texts["runtime"])], "functions": [], "followed": True, "calls": [], "lines": []}))
    return source, out


def said(source, out):
    try:
        core.verify(source, out, core.BLOCK, first=True)
    except core.Rejected as exc:
        row = (exc.open or [{}])[0]
        return exc.reason, f"{row.get('path')}: {' '.join(str(row.get('goal')).split())}"
    return None, ""


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    failed = 0
    with TemporaryDirectory(prefix="hence-steady-") as root, ThreadPoolExecutor(args.jobs) as pool:
        runs = [(name, fault, pool.submit(lambda i=i, f=fault: said(*package(Path(root) / str(i), f))))
                for i, (name, fault) in enumerate({"as it is": {}, **FAULTS}.items())]
        for name, fault, run in runs:
            reason, goal = run.result()
            ok = reason is None if not fault else reason == fault["why"][0] and fault["why"][1] in f" {goal}"
            failed += not ok
            print(f"{'ok  ' if ok else 'FAIL'} {name}: {'verified' if reason is None else f'{reason}, {goal[:150]}'}"
                  + ("" if ok or not fault else f"; expected {fault['why'][0]} with {fault['why'][1].strip()!r}"), flush=True)
    if failed:
        raise SystemExit(f"{failed} of {len(runs)} failed")


if __name__ == "__main__":
    main()
