#!/usr/bin/env python3
"""Records whose key is read from the storage: packages that verify, and altered code that must not.

    python3 -B scripts/test_core_keys.py

The sources are tests/core/small/Queue.hence and Leader.hence. The type of a stored key bounds it, and
this makes its record a place of the layout. A word from a table without such a bound must not pass for a
key, and neither may the number of another record.

In tests/core/small/Extend.hence one value is asked for and another one can be too large for its type. The
call has to revert exactly then.

In tests/core/small/ListBesideValue.hence a record has a list beside a value, so the two have different keys. An entry
of the list must not be written without its index, nor at the index of another one.

In tests/core/small/ThreeRecords.hence a constructor writes three records, and one long test says that they
are different.

ChosenEntry, Tills and Stand change an entry whose key is a choice of two. The code makes the choice with a jump
or, in the method appoint of Stand, without one. LaterEnd stores the later one of two times.
"""
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "untrusted"))
from core_suite import BEHAVIOR, DRIVER, FAST, FOUND, accept, need, parallel, read_hex, reject, write_image

# What the code does, the source, its method, the old bytes, the new ones and the reasons.
FAULTS = [
    # PUSH1 1 PUSH1 160 SHL SLOAD reads the leader. DUP2 takes the best bid, which can have more than 160 bits.
    ("a key without a bound", "Leader", "bid(uint256)", "6001 60a0 1b 54 80 54 80 19 84", "81 5b5b5b5b5b 80 54 80 19 84", {"layout"}, "outside the layout"),
    # The record of the caller and not of the leader: CALLER, and the rest does nothing.
    ("the record of another owner", "Leader", "bid(uint256)", "6001 60a0 1b 54 80 54 80 19 84", "33 5b5b5b5b5b 80 54 80 19 84", BEHAVIOR, ""),
    # The first SLOAD of link() reads the slot of `count` and not of `last`.
    ("a key from another counter", "Queue", "link()", "6001 54 6020 52", "6000 54 6020 52", BEHAVIOR, ""),
    # PUSH0 SLOAD DUP1 NOT DUP2 PUSH1 32 MSTORE: the key is the complement of the counter.
    ("a key that is computed wrongly", "Queue", "push(uint256)", "5f 54 80 19 81 6020 52", "5f 54 80 19 80 6020 52", BEHAVIOR, ""),
    # TIMESTAMP NOT PUSH2 600 GT: the sum wraps around in one more second, or the call reverts in one more.
    ("a sum that wraps around", "Extend", "bid(uint256)", "42 19 610258 11", "42 19 610257 11", BEHAVIOR, ""),
    # DUP1 DUP3 EQ asks whether the first and the third person are the same. PUSH0 never says so.
    ("a test that is left out", "ThreeRecords", "constructor", "80 82 14 91", "5f 5b 5b 91", FOUND, ""),
    # CALLER SLOAD DUP1 PUSH1 JUMPI goes on with the agent of the caller. Without SLOAD it stays with the caller.
    ("the first of two entries always", "ChosenEntry", "take(uint256)", "33 54 80", "33 5b 80", BEHAVIOR, ""),
    # PUSH2 1000 GT: the payment of 1000 goes to the other till.
    ("the wrong entry for one number", "Tills", "pay(uint256)", "6103e8 6004 35 10", "6103e9 6004 35 10", BEHAVIOR, ""),
    # CALLER DUP2 XOR DUP2 ISZERO MUL is what turns zero into the caller. ADDRESS makes it the contract.
    ("another key without a jump", "Stand", "appoint(address)", "33 81 18 81 15 02", "30 81 18 81 15 02", BEHAVIOR, ""),
    # CALLER JUMPDEST: the paths meet with the key of the contract where nobody is the proxy.
    ("another key where paths meet", "Stand", "leave(uint256)", "50 50 33 5b", "50 50 30 5b", BEHAVIOR, ""),
    # LT and GT: the earlier time.
    ("the earlier of two times", "LaterEnd", "vote(uint256,bool)", "33 54 81 81 10", "33 54 81 81 11", BEHAVIOR, ""),
    # CALLER SWAP1 SSTORE PUSH1 96 PUSH0 KECCAK256: the hash for the first entry of the list. With 64 bytes the index is missing.
    ("an entry of a list without its index", "ListBesideValue", "offer(uint256,address[2])", "33 90 55 6060 5f 20", "33 90 55 6040 5f 20", {"layout"} | BEHAVIOR, ""),
    # PUSH1 1 PUSH1 64 MSTORE: the index of the second entry becomes that of the first.
    ("an entry of a list at another index", "ListBesideValue", "offer(uint256,address[2])", "6001 6040 52", "6000 6040 52", BEHAVIOR, ""),
    ("a revert that nobody states", "Extend", "bid(uint256)", "42 19 610258 11", "42 19 610259 11", BEHAVIOR, ""),
]


def main():
    (ROOT / ".work").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT / ".work", prefix="keys-") as tmp:
        sources = {name: ROOT / f"tests/core/small/{name}.hence" for name in ("Queue", "Leader", "Extend", "ThreeRecords", "ChosenEntry", "Tills", "Stand", "LaterEnd", "ListBesideValue")}
        sources["Board"] = ROOT / "tests/core/Board.hence"
        good = {name: Path(tmp) / name for name in sources}
        parallel([lambda name=name: accept(DRIVER, "build", sources[name], good[name], *FAST) for name in sources], 2)
        # Exercise the actual certified layout, including the record with two flags and a full word.
        board = json.loads((good["Board"] / "hints.json").read_text())
        entries, placed = board["layout"]["entries"], board["places"]
        flags = placed["posted"]["entry"]
        need(flags == placed["halted"]["entry"] and placed["posted"]["shift"] != placed["halted"]["shift"],
             "the two flags must share a word")
        price = placed["price"]["entry"]
        need(price != flags and all(len(entries[i].get("steps", [])) == 3 for i in (price, flags))
             and "hashed" in entries[placed["quota"]["entry"]], "expected two rectangles beside a hashed table")
        tasks = []
        for i, (what, name, method, old, new, reasons, goal) in enumerate(FAULTS):
            old, new = bytes.fromhex(old), bytes.fromhex(new)
            code, creation = (read_hex(good[name] / f"{k}.hex") for k in ("runtime", "creation"))
            need(creation.count(code) == 1, "the creation code does not hold the runtime code once")
            whole = method == "constructor"
            need(len(old) == len(new) and (creation if whole else code).count(old) == 1, f"'{what}' has no place in the code")
            altered = code.replace(old, new)
            images = dict(creation=creation.replace(old, new)) if whole else dict(
                runtime=altered, creation=creation.replace(code, altered))
            bad = Path(shutil.copytree(good[name], Path(tmp) / f"bad{i}"))
            write_image(bad, **images)
            tasks.append(lambda what=what, name=name, bad=bad, method=method, reasons=reasons, goal=goal: reject(
                DRIVER, what, "verify", sources[name], bad, *FAST, reasons=reasons, methods=[method], goal=goal))
        parallel(tasks, 2)
    print(f"keys: {len(sources)} packages verified, {len(FAULTS)} altered ones rejected")


if __name__ == "__main__":
    main()
