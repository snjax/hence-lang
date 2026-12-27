#!/usr/bin/env python3
"""Functions with several callers: packages that verify, and wrong hints or code that must not.

    python3 -B scripts/test_core_shared.py

Three calls of tests/core/small/SharedSide.hence share a solver. What its loops owe is proved once for any arguments, and
each caller shows that its condition is an instance. A fault in the solver has to reach the callers. The solver takes the
size of its argument for granted, and what no caller can show must not count.

Equal external calls of tests/core/small/Shapes.hence leave from one place in the code. A fault there has to be
found in every method that comes there. A method that comes there in a wrong way, or does not get its answer back,
has to be found as well.
"""
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "untrusted"))
from core_suite import BEHAVIOR, DRIVER, FAST, accept, invoke, need, parallel, read_hex, reject, write_image

SHARED = ROOT / "tests/core/small/SharedSide.hence"
CALLERS = ["fill(uint256)", "side()"]
# Changes of the solver of the same length: what it does, the old bytes and the new ones.
FAULTS = {
    # PUSH1 3 MUL SWAP1 DIV: a step divides by the square of the word and not by three times that, so it goes too far.
    "a shared solver that returns too little": ("6003029004", "6001029004", BEHAVIOR),
    # POP POP SWAP2 POP JUMP: SWAP3 takes the place of a word that belongs to the caller.
    "a shared solver that overwrites a word of its caller": ("5050915056", "5050925056", BEHAVIOR | {"unsupported"}),
}


ASKED = ROOT / "tests/core/small/Shapes.hence"
# Faults in a shared external call: the signature that it sends, the bytes behind it, and who must notice.
ASK_FAULTS = {
    # ISZERO RETURNDATASIZE PUSH1 32 GT OR becomes AND
    "a shared call that may fail if it brings a long answer": ("n()", "153d60201117", "153d60201116", ["c(address)", "f(address,uint256)"]),
    "a shared call that takes a short answer": ("n()", "3d602011", "3d600011", ["c(address)", "f(address,uint256)"]),
    # EXTCODESIZE PUSH0 EQ becomes GT, which is never true
    "a shared call that does not need any code there": ("ping()", "3b5f14", "3b5f11", ["a(address)", "f(address,uint256)"]),
    "a shared call of another method": ("n()", "632e52d606", "632e52d607", ["c(address)", "f(address,uint256)"]),
}


def visits(code, hints, entry):
    """Where the methods jump to the function at ENTRY: the place of PUSH2 back, PUSH2 entry, JUMP, back: JUMPDEST, by method."""
    found = {}
    for at in range(len(code) - 8):
        back = at + 7
        if code[at:back + 1] == b"\x61" + back.to_bytes(2) + b"\x61" + entry.to_bytes(2) + b"\x56\x5b":
            found[max((m for m in hints["methods"] if m["entry"] <= at), key=lambda m: m["entry"])["signature"]] = at
    return found


def strays(code, hints, enter):
    """What c(address) can do wrong around its shared call of n(): the name, the place, the old bytes and the new ones."""
    at = visits(code, hints, enter["n()"])["c(address)"]
    other = visits(code, hints, enter["ping()"])["a(address)"]
    yield "a shared call that asks the caller of the method", at - 1, b"\x80", b"\x33"        # DUP1 becomes CALLER
    yield "a shared call whose answer goes to another method", at + 1, code[at+1:at+3], (other + 7).to_bytes(2)
    yield "a method that comes to the shared call of another one", at + 4, code[at+4:at+6], enter["ping()"].to_bytes(2)


def shared(tmp, tasks):
    """Faults in a function, and a wrong hint about it."""
    good = Path(tmp) / "shared"
    accept(DRIVER, "build", SHARED, good, *FAST)
    hints = json.loads((good / "hints.json").read_text())
    solver = next(f for f in hints["functions"] if f["name"] in {c["method"] for c in hints["cuts"] if c["kind"] == "loop"})
    code, creation = (read_hex(good / f"{k}.hex") for k in ("runtime", "creation"))
    need(creation.count(code) == 1, "the creation code does not hold the runtime code once")

    def copy():
        out = Path(tmp) / f"shared{len(tasks)}"
        shutil.copytree(good, out)
        return out

    for name, (old, new, reasons) in FAULTS.items():
        old, new = bytes.fromhex(old), bytes.fromhex(new)
        need(code.count(old, solver["entry"]) == 1, f"the place for '{name}' is not unique")
        at = code.index(old, solver["entry"])
        altered = code[:at] + new + code[at+len(old):]
        bad = copy()
        write_image(bad, runtime=altered, creation=creation.replace(code, altered))
        tasks.append(lambda bad=bad, name=name, reasons=reasons:
                     reject(DRIVER, name, "verify", SHARED, bad, "--first", *FAST, reasons=reasons, methods=CALLERS))
    data = json.loads(json.dumps(hints))
    data["loops"][0]["price"] -= 1
    bad = copy()
    (bad / "hints.json").write_text(json.dumps(data))
    tasks.append(lambda: reject(DRIVER, "a round of a shared loop that costs more than its hint says", "verify", SHARED, bad,
                                "--first", *FAST, reasons={"unsupported"}))
    data = json.loads(json.dumps(hints))
    owner = next(f for f in data["functions"] if f["name"] == solver["name"])
    need(owner["granted"], "the solver takes nothing for granted any more")
    owner["granted"] = [["<", ["stack", 1], 10**20]]
    greedy = copy()
    (greedy / "hints.json").write_text(json.dumps(data))
    tasks.append(lambda: reject(DRIVER, "a shared solver that takes a smaller amount for granted than it gets", "verify", SHARED, greedy,
                                "--first", *FAST, reasons=BEHAVIOR, methods=CALLERS))
    # The checker does not find the function with this hint. It proves the conditions once for each caller.
    data = json.loads(json.dumps(hints))
    next(f for f in data["functions"] if f["name"] == solver["name"])["stack"].pop()
    lone = copy()
    (lone / "hints.json").write_text(json.dumps(data))
    tasks.append(lambda: accept(DRIVER, "verify", SHARED, lone, *FAST))


def everywhere(name, bad, methods):
    """Every one of METHODS has an open condition, not just the first that is proved."""
    data = invoke(DRIVER, "verify", ASKED, bad, *FAST)
    need(data["status"] == "rejected", f"negative control '{name}' was accepted")
    need(data["reason"] in BEHAVIOR, f"'{name}' was rejected for {data['reason']} before its fault was checked")
    missed = set(methods) - {row["method"] for row in data["open"]}
    need(not missed, f"'{name}' is not noticed in {', '.join(sorted(missed))}")
    print(f"Rejected '{name}' ({data['reason']})\n", end="", flush=True)


def asked(tmp, tasks):
    """Faults in an external call that several methods share."""
    good = Path(tmp) / "asked"
    accept(DRIVER, "build", ASKED, good, *FAST)
    hints = json.loads((good / "hints.json").read_text())
    code, creation = (read_hex(good / f"{k}.hex") for k in ("runtime", "creation"))
    need(creation.count(code) == 1, "the creation code does not hold the runtime code once")

    def fault(name, at, old, new, methods):
        need(code[at:at+len(old)] == old != new and len(old) == len(new), f"the place for '{name}' has other bytes")
        altered = code[:at] + new + code[at+len(old):]
        bad = Path(tmp) / f"asked{len(tasks)}"
        shutil.copytree(good, bad)
        write_image(bad, runtime=altered, creation=creation.replace(code, altered))
        tasks.append(lambda: everywhere(name, bad, methods))

    calls = {c["signature"]: c["pc"] for c in hints["calls"]}
    enter = {signature: max(f["entry"] for f in hints["functions"] if f["entry"] <= pc) for signature, pc in calls.items()
             if any(f["entry"] <= pc for f in hints["functions"])}
    for name, (signature, old, new, methods) in ASK_FAULTS.items():
        entry = enter[signature]
        end = min([f["entry"] for f in hints["functions"] if f["entry"] > entry] + [len(code)])
        old, new = bytes.fromhex(old), bytes.fromhex(new)
        need(code.count(old, entry, end) == 1, f"the place for '{name}' is not unique")
        fault(name, code.index(old, entry), old, new, methods)
    for row in strays(code, hints, enter):
        fault(*row, ["c(address)"])


def main():
    (ROOT / ".work").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT / ".work", prefix="shared-") as tmp:
        tasks = []
        shared(tmp, tasks)
        asked(tmp, tasks)
        parallel(tasks, 2)
    print(f"shared functions: three packages verified, {len(tasks)-1} wrong ones rejected")


if __name__ == "__main__":
    main()
