#!/usr/bin/env python3
"""Paths that go on as one: a package that verifies, and wrong hints or code that must not.

    python3 -B scripts/test_core_joins.py

Most of it uses tests/core/small/Distances.hence. Both sides of each choice go on as one, and the hints state
what the result is. Nothing trusts this statement: each side has to prove it, and the rest may use only it.
"""
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "untrusted"), str(ROOT)]
from backend.core import cfg, codegen, gas, hints, stock
from core import specification, tactics
from core_suite import BEHAVIOR, DRIVER, accept, need, parallel, read_hex, reject, write_image

SOURCE = ROOT / "tests/core/small/Distances.hence"
METHOD = "settle(uint256[5],uint256)"
LIMIT = 10**30


def swap(term, old, new):
    return new if term == old else [swap(t, old, new) for t in term] if isinstance(term, list) else term


def false(cut):
    """It names another divisor than the code uses."""
    cut["law"] = swap(cut["law"], 1000, 1001)


def weak(cut):
    """It holds, but the sum needs the value itself."""
    cut["law"] = [["<=", cut["law"][0][1], LIMIT]]


def cheap(cut):
    """The more expensive side takes one gas more."""
    cut["arms"] -= 1


CONTROLS = {
    "a false statement where paths meet": (false, BEHAVIOR),
    "a statement that says too little": (weak, BEHAVIOR),
    # The walk stops here, so the checker cannot follow the code.
    "a price below the cost of one side": (cheap, {"unsupported"}),
}


def remembered():
    """The checker writes the value of a tested word in each arm. So the hints have to name the word where the paths
    meet, also if it lives in memory. MarginCallMarket had a second copy of such a word on the stack."""
    count = iter(range(100))
    blocks = {"entry": cfg.Block("entry", insts=[cfg.Inst("lt", "less", ("a", "b")), cfg.Inst("iszero", "more", ("less",))],
                                 term=("branch", "more", "left", "right"))}
    source = SimpleNamespace(blocks=blocks, leaves={"a": ("arg", 0), "b": ("arg", 1)}, top=128, names=lambda x: f"{x}~{next(count)}")
    spilled = {"more": 128}
    routine = SimpleNamespace(source=source, spilled=spilled, g=codegen.spill(source, spilled))
    found = hints.decided(routine.g, hints.Terms(routine, 0), "entry", set())
    need(found == {"less", "more"}, f"a tested word in memory is forgotten: {found}")
    # The branch tests `a` itself, and the code keeps the word that says whether it is zero.
    blocks["entry"] = cfg.Block("entry", insts=[cfg.Inst("iszero", "none", ("a",)), cfg.Inst("iszero", "other", ("b",))],
                                term=("branch", "a", "left", "right"))
    found = hints.decided(source, hints.Terms(SimpleNamespace(source=source, spilled={}, g=source), 0), "entry", set(), ["none", "other", None, "a"])
    need(found == {"none"}, f"a word that repeats the test is forgotten: {found}")


def simple():
    """The solvers need long for a statement with a choice in the condition of another choice. The compiler does without
    where joins further inside save nearly as many paths, but not at the price of twice as many paths."""
    tactics("compiled")
    for name, method, some in ("CoveredClass", "enter", False), ("CloseEnough", "close", True):
        source = json.loads(specification(ROOT / f"tests/core/small/{name}.hence"))
        cuts = codegen.compile(stock.lower(source)[0], codegen.Options(packing=False)).hints["cuts"]
        laws = [c["law"] for c in cuts if "split" in c]
        need(laws, f"{name}: no paths of {method} go on as one")
        need(any(map(hints.nested, laws)) == some, f"{name}: {'no' if some else 'a'} join has a choice in the condition of another")


def priced():
    """Ways that meet inside a loop end there for the checker. The claim has to cover a round up to there, although the
    way out of the loop is cheap. Here are five rounds, and one side of the choice reads a cold slot."""
    code = bytes.fromhex("6005" "5b8015602457" "34601157" "601a56" "0000" "5b345450601a56" "0000" "5b60019003600256" "0000" "5b00")
    need(all(code[i] == 0x5b for i in (2, 17, 26, 36)), "the test jumps to other places than it means")
    program = SimpleNamespace(methods=[SimpleNamespace(signature="f()", selector=1)], receive=False, any=False)
    found = gas.claims(code, program, {2: (5, {0})}, {}, splits={11: 26})[0]["f()"]["max"]
    test, choice, side, rest = 1+3+3+3+10, 2+3+10, 1+2+2100+2+3+8, 1+3+3+3+3+8
    needed = 3 + 5*(test+choice+side+rest) + test+choice+side
    need(found == needed, f"a round up to the place where ways meet needs {needed} gas, but {found} is claimed")


def first(hints):
    return next(c for c in hints["cuts"] if c.get("law") and "split" in c)


def main():
    remembered()
    simple()
    priced()
    (ROOT / ".work").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT / ".work", prefix="joins-") as tmp:
        good = Path(tmp) / "good"
        accept(DRIVER, "build", SOURCE, good)
        hints = json.loads((good / "hints.json").read_text())
        need(sum("split" in c for c in hints["cuts"]) > 1, "no paths go on as one")
        tasks = []

        def control(name, reasons):
            bad = Path(tmp) / f"bad{len(tasks)}"
            shutil.copytree(good, bad)
            tasks.append(lambda: reject(DRIVER, name, "verify", SOURCE, bad, reasons=reasons, methods=[METHOD]))
            return bad

        for name, (change, reasons) in CONTROLS.items():
            data = json.loads(json.dumps(hints))
            before = json.dumps(data)
            change(first(data))
            need(json.dumps(data) != before, f"'{name}' changes nothing")
            (control(name, reasons) / "hints.json").write_text(json.dumps(data))

        # The hints stay as they are, but one side divides by 1001: PUSH2 1000, SWAP1, DIV.
        old, new = bytes.fromhex("6103e89004"), bytes.fromhex("6103e99004")
        code = read_hex(good / "runtime.hex")
        at = code.find(old)
        need(at >= 0, "no side divides by 1000")
        altered = code[:at] + new + code[at+len(old):]
        creation = read_hex(good / "creation.hex")
        need(creation.count(code) == 1, "the creation code does not hold the runtime code once")
        write_image(control("another divisor in the code of one side", BEHAVIOR),
                    runtime=altered, creation=creation.replace(code, altered))
        parallel(tasks, 2)
    print(f"joins: a package verified, {len(tasks)} wrong ones rejected")


if __name__ == "__main__":
    main()
