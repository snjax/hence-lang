#!/usr/bin/env python3
"""Methods without a gas bound: `"max": null` in the hints of a package for code that exists already.

    python3 -B scripts/test_core_endless.py [--case TEXT]

Then the theorem allows every call to run out of gas, so it would hold for code that nobody can afford to run. Such a method needs
a call that succeeds, and the report has to say that no gas is known to be enough. The costly code here reads memory far behind its
end. That takes 2^25 gas, and a transaction has at most 2^24.
"""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "scripts"), str(ROOT)]
import core
import test_core_malicious as malicious

CELLS = """contract Cells {
  state last: uint256
  state total: uint256

  external put(i: uint256, v: uint256) {
    require v < 100 else "large"
    last = i
    total = v
  }
  abi { view total }
}
"""
CALLER = """contract Caller {
  interface Total { view total(): uint256 }
  endpoint Cell using Total certified Cells
  state cell: Cell
  constructor(c: Cell) { cell = c }
  external view seen(): uint256 { return call cell.total() }
}
"""
PUT = "put(uint256,uint256)"
COSTLY = "0x400000 MLOAD POP"
ALWAYS, SOMETIMES = {"success": COSTLY}, {"success": malicious.when("4 CALLDATALOAD 1000 LT", COSTLY)}


def free(hints, stored=None):
    for m in hints["methods"]:
        m["gas"] = {"max": None, "why": "the test says so"}


def named(*args):
    """The package names this call of `put` as its example. All else is as `hence build` stores it."""
    def change(hints, stored):
        free(hints)
        examples = {m["signature"]: m["example"] for m in stored["methods"]}
        hints |= {"example": stored["example"], "examples": examples | {PUT: examples[PUT] | {"arguments": list(args)}}}
    return change


def nameless(hints, stored):
    free(hints)
    hints["examples"] = {}


def large(hints, stored):
    free(hints)
    hints["methods"][0]["gas"]["max"] = 2**40


# name, code of the attacker, change of the hints, whether the examples are searched, the reason of the refusal or None
CASES = [
    ("honest code without a bound", {}, free, True, None),
    ("code that is too dear for some arguments", SOMETIMES, free, True, None),
    ("code that is too dear for all arguments", ALWAYS, free, True, "example"),
    ("the package names a call that succeeds", SOMETIMES, named(1, 2), False, None),
    ("the package names a call that is too dear", SOMETIMES, named(1001, 2), False, "example"),
    ("the package names a call that reverts", {}, named(1, 100), False, "example"),
    # The checker looks for a call itself then, as for code that exists already. If there is none, as for `ALWAYS`, the package is refused.
    ("the package names no call", {}, nameless, False, None),
    ("the package names no call, and none can succeed", ALWAYS, nameless, True, "example"),
    ("the package names no call and none succeeds", ALWAYS, nameless, False, "example"),
    ("a bound that is too high and not missing", SOMETIMES, large, True, "gas"),
    ("a wrong result behind the missing bound", {"success": "7 0 SSTORE"}, free, True, "condition"),
]


def shown(report):
    return {m["signature"]: (m["gas"], bool(m["example"])) for m in report["methods"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--case", default="")
    args = parser.parse_args()
    core.tactics("compiled")
    count = wrong = 0

    def tell(right, name, said):
        nonlocal count, wrong
        count, wrong = count + 1, wrong + (not right)
        print(f"{'ok   ' if right else 'WRONG'} {name}: {said[:900]}", flush=True)

    with TemporaryDirectory(prefix="hence-endless-") as tmp:
        source = Path(tmp) / "Cells.hence"
        source.write_text(CELLS)
        stored = None
        for i, (name, code, change, search, reason) in enumerate(CASES):
            if args.case not in name:
                continue
            place = Path(tmp) / str(i)
            malicious.compiled(source, place, malicious.Attack(name, code), [])
            hints = json.loads((place / "hints.json").read_text())
            if not search and not stored:
                free(hints)
                (place / "hints.json").write_text(json.dumps(hints))
                stored = core.verify(source, place, core.BLOCK, [], search=True)
            change(hints, stored)
            (place / "hints.json").write_text(json.dumps(hints))
            try:
                report = core.verify(source, place, core.BLOCK, [], search=search)
                said, right = f"verified {shown(report)}", reason is None and shown(report)[PUT] == (None, True)
                right = right and any(x.startswith(f"{PUT}  NO GAS BOUND") and "variable-length reply" in x for x in core.text().report(report, place))
            except core.Rejected as exc:
                said, right = f"{exc.reason}: {' | '.join(str(r.get('method')) + ' ' + ' '.join(str(r.get('goal')).split())[:200] for r in exc.open)}", exc.reason == reason
            tell(right, name, said)
        name = "a certified callee without a bound"
        if args.case in name:
            caller, place, cell = Path(tmp) / "Caller.hence", Path(tmp) / "caller", Path(tmp) / "cell"
            caller.write_text(CALLER)
            malicious.compiled(source, cell, malicious.Attack(name), [])
            hints = json.loads((cell / "hints.json").read_text())
            malicious.compiled(caller, place, malicious.Attack(name), [(source, cell)])
            for change, reason in (lambda h: None, None), (free, "callee"):
                changed = json.loads(json.dumps(hints))
                change(changed)
                (cell / "hints.json").write_text(json.dumps(changed))
                try:
                    core.verify(caller, place, core.BLOCK, [(source, cell)], search=True)
                    tell(reason is None, f"{name if reason else 'the same callee with a bound'}", "verified")
                except core.Rejected as exc:
                    tell(exc.reason == reason, name, f"{exc.reason}: {exc.open}")
        name = "the first version of an upgrade without a bound"
        if args.case in name:
            # The report of the second version speaks about the time before the upgrade too, and has no place for this.
            one, two = (ROOT / "examples/core/upgrade" / x for x in ("Savings.hence", "SavingsV2.hence"))
            old, new = Path(tmp) / "one", Path(tmp) / "two"
            malicious.compiled(one, old, malicious.Attack(name, ALWAYS), [])
            hints = json.loads((old / "hints.json").read_text())
            free(hints)
            (old / "hints.json").write_text(json.dumps(hints))
            malicious.compiled(two, new, malicious.Attack(name), [(one, old)])
            try:
                core.verify(two, new, core.BLOCK, [(one, old)], search=True)
                tell(False, name, "verified")
            except core.Rejected as exc:
                tell(exc.reason == "callee", name, f"{exc.reason}: {exc.open}")
    print(f"{count} packages, {wrong} wrong")
    return wrong > 0 or not count


if __name__ == "__main__":
    sys.exit(main())
