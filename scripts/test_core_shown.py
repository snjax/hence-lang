"""The calls that a package shows are run again, and a wrong one is left out.

    python3 -B scripts/test_core_shown.py

`build` searches one successful call for each method and keeps it in hints.json. `verify` does not search. It reads the
calls from this file, which anybody could have written, so each of them has to do exactly what it says. The first part
damages single calls and asks Lean about them without a proof. The second part takes whole packages through the driver,
one of them with an upgrade, and compares the reports.
"""
from copy import deepcopy
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "untrusted"), str(ROOT / "scripts"), str(ROOT)]
import core
import core_tries
from core_suite import DRIVER, FAST, accept, need

SMALL = ROOT / "tests/core/small"
UPGRADE = ROOT / "examples/core/upgrade"
SELF = 0xc0de00000000000000000001
NOBODY = 0xb0b0000000000
ASK = """def ask (text : String) : IO Unit := do
  let need := Exec.startGas package.runtime creation 1000000
  let some x ← package.sample creation need | throw (.userError "no creation")
  let first := x.origin package creation need true
  IO.println ("SAYS " ++ (Lean.Json.arr ((package.recalled text (·.holds package creation need first none)).map fun r =>
    (r.map Shown.json).getD .null).toArray).compress)
"""


def damaged(x):
    """The call X with one mistake after another. None of them describes what happens."""
    def but(**fields):
        return x | fields

    partner = {"answer": 1, "replies": [], "later": None, "at": [NOBODY], "callsBack": None}
    yield "a time before the creation", but(time=1)
    yield "a time that no block has", but(time=2**64)
    yield "the contract calls itself", but(sender=SELF)
    yield "a sender that is no address", but(sender=x["sender"] + 2**160)
    yield "a payment that is no word", but(value=x["value"] + 2**256)
    yield "more ether than there is", but(value=10**26 + 1)
    yield "a payment as text", but(value=str(x["value"]))
    yield "a payment below zero", but(value=-1)
    yield "half a wei", but(value=0.5)
    yield "no payment", {k: v for k, v in x.items() if k != "value"}
    yield "one argument more", but(arguments=x["arguments"] + [1])
    yield "an unknown method before it", but(after=[x | {"method": "nobody()", "arguments": [], "others": None}] + x["after"])
    yield "no list of calls before it", but(after=None)
    yield "no call at all", None
    if x["arguments"]:
        yield "one argument less", but(arguments=x["arguments"][:-1])
        yield "an argument that is no word", but(arguments=[x["arguments"][0] + 2**256] + x["arguments"][1:])
    if not x["inside"]:
        yield "nobody makes it during another call", but(inside=True)
    if not x["others"]:
        yield "a partner that nobody calls", but(others=partner)
    if x["creation"]:
        made = x["creation"]
        yield "a creation by nobody", but(creation=made | {"sender": made["sender"] + 2**160})
        yield "a creation for more ether than there is", but(creation=made | {"value": 10**26 + 1})
        yield "a creation with an argument more", but(creation=made | {"arguments": made["arguments"] + [1]})
    if o := x["others"]:
        yield "a partner that is not named", but(others=None)
        yield "somebody else is named as partner", but(others=o | {"at": o["at"] + [NOBODY]})
        yield "nobody is named as partner", but(others=o | {"at": []})
        yield "an answer that is no word", but(others=o | {"answer": o["answer"] + 2**256})
        yield "a later answer that is no word", but(others=o | {"later": {"after": "a()", "method": "b()", "answer": 2**256}})
        yield "nothing about a later answer", but(others={k: v for k, v in o.items() if k != "later"})
        if later := o["later"]:
            yield "the same answer before and after", but(others=o | {"later": None})
            yield "a later answer after another call", but(others=o | {"later": later | {"after": "nobody()"}})
        yield "the partner calls an unknown method", but(others=o | {"callsBack": {"method": "nobody()", "arguments": [], "pays": None}})
        if len(o["at"]) > 1:
            yield "the partners in another order", but(others=o | {"at": o["at"][::-1]})


def alone(name):
    """Every mistake in a call of this contract is found, and the calls of the search pass."""
    parts = core_tries.family((SMALL / f"{name}.hence").resolve(), [])
    rows = core_tries.search(parts)[0]
    need(all(rows.values()), f"{name}: the search finds no call of {[n for n, x in rows.items() if not x]}")
    texts = [("nothing", rows)]
    for method, x in rows.items():
        texts += [(f"{method}, {what}", rows | {method: y}) for what, y in damaged(x)]
    texts += [("no calls", None), ("a list", [])]
    out = core_tries.run(parts, ASK + "".join(f"#eval ask {core.quote(json.dumps(calls))}\n" for _, calls in texts))
    said = [json.loads(line.removeprefix("SAYS ")) for line in out.splitlines() if line.startswith("SAYS ")]
    need(len(said) == len(texts), f"{name}: {len(said)} answers to {len(texts)} questions")
    for (what, calls), found in zip(texts, said):
        found = dict(zip(rows, found))
        if what == "nothing":
            need(found == rows, f"{name}: a call of the search does not pass")
        elif not calls:
            need(not any(found.values()), f"{name}: {what}, and still {found}")
        else:
            method = next(m for m in rows if calls[m] != rows[m])
            need(found == rows | {method: None}, f"{name}: {what}, and Lean says {found[method]}")
    return len(texts) - 1


def through(source, package, *callees):
    """Build, verify, and return the two arguments of `verify` and a function that verifies other calls."""
    built = accept(DRIVER, "build", source, package, *callees)
    if source.stem == "SavingsV2":
        condition = " ".join(row["condition"] for row in built["deployment"])
        previous = Path(callees[2])
        for image in ("creation", "runtime"):
            code = bytes.fromhex((previous / f"{image}.hex").read_text().removeprefix("0x"))
            need(core.digest(code) in condition, f"upgrade report omits the first {image} digest")
    kept = json.loads((package / "hints.json").read_text())
    first = accept(DRIVER, "verify", source, package, *callees, *FAST)
    need(first == built, f"{source.stem}: verify says something else than build in {[k for k in built if built[k] != first[k]]}")

    def other(change):
        """The report about a package with changed calls. Only the examples and what is said about them may differ."""
        folder = package.with_name(package.name + "-other")
        shutil.copytree(package, folder)
        hints = deepcopy(kept)
        change(hints)
        (folder / "hints.json").write_text(json.dumps(hints))
        said = accept(DRIVER, "verify", source, folder, *callees, *FAST)
        shutil.rmtree(folder)
        lost = [m["signature"] for m, n in zip(built["methods"], said["methods"]) if m["example"] != n["example"]]
        need(all(n["example"] is None for n in said["methods"] if n["signature"] in lost), f"{source.stem}: a call that build has not found")
        need(bool(said["uncalled"]) == bool(lost) and all(m in said["uncalled"] for m in lost), f"{source.stem}: {said['uncalled']} about {lost}")
        rest = {"methods": [m | {"example": None} for m in said["methods"]], "uncalled": None}
        need(said | rest == built | {"methods": [m | {"example": None} for m in built["methods"]], "uncalled": None}, f"{source.stem}: more than the calls has changed")
        return set(lost)
    return kept["examples"], other


def main():
    wrong = sum(alone(name) for name in ("Fund", "NestedOffer", "Season", "Arrived"))
    (ROOT / ".work").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT / ".work", prefix="shown-") as tmp:
        tmp = Path(tmp)
        calls, other = through(SMALL / "Fund.hence", tmp / "Fund")
        need(other(lambda hints: hints.pop("examples")) == set(calls), "verify searches for calls that the package does not show")

        old = UPGRADE / "Savings.hence", tmp / "Savings"
        accept(DRIVER, "build", *old)
        calls, other = through(UPGRADE / "SavingsV2.hence", tmp / "SavingsV2", "--callee", *old)
        moves = {name: next(i for i, a in enumerate(x["after"]) if a["method"] == "upgradeTo(address)") for name, x in calls.items()}

        def change(hints):
            shown = hints["examples"]

            def step(name, **fields):
                shown[name]["after"][moves[name]] |= fields
            step("grant(address,uint256)", sender=NOBODY)          # somebody else upgrades
            step("spend(uint256)", arguments=[NOBODY])             # to another account
            step("setBonus(uint256)", time=1)                      # long before
            del shown["bonus()"]["after"][moves["bonus()"]]        # never
            again = shown["totalPoints()"]["after"]
            again.insert(moves["totalPoints()"], again[moves["totalPoints()"]])   # twice
            shown["accept()"]["sender"] += 1                       # somebody else accepts
        lost = {"grant(address,uint256)", "spend(uint256)", "setBonus(uint256)", "bonus()", "totalPoints()", "accept()"}
        need((found := other(change)) == lost, f"wrong calls after an upgrade: {found} are left out, expected {lost}")
    print(f"shown: {wrong + 1 + len(lost)} packages or calls with a mistake lose exactly their example, and build and verify report the same")


if __name__ == "__main__":
    main()
