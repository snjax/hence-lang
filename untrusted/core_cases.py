"""Check what the Core milestones expect of each specification.

    python3 -B untrusted/core_cases.py             replay the recorded calls
    python3 -B untrusted/core_cases.py --search    look for missing calls and record them
    python3 -B untrusted/core_cases.py --doubt 20  spend 20 seconds on each case to look for a call that should not exist

A case lists the kinds of revert that a certificate must state. This program
compares them with the complete list of core_spec.lean, which can contain
conditions that never hold. For each expected kind tests/core/witnesses.json has
a call that starts in an allowed state and fails for this reason first. For each
other kind the case has to say why no such call exists. The engine has to prove
that. The certificate leaves such a kind out, so a call that --doubt finds shows
that its list of reasons is wrong, or the interpreter of the tests.

Each edited source needs a call that it answers differently. Otherwise the old
package could be right for the new source, and the control would be void. A
refused source needs a call that breaks its invariants, unless it is no valid
specification. The original must have no such call. An edited upgrade needs a state of
the old version that it spoils: a line without a value, a broken invariant or another
answer of a view. If a stale edit names the method "upgrade", it needs a state that both
upgrades convert correctly and differently. If the source relies on an invariant
of a certified contract, "relies" in the case says so. The search respects stated
assumptions by itself and compares them with the premises of the case.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

from core_suite import COMMON, ROOT, Failure, edited, joined, load, need

sys.path.insert(0, str(ROOT / "tests/core/spec"))
import reach

WITNESSES = ROOT / "tests/core/witnesses.json"
# They follow from the interface of a method alone.
STATIC = COMMON | {"static-write", "reentry"}


def lean(*args, refused=False):
    run = subprocess.run(["lake", "env", "lean", "--run", "scripts/core_spec.lean", *map(str, args)],
                         cwd=ROOT, capture_output=True, text=True)
    if refused and run.returncode:
        return None
    need(run.returncode == 0, f"core_spec.lean rejects {args[-1]}: {run.stderr or run.stdout}")
    return json.loads(run.stdout)


def moves(item):
    """The edit is about what a state of the old version becomes, not about a method."""
    return item["expect"] == "upgrade" or item.get("method") == "upgrade"


def read(case):
    """The specification, its possible kinds of revert and the edited specifications of one case."""
    source = ROOT / case["source"]
    listed = {m["signature"]: {r["kind"] for r in m["reverts"]} for m in lean("--reverts", "--json", source)}
    edits = {}
    with TemporaryDirectory() as tmp:
        for item in case["edits"]:
            path = Path(tmp) / "edited.hence"
            path.write_text(edited(joined(source), item))
            # No specification at all is the clearest refusal.
            if moves(item):
                edits[item["name"]] = lean("--version", path, refused=item["expect"] == "upgrade")
            else:
                edits[item["name"]] = lean(path, refused=item["expect"] == "refused")
    spec = lean(source)
    premises = [dict(assumption=a["name"], method=a["method"], condition=a["condition"]) for a in spec["assumptions"]]
    need(premises == case.get("premises", []), f"{case['source']}: the specification assumes {json.dumps(premises)}")
    return spec, listed, edits


def compare(case, listed):
    """Every kind is expected or has a reason. Return the kinds that need a call."""
    need(listed.keys() == case["methods"].keys(), f"{case['source']}: other methods than in the specification: "
         f"{sorted(listed.keys() ^ case['methods'].keys())}")
    excluded = {(name, kind) for name, kinds in listed.items() for kind in kinds - COMMON - set(case["methods"][name])}
    for name, kinds in case["methods"].items():
        need(set(kinds) <= listed[name], f"{case['source']}: {name} cannot revert for {sorted(set(kinds) - listed[name])}")
    explained = set()
    for row in case.get("impossible", ()):
        covered = {(name, kind) for name, kind in excluded if kind == row["kind"]
                   and ("methods" not in row or name.split("(")[0] in row["methods"])}
        need(covered, f"{case['source']}: no method needs a reason for {row['kind']}")
        need({name.split("(")[0] for name, _ in covered} >= set(row.get("methods", ())),
             f"{case['source']}: a reason for {row['kind']} names a method that does not need it")
        need(not covered & explained, f"{case['source']}: two reasons for {sorted(covered & explained)}")
        explained |= covered
    need(excluded == explained and not {k for _, k in excluded} & STATIC,
         f"{case['source']}: no reason why these cannot happen: {sorted(excluded - explained)}")
    return [(name, kind) for name, kinds in sorted(case["methods"].items()) for kind in sorted(set(kinds) - STATIC)]


def differs(spec, other, name, call, item):
    """With the same honest answers the new source ends differently or asks something else."""
    old, new = reach.copy(call), {**reach.copy(call), "answers": []}
    first, asked = reach.play(spec, reach.entry(spec, name), old)
    if any(a is None or isinstance(a, dict) and a["results"] is None for a in old["answers"]):
        return False
    second, others = reach.play(other, reach.entry(other, name), new, reach.same_answers(asked, old["answers"]))
    if item["expect"] == "undeclared":
        return first[0] == "done" and second[:2] == ("fail", "require")
    # Two failures can look the same to the caller.
    return "stuck" not in (first[0], second[0]) and "done" in (first[0], second[0]) and (first, asked) != (second, others)


def breaks(spec, name, call):
    """The call would leave a state that violates the invariants, so the source has no correct package."""
    return reach.play(spec, reach.entry(spec, name), reach.copy(call))[0][0] == "stuck"


def fails(spec, name, kind, call):
    return reach.play(spec, reach.entry(spec, name), reach.copy(call))[0][:2] == ("fail", kind)


def subject(spec, goal):
    """The specification whose states and methods show what a case claims."""
    expect = goal["edit"] and goal["edit"]["expect"]
    # A refused source is drawn on its own: its states need not fit the original.
    return goal["other"] if expect == "refused" else goal["pair"][0]["spec"] if goal["pair"] else spec


def shows(spec, goal, name, call):
    """Does this call show what a case claims?"""
    if goal["kind"]:
        return fails(spec, name, goal["kind"], call)
    if goal["edit"]["expect"] == "refused":
        return breaks(goal["other"], name, call)
    if goal["pair"]:
        old, new = goal["pair"]
        fault = reach.upgraded(old, goal["other"], call)
        if goal["edit"]["expect"] == "upgrade":
            return fault is not None
        # Both upgrades are correct, but the storage is another one.
        return fault is None and reach.converted(old, new, call) != reach.converted(old, goal["other"], call)
    return differs(spec, goal["other"], name, call, goal["edit"])


def spoil(goal, draw, end):
    """A state of the old version that the edited upgrade spoils, and a fault of the original one."""
    old, new = goal["pair"]
    while time.monotonic() < end:
        state = draw.state()
        if state is None:
            continue
        call = dict(state=state, ctx=dict(sender=0, self=reach.ME, value=0, balance=0, time=0), args=[], answers=[])
        if fault := reach.upgraded(old, new, call):
            return None, f"the upgrade: {fault} after {json.dumps(reach.pack(call))}"
        if shows(None, goal, "upgrade", call):
            return dict(method="upgrade", call=reach.pack(reach.shrink(old["spec"], "upgrade", call, lambda c: shows(None, goal, "upgrade", c)))), None
    return None, None


def runs(source, draw, names, seconds):
    """Random calls of these methods, how each ended and what it asked."""
    late, end = {}, time.monotonic() + seconds
    while time.monotonic() < end:
        name = draw.rng.choice(names)
        method = reach.entry(source, name)
        kept = late.setdefault(name, [])
        call = draw.change(method, draw.rng.choice(kept)) if kept and draw.rng.random() < .5 else draw.call(method)
        if call is None:
            continue
        ended, asked = reach.play(source, method, call, draw.reply, draw.guest)
        # Calls that get far are the best start for another one.
        if len(kept) < 40:
            kept.append(call)
        elif ended[0] == "done" or asked:
            kept[draw.rng.randrange(40)] = call
        yield name, call, ended


def doubt(job):
    """Look for a call that fails for a reason that the case does not list."""
    spec, methods, clock, seconds, seed = job
    for name, call, ended in runs(spec, reach.Draw(spec, seed, clock), list(methods), seconds):
        if ended[0] == "fail" and ended[1] not in STATIC | set(methods[name]):
            call = reach.shrink(spec, name, call, lambda c: fails(spec, name, ended[1], c))
            return f"{name} fails for {ended[1]}, which the case calls impossible, after {json.dumps(reach.pack(call))}"
    return None


def search(job):
    """Look for a call that shows GOAL. Also return a call that breaks an invariant of the source, if one turns up."""
    spec, goal, clock, seconds, seed = job
    source, other = subject(spec, goal), goal["other"]
    if goal["pair"]:
        return spoil(goal, reach.Draw(source, seed, clock, others=[other["spec"]]), time.monotonic() + seconds)
    draw = reach.Draw(source, seed, clock, honest=goal["edit"] is not None, others=[other] if other else ())
    names = [goal["method"]] if goal["method"] else [
        m["signature"] for m in (source["constructor"], *filter(None, [source["receive"]]), *source["methods"])]
    broken = None
    for name, call, ended in runs(source, draw, names, seconds):
        if ended[0] == "stuck" and source is spec:
            broken = broken or f"{name}: {ended[1]} after {json.dumps(reach.pack(call))}"
        if shows(spec, goal, name, call):
            call = reach.shrink(source, name, call, lambda c: shows(spec, goal, name, c))
            reach.play(source, reach.entry(source, name), call)
            return dict(method=name, call=reach.pack(call)), broken
    return None, broken


def examine(case, known, seconds, pool, workers, seed, doubts=0):
    """Replay the known calls of one case. With SECONDS, look for the others. With DOUBTS, look so long for calls that should not exist."""
    spec, listed, edits = read(case)
    clock, source, goals = case.get("clock"), case["source"], {}
    for name, kind in compare(case, listed):
        goals[f"{name} fails for {kind}"] = dict(method=name, kind=kind, edit=None, other=None, pair=None)
    pair = None
    if any(map(moves, case["edits"])):
        new = lean("--version", ROOT / source)
        pair = lean("--version", ROOT / case["callees"][new["upgrade"]["from"]]), new
    for item in case["edits"]:
        if edits[item["name"]]:
            goals[item["name"]] = dict(method=item.get("method"), kind=None, edit=item, other=edits[item["name"]],
                                       pair=pair if moves(item) else None)

    def valid(goal, row):
        call = reach.unpack(row["call"])
        return (goal["method"] in (None, row["method"]) and reach.allowed(subject(spec, goal), row["method"], call, clock)
                and shows(spec, goal, row["method"], call))

    found = {label: known[label] for label, goal in goals.items() if label in known and valid(goal, known[label])}
    missing, broken = [label for label in goals if label not in found], None
    if seconds:
        labels = missing * max(1, workers // max(1, len(missing)))
        jobs = [(spec, goals[label], clock, seconds, seed + i) for i, label in enumerate(labels)]
        for label, (row, fault) in zip(labels, pool.map(search, jobs)):
            broken = broken or fault
            if row:
                found.setdefault(label, row)
        missing = [label for label in goals if label not in found]
    if doubts:
        for fault in pool.map(doubt, [(spec, case["methods"], clock, doubts, seed + i) for i in range(workers)]):
            need(not fault, f"{source}: {fault}")
    print(f"{source}  {len(found)} of {len(goals)}", flush=True)
    need(not broken or "relies" in case, f"{source} breaks its own invariants. {broken}")
    return found, [f"{source}: no call shows '{label}'" for label in missing]


def record(found):
    """One line for each call."""
    rows = ",\n".join(f"{json.dumps(source)}: {{\n  " + ",\n  ".join(
        f"{json.dumps(label)}: {json.dumps(row)}" for label, row in sorted(calls.items())) + "}"
        for source, calls in sorted(found.items()) if calls)
    WITNESSES.write_text("{\n" + rows + "\n}\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("sources", nargs="*", help="only these cases")
    parser.add_argument("--search", action="store_true", help="look for missing calls and record them")
    parser.add_argument("--doubt", type=float, default=0, metavar="SECONDS", help="look so long in each case for a call that fails for an impossible reason")
    parser.add_argument("--seconds", type=float, default=60, help="limit for each missing call")
    parser.add_argument("--seed", type=int, default=0, help="start of the random numbers, change it to repeat a search")
    parser.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 2))
    args = parser.parse_args()
    known = json.loads(WITNESSES.read_text()) if WITNESSES.exists() else {}
    cases = [c for m in load()["milestones"] for c in m["cases"]]
    fresh, missing, faults = {}, [], []
    with ProcessPoolExecutor(args.jobs) as pool:
        for case in cases:
            source = case["source"]
            if args.sources and source not in args.sources:
                continue
            try:
                fresh[source], lost = examine(case, known.get(source, {}), args.seconds if args.search else 0, pool, args.jobs, args.seed, args.doubt)
                missing += lost
                if args.search:
                    record({**known, **fresh})
            except Failure as exc:
                faults.append(str(exc))
    for line in (*faults, *missing):
        print(line)
    raise SystemExit(bool(faults or missing))


if __name__ == "__main__":
    main()
