"""Check that each reason to revert that stays in a report can really occur.

    python3 -B untrusted/core_reasons.py                      replay the stored calls
    python3 -B untrusted/core_reasons.py --search REPORT...   look for the missing calls of these reports and store them

A report marks a reason as "undecided" if no proof excludes it. For the sources in tests/core/reasons.json every such
reason has a call that starts in an allowed state and fails for it. core_suite.py and core_small.py compare the report
of these sources with this file. A new reason without a call means that a proof got lost. A reason with a call that the
report leaves out would be a mistake in the engine, since the report must never leave out what can occur.

REPORT is the output of `core.py build` for a source in this repository, in a file. The search respects its "clock". The
reasons of the constructor count too. The interpreter of tests/core/spec/reach.py plays the calls, not the bytecode.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import json
import os
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory
import time

from core_suite import ROOT, Failure, joined, need, sha256

sys.path.insert(0, str(ROOT / "tests/core/spec"))
import reach

CALLS = ROOT / "tests/core/reasons.json"


def stored():
    return json.loads(CALLS.read_text()) if CALLS.exists() else {}


def key(method, row):
    where = f"{Path(row['file']).name}, line {row['line']}" if row.get("file") else f"line {row['line']}"
    return f"{method}, {where}, {row['kind']}: {row['condition']}"


def named(source):
    return os.path.relpath(ROOT / source, ROOT)


def undecided(report):
    """The reasons that a report does not exclude, without their lines."""
    rows = [dict(report["constructor"], signature="constructor"), *report["methods"]]
    return Counter(unplaced(key(m["signature"], r)) for m in rows for r in m["reverts"] if r["undecided"])


def unplaced(label):
    """The method, the kind and the condition. The report of a source with imports counts lines in another way than the
    list of its reasons, and a line says nothing about whether a proof got lost."""
    return re.sub(r", (?:[^,]+, )?line \d+, (?=[a-z-]+: )", ", ", label, count=1)


def compare(source, report):
    """What is wrong with the reasons in the report of SOURCE, None if it lists exactly those that have a call. Nothing
    is said about a source without stored calls."""
    calls = stored().get(named(source))
    if calls is None:
        return None
    said, known = undecided(report), Counter(map(unplaced, calls["reasons"]))
    lost, new = sorted(known - said), sorted(said - known)
    return f"the report leaves out what can occur: {lost}" if lost else (
        f"no call is known for these reasons, so a proof may have got lost: {new}" if new else None)


def read(source):
    """The specification, and for each method the keys of its listed reasons and their lines in the specification."""
    import core_cases
    lean = core_cases.lean
    listed = lean("--reverts", "--json", ROOT / source)
    with TemporaryDirectory() as tmp:
        # The specification counts the lines of all files together, and the list does so for one file.
        path = Path(tmp) / "joined.hence"
        path.write_text(joined(ROOT / source))
        inner = lean("--reverts", "--json", path)
    spec, rows = lean(ROOT / source), {}
    for m, n in zip(listed, inner, strict=True):
        name = m["signature"] if m["signature"] != spec["constructor"]["signature"] else "constructor"
        need([(r["kind"], r["condition"]) for r in m["reverts"]] == [(r["kind"], r["condition"]) for r in n["reverts"]],
             f"{source}: the two lists of reasons differ in {name}")
        rows[name] = [key(name, r) for r in m["reverts"]], n["reverts"]
    return spec, rows


def shown(spec, rows, name, call):
    """The reasons that explain how this call fails."""
    method, (keys, inner) = reach.entry(spec, name), rows[name]
    end, run = reach.start(spec, method, call)
    return {keys[i] for i in reach.blamed(method, inner, end, run)}


def replay(source, calls):
    """The reasons whose stored call does not show them."""
    spec, rows = read(source)
    faults = []
    for label, row in calls["reasons"].items():
        call = reach.unpack(row["call"])
        if row["method"] not in rows or not reach.allowed(spec, row["method"], call, calls["clock"]) or label not in shown(spec, rows, row["method"], call):
            faults.append(f"{source}: the call does not show '{label}'")
    return faults


def look(job):
    """Calls of one method for the reasons in MISSING."""
    spec, rows, name, missing, clock, seconds, seed = job
    draw, method, found, late = reach.Draw(spec, seed, clock), reach.entry(spec, name), {}, []
    end = time.monotonic() + seconds
    while time.monotonic() < end and missing - found.keys():
        call = draw.change(method, draw.rng.choice(late)) if late and draw.rng.random() < .6 else draw.call(method)
        if call is None:
            continue
        ended, run = reach.start(spec, method, call, draw.reply, draw.guest)
        # Calls that get far are the best start for another one.
        if len(late) < 40:
            late.append(call)
        elif ended[0] == "done" or run.asked:
            late[draw.rng.randrange(40)] = call
        for i in reach.blamed(method, rows[name][1], ended, run):
            label = rows[name][0][i]
            if label in missing and label not in found:
                small = reach.shrink(spec, name, call, lambda c: label in shown(spec, rows, name, c))
                reach.start(spec, method, small)
                found[label] = dict(method=name, call=reach.pack(small))
    return found


def record(calls):
    """One line for each call."""
    rows = ",\n".join(f"{json.dumps(source)}: {{\"clock\": {json.dumps(found['clock'])}, \"reasons\": {{\n  " + ",\n  ".join(
        f"{json.dumps(label)}: {json.dumps(row)}" for label, row in sorted(found["reasons"].items())) + "}}"
        for source, found in sorted(calls.items()))
    CALLS.write_text("{\n" + rows + "\n}\n")


def search(report, source, known, seconds, jobs, seed):
    """The stored calls for exactly the reasons of this report, and the reasons without one."""
    spec, rows = read(source)
    left, clock = undecided(report), report.get("clock")
    said = {label for keys, _ in rows.values() for label in keys if unplaced(label) in left}
    old = {label: row for label, row in known.get(source, {"reasons": {}})["reasons"].items() if label in said}
    lost = replay(source, dict(clock=clock, reasons=old))
    found = {label: row for label, row in old.items() if not any(f"'{label}'" in line for line in lost)}
    todo = [(name, missing) for name, (keys, _) in rows.items() if (missing := (said & set(keys)) - found.keys())]
    work = [(spec, rows, name, missing, clock, seconds, seed + i) for name, missing in todo for i in range(max(1, jobs // len(todo)))]
    with ProcessPoolExecutor(jobs) as pool:
        for part in pool.map(look, work):
            found = part | found
    return dict(clock=clock, reasons=found), sorted(said - found.keys())


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("reports", nargs="*", type=Path, metavar="REPORT", help="with --search")
    parser.add_argument("--search", action="store_true")
    parser.add_argument("--seconds", type=float, default=60, help="limit for the search in each method")
    parser.add_argument("--seed", type=int, default=0, help="start of the random numbers, change it to repeat a search")
    parser.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 2))
    args = parser.parse_args()
    if bool(args.reports) != args.search:
        parser.error("--search needs reports, and only a search takes them")
    calls, faults = stored(), []
    try:
        for path in args.reports:
            report = json.loads(path.read_text())
            need(report.get("status") == "verified", f"{path} is no report of a verified package")
            texts = {sha256(joined(ROOT / s).encode()).hexdigest(): s for s in sources()}
            source = texts.get(report["sourceSha256"])
            need(source, f"no source of the tests belongs to {path}")
            calls[source], missing = search(report, source, calls, args.seconds, args.jobs, args.seed)
            faults += [f"{source}: no call shows '{label}'" for label in missing]
            record(calls)
        for source, found in calls.items():
            faults += replay(source, found)
            print(f"{source}  {len(found['reasons'])} reasons", flush=True)
    except Failure as exc:
        faults.append(str(exc))
    for line in faults:
        print(line)
    raise SystemExit(bool(faults))


def sources():
    """The contracts of the examples and tests that a report can speak about."""
    return [str(p.relative_to(ROOT)) for folder in ("examples", "tests/core/small") for p in sorted((ROOT / folder).rglob("*.hence"))
            if "contract " in p.read_text()]


if __name__ == "__main__":
    main()
