"""Check that each reason to revert that stays in a report can really occur.

    python3 -B untrusted/core_reasons.py                      replay the stored calls
    python3 -B untrusted/core_reasons.py REPORT...            compare these reports with the stored calls
    python3 -B untrusted/core_reasons.py --search REPORT...   look for the missing calls of these reports and store them

A report marks a reason as "undecided" if no proof excludes it. For the sources in tests/core/reasons.json every such
reason has a call that starts in an allowed state and fails at this place while the reason is true. If one expression
has several undefined parts for the same call, the call shows all of them. core_suite.py and core_small.py compare the
report of these sources with this file. A new reason without a call means that a proof got lost. A reason with a call
that the report leaves out would be a mistake in the engine, since the report must never leave out what can occur.
A reason that the report calls "backwards" needs a field from "moments" to be later than the block, and so does its call.
Under "unknown" the file has the reasons that nobody has excluded or shown yet, and why.

REPORT is the output of `core.py build` for a source in this repository, in a file. A source is possible as well, with
the option --clock of its package: then the reasons are decided as for a report, but the code is not proved. This takes
minutes for a long contract, and --keep FILE stores the result as a REPORT. The search respects the clock. The reasons
of the constructor count too. The interpreter of tests/core/spec/reach.py plays the calls, not the bytecode.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
import json
import os
from pathlib import Path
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
    """The reasons that a report does not exclude."""
    rows = [dict(report["constructor"], signature="constructor"), *report["methods"]]
    return {key(m["signature"], r) for m in rows for r in m["reverts"] if r["undecided"]}


def ordered(report, calls):
    """The reasons for which the report wants a remembered moment after the block, although the stored call has none."""
    rows = [dict(report["constructor"], signature="constructor"), *report["methods"]]
    late = {key(m["signature"], r) for m in rows for r in m["reverts"] if r["backwards"]}
    return sorted(label for label, row in calls["reasons"].items() if label in late
                  and not any(name in report["moments"] and n > row["call"]["ctx"]["time"] for name, _, n in row["call"]["state"]))


def compare(source, report):
    """What is wrong with the reasons in the report of SOURCE, None if it lists exactly those that have a call. Nothing
    is said about a source without stored calls."""
    calls = stored().get(named(source))
    if calls is None:
        return None
    said = undecided(report)
    lost, new = sorted(calls["reasons"].keys() - said), sorted(said - calls["reasons"].keys() - calls.get("unknown", {}).keys())
    if wrong := ordered(report, calls):
        return f"these reasons occur although block times never decrease: {wrong}"
    return f"the report leaves out what can occur: {lost}" if lost else (
        f"no call is known for these reasons, so a proof may have got lost: {new}" if new else None)


def unproved(source, clock=None):
    """What a report says about the reasons of SOURCE, without a proof of its code."""
    import core
    from backend.core import codegen, stock
    core.tactics("compiled")
    path = (ROOT / source).resolve()
    program, _ = stock.lower(json.loads(core.specification(path)), clock=clock)
    out = codegen.compile(program, codegen.Options(packing=False))
    text = core.certificate(core.Part("", joined(path), out.creation, out.runtime, out.hints), [], core.BLOCK, False, clock, alone=True)
    head, start, _ = text.partition("core_member member :")
    engine, space, rest = head.partition("namespace Certificate\n")
    need(start and space, "scripts/core.py writes another certificate than expected")
    command = (ROOT / "tests/core/spec/reasons.lean").read_text().partition("\n")[2]
    with TemporaryDirectory() as tmp:
        file = Path(tmp) / "Reasons.lean"
        file.write_text(f"{engine}{command}\n{space}{rest}unproved_reasons package\nend Certificate\n")
        said, err, code = core.lean("--json", file)
    texts = [m["data"] for m in map(json.loads, said.splitlines()) if m["data"].startswith("reasons ")]
    need(code == 0 and len(texts) == 1, f"{source}: the reasons cannot be decided: {err or said[-2000:]}")
    moments, rows = json.loads(texts[0].partition(" ")[2])
    methods = [dict(signature=name, reverts=[dict(kind=kind, condition=condition, line=line or None, undecided=True, backwards=backwards)
                                                 for kind, condition, line, backwards in listed])
               for name, listed in rows]
    files = json.loads(core.specification(path, "--version"))["files"]
    for m in methods:
        core.placed(m["reverts"], files)
    return dict(status="unproved", sourceSha256=sha256(joined(path).encode()).hexdigest(), clock=clock, moments=moments,
                constructor=dict(reverts=methods[0]["reverts"]), methods=methods[1:])


def read(source):
    """The specification, and for each method the keys of its listed reasons and their lines in the specification."""
    import core_cases
    lean = core_cases.lean
    listed = lean("--reverts", "--json", ROOT / source)
    with TemporaryDirectory() as tmp:
        # The specification counts the lines of all files together, and the list does so for one file.
        path = Path(tmp) / "joined.hence"
        path.write_text(joined(ROOT / source))
        inner = lean("--reverts", "--json", "--causes", path)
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
    return {keys[i] for i in reach.blamed(inner, end, run)}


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
        for i in reach.blamed(rows[name][1], ended, run):
            label = rows[name][0][i]
            if label in missing and label not in found:
                small = reach.shrink(spec, name, call, lambda c: label in shown(spec, rows, name, c))
                reach.start(spec, method, small)
                found[label] = dict(method=name, call=reach.pack(small))
    return found


def record(calls):
    """One line for each call."""
    block = lambda rows: "{\n  " + ",\n  ".join(f"{json.dumps(label)}: {json.dumps(row)}" for label, row in sorted(rows.items())) + "}"
    rows = ",\n".join(f"{json.dumps(source)}: {{\"clock\": {json.dumps(found['clock'])}, " + (
        f'"unknown": {block(found["unknown"])}, ' if found.get("unknown") else "") + f'"reasons": {block(found["reasons"])}}}'
        for source, found in sorted(calls.items()))
    CALLS.write_text("{\n" + rows + "\n}\n")


def search(report, source, known, seconds, jobs, seed):
    """The stored calls for exactly the reasons of this report, and the reasons without one."""
    spec, rows = read(source)
    said, clock = undecided(report), report.get("clock")
    before = known.get(source, {"reasons": {}})
    old = {label: row for label, row in before["reasons"].items() if label in said}
    lost = replay(source, dict(clock=clock, reasons=old))
    found = {label: row for label, row in old.items() if not any(f"'{label}'" in line for line in lost)}
    todo = [(name, missing) for name, (keys, _) in rows.items() if (missing := (said & set(keys)) - found.keys())]
    work = [(spec, rows, name, missing, clock, seconds, seed + i) for name, missing in todo for i in range(max(1, jobs // len(todo)))]
    with ProcessPoolExecutor(jobs) as pool:
        for part in pool.map(look, work):
            found = part | found
    unknown = {label: why for label, why in before.get("unknown", {}).items() if label in said - found.keys()}
    return dict(clock=clock, reasons=found, unknown=unknown), sorted(said - found.keys() - unknown.keys())


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("reports", nargs="*", type=Path, metavar="REPORT", help="a report, or a source")
    parser.add_argument("--search", action="store_true")
    parser.add_argument("--clock", type=int, help="for a source: assume block times below 2^CLOCK")
    parser.add_argument("--keep", type=Path, metavar="FILE", help="for a source: store what is found out about its reasons")
    parser.add_argument("--seconds", type=float, default=60, help="limit for the search in each method")
    parser.add_argument("--seed", type=int, default=0, help="start of the random numbers, change it to repeat a search")
    parser.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 2))
    args = parser.parse_args()
    if args.search and not args.reports or args.keep and len(args.reports) != 1:
        parser.error("--search needs reports, and --keep needs one source")
    calls, faults = stored(), []
    if not calls and not args.search:
        faults.append(f"{CALLS} has no calls")
    try:
        for path in args.reports:
            report = unproved(path.resolve().relative_to(ROOT), args.clock) if path.suffix == ".hence" else json.loads(path.read_text())
            need(report.get("status") in ("verified", "unproved"), f"{path} is no report of a verified package")
            if args.keep:
                args.keep.write_text(json.dumps(report, indent=1) + "\n")
            texts = {sha256(joined(ROOT / s).encode()).hexdigest(): s for s in sources()}
            source = texts.get(report["sourceSha256"])
            need(source, f"no source of the tests belongs to {path}")
            if args.search:
                calls[source], missing = search(report, source, calls, args.seconds, args.jobs, args.seed)
                faults += [f"{source}: no call shows '{label}'" for label in missing]
                record(calls)
            elif source not in calls or calls[source]["clock"] != report["clock"]:
                faults.append(f"{source}: no calls are stored for this clock")
            else:
                faults += [f"{source}: {fault}"] if (fault := compare(source, report)) else []
                for label in sorted(calls[source].get("unknown", {}).keys() - undecided(report)):
                    print(f"{source}: excluded now, so it is no longer unknown: {label}")
        for source, found in calls.items():
            faults += replay(source, found)
            print(f"{source}  {len(found['reasons'])} reasons" + (f", {len(found['unknown'])} unknown" if found.get("unknown") else ""), flush=True)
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
