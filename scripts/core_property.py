#!/usr/bin/env python3
"""Prove the properties of a protocol from its specification alone.

Usage: scripts/core_property.py [--json] [--package PACKAGE [--clock N]] FILE.hence

The file imports a contract and states properties of it. No bytecode takes
part. With --package the package of that contract, made by scripts/core.py, is
verified too, and one theorem says that the properties hold for its bytecode.
A package that was built with --clock needs the same option here.
The tactics run as machine code from scripts/core_native.py. --tactics interpreted is
several times slower and needs no C compiler.
The exit code is 0 if everything is proved, 3 if the file or the package is
refused or a claim stays open, and 1 for any other failure.
"""
import argparse
import json
import os
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

import core
import core_example
import core_history

ABOUT = """Prove the properties in a file from the specification that it imports.

With --package the package of that contract is verified too, and one theorem says that the
properties hold for its bytecode. Give the same --clock and --block-gas-limit as for the package.
Exit code 0 means proved, 3 means that something is refused or open, and anything else is an error.
"""
ENGINE = "Hence.Core.Spec.Prove"
CARRY = "Hence.Core.Spec.Carry"
ALONE = ("This is about the specification only. It says something about a contract once its package is verified too, so give the package "
         "with --package. Without it nobody has checked that such a contract can exist: if the conditions of a constructor contradict each "
         "other, every claim is proved. The proof also leaves out each call that would break an invariant. The specification gives it no "
         "result, and hence builds no contract with such a call.")
TIMED = "The claims hold as long as every block time is below 2^{0} seconds. Nothing is said about the contract after that."


def read(path):
    """The joined source, a function that finds a line of it in its file, by the line how a claim is read, and the properties."""
    # Lean runs in the folder of the engine, where the same path can name another file.
    away = Path.cwd() != core.ROOT
    if away:
        path = path.resolve()
    out, err, code = core.lean("--run", core.ROOT / "scripts/core_spec.lean", "--properties", path)
    if code:
        said = err.strip() or out.strip()
        line = re.search(r"\bline (\d+): ", said)
        raise core.Rejected("source", said, line=line and int(line[1]))
    found = json.loads(out)
    if away:
        found["files"] = [(os.path.relpath(name), count) for name, count in found["files"]]

    def place(line):
        for name, count in found["files"][:-1]:
            if line <= count:
                return name, line
            line -= count
        return found["files"][-1][0], line
    *imported, (main, _) = found["files"]
    before = sum(count for _, count in imported)
    return found["source"], place, {before + r["line"]: r["reading"].split(": ", 1)[1] for r in found["readings"]
                                    if r["file"] == Path(main).name and r["reading"].startswith("property ")}, found["properties"]


def of(rejected, package):
    """A refusal of the package, and not of the file with the properties."""
    rejected.package = package
    return rejected


def received(package, properties):
    """The files of a package, if it is one of the contract that the properties are about. The theorem demands the same, but if the
    package is refused as well, for example without the --clock of its build, only that would be reported."""
    try:
        files = core.read(package)
    except core.Rejected as exc:
        raise of(exc, package) from exc
    try:
        spec = json.loads(core.specification(package.resolve() / "source.hence"))
    except core.Rejected as exc:
        raise of(core.Rejected("source", f"source.hence in the package cannot be read: {exc}"), package) from exc
    for x in properties:
        name = x["spec"]["name"]
        if name != spec["name"]:
            raise of(core.Rejected("source", f"the property {x['name']} is about {name}, and this is a package of {spec['name']}. "
                                   f"Give the package of {name} with --package"), package)
        if x["spec"] != spec:
            other = f"another {name} than the one" if core.bare(x["spec"]) != core.bare(spec) else f"a text of {name} with other line numbers than the one"
            raise of(core.Rejected("source", f"the package was built from {other} that the file imports. "
                                   "Import the source of the package, or build the package again from yours"), package)
    more = ([f"creates {x}" for x in core.created(spec)] + [f"relies on {x}" for x in core.relied(spec)]
            + [f"assumes {x['name']}" for x in spec["assumptions"]])
    if more:
        raise of(core.Rejected("unsupported", f"{spec['name']} {' and '.join(more)}. A property cannot be proved yet for the package of such a contract. "
                               "Without --package it is proved for the specification alone"), package)
    return files


def prove(path, package=None, limit=core.BLOCK, clock=None):
    """One report for each property."""
    source, place, readings, properties = read(path)
    text = f"def claimed : String := {core.quote(source)}\ncore_properties proved := claimed\n"
    if package is None:
        text = f"import {ENGINE}\n{text}"
    else:
        creation, runtime, hints = received(package, properties)
        # Everything stands in one file, the certificate first.
        part = core.Part("", (package / "source.hence").read_text(), creation, runtime, hints, library=core.asked(package, package.name, hints))
        about = core.certificate(part, [], limit, False, clock)
        text = f"import {CARRY}\n{about}\n{text}core_carried carried : Certificate.verified proved\n"
    with TemporaryDirectory(prefix="hence-property-") as tmp:
        file = Path(tmp) / "Properties.lean"
        file.write_text(text)
        out, err, code, short = core.bounded("--json", f"--root={tmp}", file)
    if short:
        raise RuntimeError(short)
    reports, done, failures, found, verified, carried, trust = [], False, [], [], None, False, {}
    for line in out.splitlines():
        message = json.loads(line)
        if message["data"].startswith("hence-property "):
            reports.append(json.loads(message["data"].removeprefix("hence-property ")))
        elif message["data"].startswith("hence-proved "):
            done, trust = True, json.loads(message["data"].removeprefix("hence-proved "))
        elif message["data"].startswith("hence-open "):
            found.append(json.loads(message["data"].removeprefix("hence-open ")))
        elif message["data"].startswith("hence-report "):
            verified = json.loads(message["data"].removeprefix("hence-report "))
        elif message["data"].startswith("hence-carried "):
            carried, trust = True, json.loads(message["data"].removeprefix("hence-carried "))
        elif message["severity"] == "error":
            failures.append(core.plain(message["data"]))
    open_ = any(r["status"] != "proved" for r in reports)
    if package is not None and found:
        rejected = core.opened(found, hints, part.source)
        core.undated(rejected.open, properties[0]["spec"], clock)
        raise of(rejected, package)
    if package is not None and done and verified and not carried:
        raise of(core.Rejected("source", "it is not a package of the contract that the properties are about"), package)
    # The theorem about the whole file exists exactly if nothing is open.
    if not reports or done == open_ or (code == 0) != (done and carried == (package is not None)):
        raise RuntimeError("the proof failed for no stated reason\n" + "\n".join(failures or [out, err]))
    if carried:
        libraries = [(x["source"], x["creation"], x["runtime"]) for x in verified["libraries"]]
        if ([verified[x] for x in ("creation", "runtime", "blockGasLimit", "clock")] != [creation.hex(), runtime.hex(), limit, clock]
                or libraries != ([part.library.said()] if part.library else [])):
            raise RuntimeError("the theorem is about a different package")
        for r in reports:
            r["package"] = {"creationSha256": core.digest(creation), "runtimeSha256": core.digest(runtime), "blockGasLimit": limit, "clock": clock}
    for r in reports:
        # The theorem is about all properties of the file. If one is open there is none, and each has only its own proof.
        r |= trust | {"tactics": "compiled" if core.compiled else "interpreted"}
        r["limits"] = ALONE if package is None else " ".join(
            [TIMED.format(clock)] * bool(clock) + [core.STANDING.format(caller=x["contract"], address=f"0x{x['address']}")
                                                   for x in (verified or {}).get("libraries", ())]) or None
    played(reports, properties)
    lines = [c["line"] for r in reports for c in r["claims"]]
    for r in reports:
        for c in r["claims"]:
            c["reading"] = readings.get(c["line"]) if lines.count(c["line"]) == 1 else None
            c["file"], c["line"] = place(c["line"])
        for o in r["open"]:
            o["claim"], (o["file"], o["line"]) = place(o["claim"])[1], place(o["line"])
    return reports


def played(reports, properties):
    """Take away the examples that break no claim when they are played. The verdict stays as it is. An example can start from a
    state that no calls lead to. So the claim fails only with a history: calls from the constructor on that break it."""
    known, cases = {x["name"]: x for x in properties}, []
    for r in reports:
        x = known[r["name"]]
        cases += [(o, [x["spec"], x["claims"], next(c for c in x["claims"] if c["line"] == o["claim"]), o["entry"], o["example"]])
                  for o in r["open"] if o["example"]]
    if cases:
        for (o, _), right in zip(cases, core_example.confirmed([case for _, case in cases])):
            if not right:
                o["example"] = None
    searches = []
    for r in reports:
        x = known[r["name"]]
        shown = [o for o in r["open"] if o["example"]]
        for o in r["open"]:
            o["history"] = None
        if shown:
            given = {int(n) for o in shown for _, *ns in o["example"]["call"] + o["example"]["state"] for n in ns if n is not None}
            starts = [{k: int(n) for k, n in o["example"]["call"]} for o in shown if o["entry"] == "constructor"]
            searches.append((shown, [x["spec"], x["claims"], [[o["claim"], o["entry"]] for o in shown], sorted(given), starts]))
    if searches:
        for (shown, _), found in zip(searches, core_history.search([case for _, case in searches])):
            for o in shown:
                o["history"] = found.get((o["claim"], o["entry"]))


def numbers(xs):
    return ", ".join(map(str, xs))


def plain(text):
    """A field in the key of an entry has its name of the source, not that of the prover."""
    return re.sub(r'\b(s|after) "([^"]+)" \[\]', lambda m: m[2] + " after the call" * (m[1] == "after"), text)


def called(call):
    """A call of a history, with everything that is needed to repeat it."""
    return (f"{call['entry'].split('(')[0]}({numbers(call['args'])}) by caller {call['caller']}" + f" with {call['paid']} wei" * bool(call["paid"]) +
            (f" at time {call['now']}" if "now" in call else "") + f", where other contracts answer {numbers(call['answers'])}" * bool(call["answers"]))


def show(report):
    yield f"{report['name']} of {report['contract']}: {report['status']}"
    for c in report["claims"]:
        yield f"  {c['text']}"
        if c["reading"]:
            yield f"    with all parentheses: {c['reading']}"
        if report["status"] != "proved" and all(o["claim"] != c["line"] for o in report["open"]):
            yield "    is not proved, because another claim is open"
        said = set()
        for o in report["open"]:
            if o["claim"] == c["line"]:
                example = o["example"]
                # Such a claim can be true. The engine writes why it stopped in front of the details.
                stopped = (o["goal"] or "").startswith("the search hit a limit")
                how = "fails" if o["history"] else "is not proved, because the search hit its limit," if stopped and not example else "is not proved"
                text = f"    {how} in {o['entry']}, {o['file']}, line {o['line']}"
                if how == "is not proved":
                    text += ". One call would break it from this state, but no calls from the constructor on were found that do" if example else ". No example was found"
                # Several cases of a method can stay open. Without numbers they look the same.
                if example or text not in said:
                    yield text
                said.add(text)
                if example:
                    yield "      " + ", ".join(f"{k} = {v}" for k, v in example["call"])
                    yield "      " + ", ".join(f"{plain(k)} {a}" if b in (a, None) else f"{plain(k)} {'?' if a is None else a} → {b}"
                                               for k, a, b in example["state"])
                if o["history"]:
                    yield "      these calls break it: " + "; then ".join(map(called, o["history"]))
    for a in report["assumptions"]:
        yield f"  assumes {a['name']}: {a['condition']}"
        if "witness" in a:
            yield f"    can be met, for example by the answer {numbers(a['witness']['answer'])}"
        elif "sample" in a:
            yield (f"    was tried with sample arguments only: {numbers(a['sample']['arguments'])} "
                   f"allows the answer {numbers(a['sample']['answer'])}")
    if "package" in report:
        # Equal runtime code alone is not enough, see CREATIONS in core.py.
        yield "  holds for every contract that was created with the creation code of the package"
        yield f"    creation code SHA-256 {report['package']['creationSha256']}"
        yield f"    runtime code  SHA-256 {report['package']['runtimeSha256']}"
    if report["status"] == "proved":
        yield (f"  rests on {len(report['solvers'])} answers of Z3 or cvc5 and {len(report['native'])} results of compiled Lean code, "
               "which its kernel does not check. --json names them")


def main(argv=None, command=None):
    """`command` is the name of the installed command that runs this program for a user."""
    name = command or "core_property"
    parser = argparse.ArgumentParser(prog=command and f"{command} prove", description=__doc__ if command is None else ABOUT,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("source", type=Path)
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--package", type=Path, help="state the properties for this package of the contract")
    parser.add_argument("--block-gas-limit", type=int, default=core.BLOCK, metavar="N", help="default: %(default)s")
    parser.add_argument("--clock", type=int, metavar="N", help="assume block times below 2^N, as the package was built")
    parser.add_argument("--memory", type=float, metavar="GB", help="how much memory Lean may use (default: what is free, but at least three quarters of the whole)")
    parser.add_argument("--tactics", choices=("compiled", "interpreted"), default="compiled", help="default: %(default)s")
    args = parser.parse_args(argv)
    if args.clock is not None and not args.package:
        parser.error("--clock belongs to a --package")
    core.limits(parser, args)
    core.present(parser, args.source, packages=[args.package] if args.package else ())
    core.core_solvers.find()
    make = command is not None
    core.built(name, *(core.core_native.ROOTS if make else [CARRY if args.package else ENGINE]), make=make)
    core.tactics(args.tactics, name, make)
    try:
        reports = prove(args.source, args.package, args.block_gas_limit, args.clock)
    except core.Rejected as exc:
        package = getattr(exc, "package", None)
        if args.json:
            print(json.dumps(core.refusal(exc) | ({"package": str(package)} if package else {}), ensure_ascii=False))
        else:
            print("\n".join(core.text().rejection(exc)))
            if package:
                print(f"Nothing is proved about the bytecode in {package}" + (
                    "" if exc.reason in ("source", "unsupported") else f". hence verify SOURCE {package}, with the options of its build, checks the package alone"))
        return 3
    except (OSError, RuntimeError, ValueError) as exc:
        print(f"{name}: {exc}", file=sys.stderr)
        return 1
    if args.json:
        print(json.dumps(reports, ensure_ascii=False, indent=1))
    else:
        print("\n".join([x for r in reports for x in show(r)] + [""] * bool(reports[0]["limits"]) + [reports[0]["limits"] or ""]).rstrip())
    return 0 if all(r["status"] == "proved" for r in reports) else 3


if __name__ == "__main__":
    raise SystemExit(main())
