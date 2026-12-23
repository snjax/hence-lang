#!/usr/bin/env python3
"""Prove the properties of a protocol from its specification alone.

Usage: scripts/core_property.py [--json] FILE.hence

The file imports a contract and states properties of it. No bytecode takes
part. The exit code is 0 if every property is proved, 3 if the file is refused
or a claim stays open, and 1 for any other failure.
"""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import core

ENGINE = "Hence.Core.Spec.Prove"


def read(path):
    """The joined source and a function that finds a line of it in its file."""
    out, err, code = core.lean("--run", core.ROOT / "scripts/core_spec.lean", "--properties", path)
    if code:
        raise core.Rejected("source", err.strip() or out.strip())
    found = json.loads(out)

    def place(line):
        for name, count in found["files"][:-1]:
            if line <= count:
                return name, line
            line -= count
        return found["files"][-1][0], line
    return found["source"], place


def prove(path):
    """One report for each property."""
    source, place = read(path)
    text = f"import {ENGINE}\ndef source : String := {core.quote(source)}\ncore_properties proved := source\n"
    with TemporaryDirectory(prefix="hence-property-") as tmp:
        file = Path(tmp) / "Properties.lean"
        file.write_text(text)
        out, err, code = core.lean("--json", file)
    reports, done, failures = [], False, []
    for line in out.splitlines():
        message = json.loads(line)
        if message["data"].startswith("hence-property "):
            reports.append(json.loads(message["data"].removeprefix("hence-property ")))
        elif message["data"].startswith("hence-proved "):
            done = True
        elif message["severity"] == "error":
            failures.append(message["data"])
    open_ = any(r["status"] != "proved" for r in reports)
    # The theorem about the whole file exists exactly if nothing is open.
    if not reports or done == open_ or (code == 0) != done:
        raise RuntimeError("the proof failed for no stated reason\n" + "\n".join(failures or [out, err]))
    for r in reports:
        for c in r["claims"]:
            c["file"], c["line"] = place(c["line"])
        for o in r["open"]:
            o["claim"], (o["file"], o["line"]) = place(o["claim"])[1], place(o["line"])
    return reports


def show(report):
    yield f"{report['name']} of {report['contract']}: {report['status']}"
    for c in report["claims"]:
        yield f"  {c['text']}"
        for o in report["open"]:
            if o["claim"] == c["line"]:
                example = o["example"]
                how = "fails" if example else "is not proved"
                yield f"    {how} in {o['entry']}, {o['file']}, line {o['line']}"
                if example:
                    yield "      " + ", ".join(f"{k} = {v}" for k, v in example["call"])
                    yield "      " + ", ".join(f"{k} {a}" if b in (a, None) else f"{k} {'?' if a is None else a} → {b}"
                                               for k, a, b in example["state"])
    for a in report["assumptions"]:
        yield f"  assumes {a['name']}: {a['condition']}"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("source", type=Path)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    if not (core.LIBRARY / (ENGINE.replace(".", "/") + ".olean")).is_file():
        raise SystemExit(f"core_property: compile the engine first: lake build {ENGINE}")
    try:
        reports = prove(args.source)
    except core.Rejected as exc:
        print(exc, file=sys.stderr)
        return 3
    except (OSError, RuntimeError, ValueError) as exc:
        print(f"core_property: {exc}", file=sys.stderr)
        return 1
    print(json.dumps(reports, ensure_ascii=False, indent=1) if args.json else "\n".join(x for r in reports for x in show(r)))
    return 0 if all(r["status"] == "proved" for r in reports) else 3


if __name__ == "__main__":
    raise SystemExit(main())
