#!/usr/bin/env python3
"""Plan bit fields for small tables and check the proposed layout in Lean.

    python3 -B scripts/core_lanes.py examples/core/ThreePool.hence reserve accrued
    python3 -B scripts/core_lanes.py SOURCE TABLE... --package PACKAGE --base 7 --certificate Plan.lean

With --package, keep every existing slot reserved, including the original tables.
The theorem is about a possible new representation. No bytecode or migration is
produced or certified here. The regular compiler still checks Package.housed.
"""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import core


def existing(source, package):
    if package is None:
        return "{entries := []}"
    if (package / "source.hence").read_text().strip() != source.strip():
        raise ValueError("the specification differs from the source in the package")
    hints = json.loads((package / "hints.json").read_text())
    layout = core.storage(hints)["layout"]
    # core.ways expands only referenced paths. Never silently discard a
    # reserved field of an imported path when checking for free space.
    used = {}
    for place in hints["places"].values():
        if "code" not in place and "behind" not in place:
            used.setdefault(int(core.number(place["entry"])), set()).add(int(core.number(place["field"])))
    for i, entry in enumerate(hints["layout"]["entries"]):
        if "steps" in entry:
            fields = used.get(i, set())
            if not fields or len(fields) != int(core.number(entry.get("fields", len(fields)))):
                raise ValueError(f"layout path {i} has unused fields")
    return layout


def literal(lane):
    keys = core.rows(map(core.number, lane["keys"]))
    fields = ", ".join(core.number(lane[k]) for k in ("slot", "shift", "bits"))
    return f"⟨{core.quote(lane['table'])}, {keys}, {fields}⟩"


def proposal(source, names, layout, choice):
    """Reconstruct the specification from the source just as in a bytecode certificate."""
    return f"""import Hence.Core.Exec.Verify
import Hence.Core.Storage.Lanes

open Hence.Core Hence.Core.Storage

namespace Proposal
{core.approved(source)}
def existing : Layout := {layout}
def tables : List String := {core.rows(map(core.quote, names))}
def lanes : List Lane := {choice}

theorem accepted : Lanes.Checked spec tables existing lanes :=
  Lanes.checked (by native_decide)

#eval IO.println (Lean.Json.arr (lanes.map fun x => Lean.Json.mkObj [
  ("table",.str x.table), ("keys",Lean.toJson x.keys), ("slot",.num x.slot),
  ("shift",.num x.shift), ("bits",.num x.width)]).toArray).compress

end Proposal
"""


def verify(code):
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "Plan.lean"
        path.write_text(code)
        out, err, status = core.lean("-DwarningAsError=true", path)
    if status:
        raise ValueError("Lean did not certify this placement. Check the table names, value bounds and occupied slots.\n"
                         + (out + err).strip())
    lanes = json.loads(out)
    if not lanes:
        raise ValueError("empty plan")
    return lanes


def run(source, names, base=0, package=None, certificate=None):
    text = core.joined(source)
    layout = existing(text, package)
    choice = f"(Lanes.propose spec tables {core.number(base)}).getD []"
    lanes = verify(proposal(text, names, layout, choice))
    if certificate:
        # Freeze the proposal. Rechecking the file must never rerun the search.
        code = proposal(text, names, layout, core.rows(map(literal, lanes)))
        if verify(code) != lanes:
            raise ValueError("stored placement differs from the proposal")
        with certificate.open("x") as f:
            f.write(code)
    return lanes


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("source", type=Path)
    parser.add_argument("tables", nargs="+")
    parser.add_argument("--package", type=Path, help="reserve the slots in this package's layout")
    parser.add_argument("--base", type=int, default=0, help="first slot of a contiguous free range")
    parser.add_argument("--certificate", type=Path, help="write the checked Lean file to a new path")
    args = parser.parse_args()
    try:
        lanes = run(args.source, args.tables, args.base, args.package, args.certificate)
    except (OSError, ValueError, KeyError, TypeError, core.Rejected) as e:
        parser.error(str(e))
    print(json.dumps({"scope": "placement", "words": len({x["slot"] for x in lanes}), "lanes": lanes}, indent=2))


if __name__ == "__main__":
    main()
