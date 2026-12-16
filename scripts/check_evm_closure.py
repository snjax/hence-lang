"""Check the six Lean execution roots and both input predicates against count_evm.py.

Use --details for a JSON array of the reachable source declarations. Both
uncounted dependencies and counted declarations outside the closure fail the
check. Lean's Init library, theorems and generated auxiliaries have no rows.
"""
import argparse
import json
import subprocess
import sys
from pathlib import Path

import count_evm
import lake_build

ROOT = Path(__file__).resolve().parents[1]
PROBE = ROOT / "scripts/EVMClosure.lean"


def closure():
    modules = [line.split()[1] for line in PROBE.read_text().splitlines()
               if line.startswith("import FormalEVM.")]
    lake_build.build(*modules, stdout=sys.stderr)
    result = lake_build.run(ROOT, "env", "lean", str(PROBE), stdout=subprocess.PIPE, text=True)
    if result.returncode:
        raise SystemExit(result.stdout)
    return json.loads(result.stdout)


def execution_counts():
    counted = {}
    for scope, files in count_evm.MODELS.items():
        for module, ranges in files.items():
            path = count_evm.ROOT / scope / f"{module}.lean"
            for name, size in count_evm.selected(path, ranges).items():
                counted[path, name] = size

    return counted


def compare(rows, counted):
    sources = {}
    reached = {}
    for row in rows:
        path = ROOT.joinpath(*row["module"].split(".")).with_suffix(".lean")
        if path not in sources:
            sources[path] = path.read_text().splitlines()
        line = row["line"]
        match = count_evm.DEFINITION.match(sources[path][line - 1])
        if not match or not row["declaration"].endswith("." + match[1]):
            raise ValueError(f"Unrecognized source declaration {row['declaration']} at {path}:{line}")
        key = path, match[1]
        if key in reached:
            raise ValueError(f"Ambiguous declaration {match[1]} in {path}")
        reached[key] = row

    errors = []
    for key in sorted(reached.keys() - counted.keys()):
        row = reached[key]
        errors.append(f"Missing from count: {key[0].relative_to(ROOT)}:{row['line']} {row['declaration']}")
    for path, name in sorted(counted.keys() - reached.keys()):
        errors.append(f"Unreachable from execution roots: {path.relative_to(ROOT)} {name}")
    if errors:
        raise ValueError("\n".join(errors))
    return sum(counted.values())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--details", action="store_true")
    args = parser.parse_args()
    rows = closure()
    if args.details:
        print(json.dumps(sorted(rows, key=lambda r: (r["module"], r["line"])), indent=2))
    try:
        execution = [row for row in rows if not row["inputsOnly"]]
        size = compare(execution, execution_counts())
        path = count_evm.INPUT_PATH
        predicates = count_evm.selected(path, count_evm.INPUT_DECLARATIONS)
        valid = compare([row for row in rows if row["inputsOnly"]],
                        {(path, name): size for name, size in predicates.items()})
    except ValueError as error:
        raise SystemExit(str(error)) from None
    if not args.details:
        print(f"Lean execution closure matches count_evm.py ({len(execution)} declarations, {size} lines)")
        print(f"Including input predicates ({len(rows)} declarations, {size + valid} lines)")


if __name__ == "__main__":
    main()
