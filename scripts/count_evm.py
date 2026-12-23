"""Count nonblank code lines in the EVM and World execution models.

Run python3 scripts/count_evm.py --details to inspect every declaration.
Ranges are inclusive, in source order, skipping proofs and namespace commands.
This metric excludes ABI and DSL definitions, certificate claims, Lean and
trusted computational backends. It does not compute a dependency closure.
"""
import argparse
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1] / "Hence"

INPUT_PATH = ROOT / "EVM/Storage.lean"
INPUT_DECLARATIONS = ["Env.Valid", "State.Valid"]

# A single name selects one declaration. Two names bound a group of definitions.
MODELS = {
    "EVM": {
        "Bytes": ["Bytes:write"],
        "Machine": ["Input:run"],
        "Keccak": ["laneMask:keccak"],
        "Storage": ["Hash:State", "State.touch:run"],
        "Deployment": ["AccessList:run"],
        "CreateAddress": ["width:address"],
    },
    "World": {
        "Frame": ["Address:Attempt.finish"],
        "Calls": ["Ledger:beginCall", "precompile"],
        "Pure": ["input"],
        "Execution": ["Accounts:run"],
        "ExecutionPath": ["eval"],
        "Creation": ["Request:run"],
        "LocalCreate": ["attempt:run"],
        "Series": ["Opening:series"],
    },
}

DEFINITION = re.compile(r"^(?:private +)?(?:def|abbrev|structure|inductive|class|instance) +(\S+)")
TOKEN = re.compile(r'"(?:\\.|[^"\\])*"|--|/-|-/|[^"\-/]+|.')


def declarations(source):
    """These modules use column zero for top-level commands and indent bodies."""
    depth = 0
    counts = {}
    name = None
    for line in source.splitlines():
        code = ""
        for token in TOKEN.findall(line):
            if token == "/-":
                depth += 1
            elif token == "-/" and depth:
                depth -= 1
            elif depth == 0:
                if token == "--":
                    break
                code += token
        if not code.strip():
            continue
        if not code[0].isspace():
            match = DEFINITION.match(code)
            name = match[1] if match else None
            if name in counts:
                raise ValueError(f"ambiguous declaration {name}")
        if name:
            counts[name] = counts.get(name, 0) + 1
    if depth:
        raise ValueError("unterminated block comment")
    return counts


def selected(path, ranges):
    counts = declarations(path.read_text())
    names = list(counts)
    result = {}
    for span in ranges:
        start, _, end = span.partition(":")
        if start not in counts or (end or start) not in counts:
            raise ValueError(f"{path}: missing declaration in {span}")
        group = names[names.index(start):names.index(end or start) + 1]
        if not group or result.keys() & set(group):
            raise ValueError(f"{path}: reversed or overlapping range {span}")
        result.update((key, counts[key]) for key in group)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--details", action="store_true")
    args = parser.parse_args()
    total = 0
    for scope, files in MODELS.items():
        subtotal = 0
        for module, ranges in files.items():
            path = ROOT / scope / f"{module}.lean"
            counts = selected(path, ranges)
            subtotal += sum(counts.values())
            print(f"{scope}/{path.name} {sum(counts.values())}")
            if args.details:
                for name, count in counts.items():
                    print(f"  {name} {count}")
        print(scope, subtotal)
        total += subtotal
    print("Execution", total)
    valid = selected(INPUT_PATH, INPUT_DECLARATIONS)
    print("Input predicates", sum(valid.values()))
    if args.details:
        for name, count in valid.items():
            print(f"  {name} {count}")
    print("Including input predicates", total + sum(valid.values()))


if __name__ == "__main__":
    main()
