#!/usr/bin/env python3
"""The page docs/cli.md against the commands.

It has a table for the options of each command, for the files of a package, for the fields of each report, for the kinds of
reasons to revert and for the exit codes. The test runs the commands on a contract of four lines and compares every table with
what they take and give. It needs a compiled engine and about half a minute."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
PAGE = ROOT / "docs/cli.md"
COUNTER = """contract Counter {
  state total, most: uint256
  constructor() { most = 10^6 }
  external add(n: uint256) { require n > 0 && n <= most total += n }
}
"""
GROWS = """import "Counter.hence"
property Grows of Counter { nondecreasing(total) }
"""


def table(page, heading, column):
    """The words in code in the first cells of the table with this column below the heading."""
    part = re.search(rf"^##+ {re.escape(heading)}\n(.*?)(?=^##|\Z)", page, re.M | re.S)
    rows = part and re.search(rf"^\| {re.escape(column)} \|.*\n\|.*\n((?:\|.*\n)+)", part[1], re.M)
    if not rows:
        raise SystemExit(f"{PAGE.name} has no table {column} below {heading}")
    return [word for row in rows[1].splitlines() for word in re.findall(r"`([^`]+)`", row.split(" | ")[0]) or [row.split(" | ")[0].strip("| ")]]


def main():
    page, faults = PAGE.read_text(), []

    def same(what, said, real):
        said, real = set(said), set(real)
        faults.extend([f"{what}: only on the page: {', '.join(sorted(said - real))}"] * bool(said - real))
        faults.extend([f"{what}: not on the page: {', '.join(sorted(real - said))}"] * bool(real - said))

    with TemporaryDirectory(prefix="hence-cli-") as tmp:
        folder = Path(tmp).resolve()

        def hence(*args, code=0):
            run = subprocess.run([sys.executable, "-B", ROOT / "scripts/hence.py", *map(str, args)], cwd=folder, capture_output=True, text=True)
            if run.returncode != code:
                faults.append(f"hence {' '.join(map(str, args))} ends with {run.returncode} instead of {code}: {(run.stderr or run.stdout).strip()[-300:]}")
            return run.stdout

        options = {c: set(re.findall(r"^  (--[a-z-]+)", hence(c, "--help"), re.M)) for c in ("explain", "build", "verify", "prove")}
        for command, heading in ("explain", "Explain"), ("build", "Build a package"), ("prove", "Prove"):
            same(f"options of {command}", [x.split()[0] for x in table(page, heading, "Option")], options[command])
        same("options of verify", options["build"], options["verify"])
        listed = set(re.findall(r"^  hence ([a-z]+)", hence("--help"), re.M))
        same("commands", [m for x in table(page, "Commands", "Command") for m in re.findall(r"^hence ([a-z]+)", x)] if "## Commands" in page else
             re.findall(r"^\| \[`hence ([a-z]+)", page, re.M), listed)

        (folder / "Counter.hence").write_text(COUNTER)
        (folder / "Grows.hence").write_text(GROWS)
        fields = lambda heading: table(page, heading, "Field")
        built = json.loads(hence("build", "Counter.hence", "package", "--json") or "{}")
        same("a verified package", fields("A verified package"), [*built, "libraries", "ether"])  # only some contracts have these
        optional = {"created/", "library/"}
        same("files of a package", set(table(page, "The files of a package", "File")) - optional, os.listdir(folder / "package"))
        same("a method", re.findall(r"`(\w+)`", re.search(r"For each method (.*?)\. `gas` covers", page)[1]), built["methods"][0])
        (folder / "Counter.hence").write_text(COUNTER.replace("n > 0", "n > 1"))
        refused = json.loads(hence("verify", "Counter.hence", "package", "--json", code=3))
        same("a refusal", fields("A refusal"), refused)
        same("an open condition", re.findall(r"`(\w+)`", re.search(r"A list with (.*?) for each open condition", page)[1]), refused["open"][0])
        (folder / "Counter.hence").write_text(COUNTER)
        explained = json.loads(hence("explain", "Counter.hence", "--json"))
        same("an explained source", fields("An explained source"), explained)
        proved = json.loads(hence("prove", "Grows.hence", "--package", "package", "--json"))[0]
        same("proved properties", fields("Proved properties"), proved)
        kinds = re.search(r"def Cause\.kind .*?(?=^def|^/--)", (ROOT / "Hence/Core/Spec/Reverts.lean").read_text(), re.M | re.S)[0]
        same("kinds of reasons", table(page, "A verified package", "Kind"), re.findall(r'"([a-z-]+)"', kinds))
        hence("build", "Counter.hence", "package", code=1)
        hence("build", "Missing.hence", "other", code=2)
        hence("build", "Counter.hence", "other", "--speed", code=2)
        same("exit codes", table(page, "Exit codes", "Code"), ["0", "1", "2", "3", "4", "130"])
    for fault in faults:
        print(fault)
    print(f"docs/cli.md: {len(faults)} faults")
    return bool(faults)


if __name__ == "__main__":
    sys.exit(main())
