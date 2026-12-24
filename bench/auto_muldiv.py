"""Replay the auto compiler on ProRata and Wide and use the existing formula benchmark.

Run python3 bench/toolchain.py once, then python3 bench/auto_muldiv.py.
"""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from hence import FORMULAS
from run import MAX, hexfile, run
from toolchain import ROOT


WAD = 10**18
LAST = ((MAX + 1) * WAD - 1) // (WAD + 1)
# "value" already labels calls sending ETH in run.cases.
WIDE = (lambda x, y: x * y // WAD, "quote", "overflow",
        [(42*WAD, 3*WAD), (0, MAX), (MAX, 0), (1, MAX), (MAX, WAD),
         (WAD, MAX), (MAX//WAD + 1, WAD), (MAX//2, 2*WAD), (WAD+1, LAST)],
        [(MAX, MAX), (2*WAD, MAX), (WAD+1, MAX), (WAD+1, LAST+1)])


def compare(name):
    if name == "Wide":
        path, op, spec = ROOT / "examples/rates/Wide.hence", "value", WIDE
    else:
        spec = FORMULAS[name]
        path, op = ROOT / "examples" / (name + ".hence"), spec[1]
    with TemporaryDirectory(dir=ROOT / ".work") as work:
        package = Path(work) / name
        subprocess.run([sys.executable, ROOT / "scripts/hence_alpha.py", "build",
                        path, package, "--engine", "auto"], cwd=ROOT, check=True)
        report = run(hexfile(package / "creation.hex"), hexfile(package / "runtime.hex"),
                     op, contract=name, spec=spec)
        return dict(report, source=path.read_text(), engine="auto")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required. Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / ".work/auto-muldiv.json")
    args = parser.parse_args()
    reports = {name: compare(name) for name in ("ProRata", "Wide")}
    args.output.write_text(json.dumps(reports, indent=2) + "\n")
