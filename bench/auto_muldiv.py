"""Replay the auto compiler on ProRata and use the existing formula benchmark.

Run python3 bench/toolchain.py once, then python3 bench/auto_muldiv.py.
"""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from fem import FORMULAS
from run import hexfile, run
from toolchain import ROOT


def compare(name):
    path = ROOT / "examples" / (name + ".fem")
    with TemporaryDirectory(dir=ROOT / ".work") as work:
        package = Path(work) / name
        subprocess.run([sys.executable, ROOT / "scripts/fem.py", "build",
                        path, package, "--engine", "auto"], cwd=ROOT, check=True)
        spec = FORMULAS[name]
        report = run(hexfile(package / "creation.hex"), hexfile(package / "runtime.hex"),
                     spec[1], contract=name, spec=spec)
        return dict(report, source=path.read_text(), engine="auto")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required. Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / ".work/auto-muldiv.json")
    args = parser.parse_args()
    args.output.write_text(json.dumps({"ProRata": compare("ProRata")}, indent=2) + "\n")
