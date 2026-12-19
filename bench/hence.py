"""Verify the .hence examples and benchmark only the bytes emitted by scripts/formula.py."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

from run import MAX, hexfile, run
from toolchain import ROOT

# The reference uses unbounded Python integers. ProRata exercises both sides
# of the first x for which 997*x would wrap inside an EVM word.
FORMULAS = {
    "ProRata": (lambda x, y: x * 997 // 1000 + y // 1000, "net", None,
                [(1001, 999), (0, 0), (1, 1), (999, 1000), (1000, 1001),
                 (MAX // 997, MAX), (MAX // 997 + 1, MAX),
                 (MAX, 0), (0, MAX), (MAX, MAX)], []),
    "Weighted": (lambda x, y: (x // 4) * 3 + y // 4, "blend", None,
                 [(5, 7), (0, 0), (1, 1), (3, 3), (4, 4), (7, 8),
                  (MAX - 3, MAX - 3), (MAX, 0), (0, MAX), (MAX, MAX)], []),
    "Surcharge": (lambda amount, extra: amount + extra // 100, "due", "overflow",
                  [(123, 456), (0, 0), (0, MAX), (1, 99), (1, 100), (1, 101),
                   (MAX, 0), (MAX, 99), (MAX - 1, 100), (MAX - MAX // 100, MAX)],
                  [(MAX, 100), (MAX - 1, 200), (MAX - MAX // 100 + 1, MAX), (MAX, MAX)]),
}


def benchmark(name, check):
    src = ROOT / "examples" / (name + ".hence")
    out = ROOT / ".work" / name
    cmd = [sys.executable, ROOT / "scripts/formula.py", src]
    subprocess.run(cmd + (["--check"] if check else []), cwd=ROOT, check=True)
    spec = FORMULAS[name]
    report = run(hexfile(out / "creation.hex"), hexfile(out / "runtime.hex"),
                 spec[1], contract=name, spec=spec)
    report["source"] = src.read_text()
    return report


def main():
    if not __debug__:
        raise RuntimeError("Assertions required. Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="recheck existing .work output with Lean")
    parser.add_argument("--output", type=Path, default=ROOT / ".work/formula.json")
    args = parser.parse_args()
    reports = {name: benchmark(name, args.check) for name in FORMULAS}
    args.output.write_text(json.dumps(reports, indent=2) + "\n")


if __name__ == "__main__":
    main()
