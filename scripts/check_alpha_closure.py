"""Regenerate the module inventory for the selected Auto and Fixed statements."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

import count_evm
import lake_build

ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--details", action="store_true")
    args = parser.parse_args()
    template = (ROOT / "trusted/AlphaClosure.lean.in").read_text()
    source = (ROOT / "examples/fixed/Count.lean").read_text()
    probe = template.replace("-- COUNT_SOURCE", source)
    imports = {s.split()[1] for s in probe.splitlines() if s.startswith("import Hence.")}
    lake_build.build(*sorted(imports))
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as work:
        path = Path(work) / "AlphaClosure.lean"
        path.write_text(probe)
        proc = lake_build.run(ROOT, "env", "lean", "--trust=0", str(path), text=True,
                              stdout=subprocess.PIPE)
        if proc.returncode:
            raise SystemExit(proc.stdout)
    rows = [line.split(" ", 3) for line in proc.stdout.splitlines() if line.startswith("DEF ")]
    modules = sorted({mod.removeprefix("Hence.").replace(".", "/") for _, mod, _, _ in rows})
    expected = (ROOT / "trusted/roots.txt").read_text().splitlines()
    if not rows or modules != expected:
        raise SystemExit(f"changed alpha definitions: {sorted(set(modules) ^ set(expected))}")
    policy = json.loads((ROOT / "trusted/modules.json").read_text())
    execution = [prefix + "/" + name for prefix, files in count_evm.MODELS.items() for name in files]
    if policy["execution"] != execution:
        raise SystemExit("execution file list differs from count_evm.py")
    if args.details:
        for _, module, number, name in sorted(rows, key=lambda row: (row[1], int(row[2]), row[3])):
            print(f"{module.replace('.', '/')}.lean:{number} {name}")
    print(f"Checked {len(modules)} Lean modules for the selected Claim, Count, account book and publication roots")


if __name__ == "__main__":
    main()
