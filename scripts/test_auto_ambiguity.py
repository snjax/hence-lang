"""Classify ambiguous specifications only after checking the actual source bytes."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

import auto_ambiguity as probe
from verify_auto import ROOT, WORK, run


BRANCH = b"""contract Milestone {
  state cost: UInt
  invariant cost <= 1
  external deposit(a: UInt) {
    require 2 <= a
    if a <= 4 { cost = ? }
  }
}
"""


def run_cli(path, method, expected, *out):
    res = subprocess.run([sys.executable, "-B", "scripts/hence.py", method, path, *out],
                         cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    assert res.returncode != 0 and "Ambiguous specification" in res.stdout, res.stdout
    assert expected in res.stdout and "Compiler reported" in res.stdout, res.stdout
    assert all(not package.exists() for package in out)


def main(linked):
    WORK.mkdir(exist_ok=True)
    run(ROOT, "build", probe.MODULE)
    rows = [
        ("Allocation", b"fees == 10000", b"fees <= 10000", "fees = 0 or fees = 1"),
        ("curves/ProductBand", b"y < k + x", b"y <= k + x", "y = 5000000 or y = 5000001"),
        ("Distribution", b"invariant earned == fees * 3", b"", "earned = 0 or earned = 1"),
    ]
    with TemporaryDirectory(dir=WORK) as tmp:
        folder = Path(tmp)
        original, files = [], []
        for name, old, new, expected in rows:
            source = ROOT / "examples/auto" / (name + ".hence")
            loose = folder / source.name
            assert source.read_bytes().count(old) == 1
            loose.write_bytes(source.read_bytes().replace(old, new))
            original.append(source)
            files.append(loose)
        branch = folder / "Branch.hence"
        branch.write_bytes(BRANCH)
        files.append(branch)
        result = run(ROOT, "env", "lean", "--run", "scripts/FindAmbiguity.lean",
                     *map(str, original + files))
        candidates = list(map(json.loads, result.splitlines()))
        assert candidates[:3] == [None] * 3
        cases = candidates[3:]
        for path, case, expected in zip(files, cases, [r[3] for r in rows] + ["deposit(2)"], strict=True):
            message = probe.explain(path.read_bytes(), case)
            assert message and expected in message, message
        # A plausible pair and a wrong precondition must both fail full replay.
        assert probe.explain(original[0].read_bytes(), cases[0]) is None
        cases[-1][1][0][0] = 1
        assert probe.explain(BRANCH, cases[-1]) is None
        with patch.object(probe, "search", side_effect=subprocess.TimeoutExpired("lean", 20)):
            failure = ValueError("unsupported equation")
            try:
                with probe.diagnosing(BRANCH, {}):
                    raise failure
            except ValueError as err:
                assert err is failure
            else:
                raise AssertionError("suppressed compiler failure")
        if linked:
            run_cli(files[0], "explain", "allocate(0, 1)")
            run_cli(files[1], "build", rows[1][3], folder / "package")
    print("Confirmed four source ambiguities and rejected a stale source and a disabled branch")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true")
    main(parser.parse_args().linked)
