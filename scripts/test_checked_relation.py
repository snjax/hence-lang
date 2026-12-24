"""CLI regression for independent DSL obligations with and without trusted solvers."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
CONTROLS = ROOT / "tests/CheckedPaths.lean"
POOL = ROOT / "examples/pools/ThreePoolRules.lean"


def check(tmp, source, name, trust=None, *, reject=None):
    out = tmp / f"{name}.lean"
    sidecar = out.with_name(out.name + ".trust.json")
    args = ["--trust", trust] if trust else []
    p = subprocess.run([sys.executable, "-B", ROOT / "scripts/hence_alpha.py", "prove", source,
                        "--relation", name, "--out", out, *args],
                       cwd=tmp, capture_output=True, text=True)
    if reject is not None:
        assert p.returncode and reject in p.stdout + p.stderr, (p.stdout, p.stderr)
        assert not out.exists() and not sidecar.exists()
        return
    assert not p.returncode, (p.stdout, p.stderr)
    proof = out.read_bytes()
    assert source.read_bytes() in proof and b"theorem delivered : Required" in proof
    if not trust:
        assert not sidecar.exists()
        return
    report = json.loads(sidecar.read_bytes())
    assert report["sourceProofSHA256"] == sha256(proof).hexdigest()
    assert report["policy"] == trust and report["theorem"] == "Hence.Request.delivered"
    assert report["additional"]
    for row in report["additional"]:
        assert row["provider"] == trust and row["result"] == "unsat"
        assert row["sha256"] == sha256(row["query"].encode()).hexdigest()


def run(tmp, solvers):
    check(tmp, CONTROLS, "raises")
    check(tmp, CONTROLS, "splitFee")
    check(tmp, CONTROLS, "raises;skip", reject="qualified Lean definition")
    if solvers:
        check(tmp, CONTROLS, "area", "cvc5")
        for name in ("quoteBound", "noOvershoot", "monotoneRamp"):
            check(tmp, POOL, f"ThreePoolRules.{name}", "z3")
        bad = tmp / "Exact.lean"
        bad.write_text(POOL.read_text().replace("quoteBound", "exactClaim").replace(
            "paid ≤ quote ∧ quote ≤ paid + 1", "paid = quote"))
        check(tmp, bad, "ThreePoolRules.exactClaim", "z3", reject="did not establish unsat (exit 0): sat")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solvers", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        run(Path(folder), args.solvers)
    print("Checked relation tests passed")
