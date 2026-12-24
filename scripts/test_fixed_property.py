"""Run the model-only and exact per-receipt checks through the public CLI."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import fixed_property as prop

ROOT = prop.fixed.ROOT
BASE = ROOT / "examples/fixed"


def prove(path, expression, *, trust=None, order="constant", method=None, out=None, package=None, reject=None):
    cmd = [sys.executable, "-B", "scripts/hence_alpha.py", "prove", path, "--engine", "fixed",
           *(["--post", method] if method else ["--" + order]), expression]
    for opt, arg in [("--package", package), ("--out", out), ("--trust", trust)]:
        if arg is not None:
            cmd.extend([opt, arg])
    result = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
    if reject is not None:
        if not result.returncode or reject not in result.stderr:
            raise AssertionError(result.stdout + result.stderr)
        assert out is not None and not out.exists() and not out.with_suffix(".lean.trust.json").exists()
        return
    if result.returncode:
        raise AssertionError(result.stdout + result.stderr)
    print(result.stdout.strip(), flush=True)
    body = out.read_text()
    theorem = "Timed.Postcondition" if method else "Timed.ExactProperty"
    assert (theorem in body) == (package is not None)
    assert ("import Hence.IR." in body) == (package is not None)
    assert ("DSL.Fixed.Post.Claim" if method else "DSL.Fixed.Property.Claim") in body
    sidecar = out.with_suffix(".lean.trust.json")
    assert sidecar.exists() == bool(trust)
    subprocess.run(["lake", "env", "lean", "--trust=0", out], cwd=ROOT, check=True,
                   stdout=subprocess.DEVNULL, env=dict(os.environ, HENCE_SOLVER_PYTHON=sys.executable))
    if trust:
        return json.loads(sidecar.read_text())["additional"]


def test(folder, linked, solver):
    buckets = BASE / "Buckets.lean"
    expression = "left + right + reserve"
    prove(buckets, expression, out=folder / "Sum.lean")
    # The measure is proved only from the API and the declared invariant.
    # Leaving out the reserve invalidates it on rotations.
    prove(buckets, "left + right", reject="omega could not prove", out=folder / "Partial.lean")
    for term in ("left - right", "left / 0", "left\n#eval 0", "left.unknown"):
        try:
            prop.observable(term)
        except ValueError:
            continue
        raise AssertionError(term)
    count = BASE / "Count.lean"
    if linked:
        prove(buckets, "manager == msg.sender && result.left + args.amount == left && result.right == right + args.amount",
              method="move", out=folder / "Move.lean")
        prove(count, "total <= result.total", method="increasE", reject="increasE",
              out=folder / "Missing.lean")
        prove(count, "result.total == total", method="increase", reject="omega could not prove",
              out=folder / "BadUpdate.lean")
    if solver:
        if linked:
            product = BASE / "Product.lean"
            prove(product, "x*y <= result.x*result.y && result.x*result.y < x*y + result.x",
                  method="sellX", trust=solver, out=folder / "Rounding.lean")
            prove(product, "x*y == result.x*result.y", method="sellX", trust=solver,
                  reject="did not establish unsat", out=folder / "NoDust.lean")
        facts = prove(count, "total * total", order="nondecreasing", trust=solver,
                      out=folder / "Square.lean")
        assert facts and all(x["provider"] == solver and x["result"] == "unsat" and
                             x["query"] and x["name"].startswith("Hence.FixedModel.") for x in facts)
    if linked:
        from fixed_views import run
        package = folder / "Checked"
        run("build", count, package, solver)
        term = "total * total" if solver else "total"
        facts = prove(count, term, order="nondecreasing", trust=solver, package=package,
                      out=folder / "Calls.lean")
        if solver:
            assert {x["provider"] for x in facts} == {solver, "native_decide"}
        prove(count, "total + args.n == result.total", method="increase", package=package,
              trust=solver, out=folder / "Post.lean")
        # The requested measure is unchanged, the deployed image no longer matches.
        runtime = package / "runtime.hex"
        runtime.write_text("00" + runtime.read_text())
        prove(count, term, order="nondecreasing", trust=solver, package=package,
              out=folder / "Changed.lean", reject="runtime.hex differs")
    print("Fixed observables checked with independent negative controls", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--linked", action="store_true")
    parser.add_argument("--solver", choices=("z3", "cvc5"))
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    with TemporaryDirectory() as tmp:
        test(Path(tmp), args.linked, args.solver)
