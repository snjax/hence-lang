"""Both versions deploy, but only one can continue from any old count."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import fixed_upgrade as up

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples/fixed"


def run(folder, trust):
    source, target = EXAMPLES / "Count.lean", EXAMPLES / "CountV2.lean"
    equal = folder / "Equal.lean"
    equal.write_text(target.read_text().replace("CountV2", "Equal").replace(
        "checkpoint ≤ s.total", "checkpoint = s.total").replace(
        "total += n", "total += n, checkpoint += n"))
    checked = {}
    for path in (source, target, equal):
        checked[path] = (path.read_text(), path.stem,
                         up.views.run("build", path, folder / path.stem, trust))

    out = folder / "Switch.lean"
    cmd = [sys.executable, "-B", "scripts/hence_alpha.py", "upgrade", source, folder / source.stem,
           target, folder / target.stem, "--engine", "fixed", "--out", out]
    if trust:
        cmd.extend(["--trust", trust])
    subprocess.run(cmd, cwd=ROOT, check=True)
    sidecar = out.with_name(out.name + ".trust.json")
    assert sidecar.exists() == bool(trust)
    if trust:
        audit = json.loads(sidecar.read_text())
        assert audit["policy"] == trust
        assert {x["name"].split(".")[1] for x in audit["additional"]} == {"Earlier", "Later"}
    program = out.read_text()
    delivery = program.split("def Delivery : Prop :=", 1)[1].split("#eval", 1)[0]
    assert "Timed.Continue" in delivery
    for version, path in (("Earlier", source), ("Later", target)):
        runtime = list(bytes.fromhex(checked[path][2]["runtime.hex"]))
        assert (f"IR.FixedEntry.TailIndependent {runtime} "
                f"(_root_.{version}DSL.{path.stem}.methods.map DSL.Fixed.Endpoint.header)") in delivery
    subprocess.run(["lake", "env", "lean", "--trust=0", out], cwd=ROOT, check=True)

    # Both runtime proofs are valid separately. Reusing the first for the
    # second must fail in the combined certificate even without --keep-abi.
    assert program.count("Later.tails") == 1
    swapped = program.replace("Later.tails", "Earlier.tails")
    try:
        up.views.fixed._lake("env", "lean", "--trust=0", "--stdin", source=swapped)
    except RuntimeError as exc:
        if "type mismatch" not in str(exc).lower() or "LaterDSL.CountV2.methods" not in str(exc):
            raise
    else:
        raise AssertionError("the earlier runtime proof satisfied the later calldata guarantee")

    # Reuse only in-memory images that already passed the independent replay.
    bad = folder / "Bad.lean"
    try:
        up.certify([checked[source], checked[equal]], trust, bad)
    except SystemExit as e:
        token = ("omega could not prove" if trust in (None, "native")
                 else f"{trust} did not establish unsat (exit 0): sat")
        if token not in str(e):
            raise
    else:
        raise AssertionError("migration accepted a fresh-only invariant")
    assert not bad.exists() and not bad.with_suffix(".lean.trust.json").exists()
    print("Rejected checkpoint = total despite successful deployment of both images", flush=True)


def nonlinear(folder, trust):
    target = EXAMPLES / "Bounds.lean"
    source = folder / "Linear.lean"
    source.write_text(target.read_text().replace("Bounds", "Linear").replace(
        "s.low * s.low ≤ s.high * s.high", "s.low ≤ s.high"))
    checked = [(p.read_text(), p.stem, up.views.run("build", p, folder / p.stem, trust))
               for p in (source, target)]
    out = folder / "Nonlinear.lean"
    up.certify(checked, trust, out)
    audit = json.loads(out.with_suffix(".lean.trust.json").read_text())
    providers = [x for x in audit["additional"] if x["provider"] == trust]
    assert {x["name"].split(".")[1] for x in providers} == {"Later", "FixedUpgrade"}
    assert all(x["result"] == "unsat" and x["query"] for x in providers)
    print(f"Verified linear → squared bounds with {trust} on the migration itself", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--trust", choices=up.auto_trust.POLICIES)
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    with TemporaryDirectory() as tmp:
        run(Path(tmp), args.trust)
        if args.trust in ("z3", "cvc5"):
            nonlinear(Path(tmp), args.trust)
