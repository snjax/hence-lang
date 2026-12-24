"""Rebuild, replay and compare the frozen Cancun token and pool benchmarks."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "bench/results"
sys.path.insert(0, str(ROOT))
from website import gas


def run(*args, stdout=None):
    subprocess.run([sys.executable, "-B", *args], check=True, cwd=ROOT, stdout=stdout)


def checked_proof(path):
    report = path.with_name(path.name + ".trust.json").read_bytes()
    audit = json.loads(report)
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    if (audit["policy"] != "native" or audit["theorem"] != "Hence.Request.delivered"
            or audit["sourceProofSHA256"] != digest or not audit["additional"]
            or any(r["provider"] != "native_decide" for r in audit["additional"])):
        raise ValueError(f"Unexpected Lean evidence in {path}")
    return dict(sourceProofSHA256=digest, reportSHA256=hashlib.sha256(report).hexdigest())


def evidence(out, inputs):
    if gas.snapshot() != inputs:
        raise ValueError("Benchmark inputs changed during replay")
    proofs = {name: checked_proof(out / name) for name in gas.PROOFS}
    manifest = dict(inputs, proofs=proofs)
    path = out / gas.EVIDENCE.name
    with path.open("x") as dest:
        dest.write(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    if path.read_bytes() != gas.EVIDENCE.read_bytes():
        raise ValueError(f"Review {path} against the published {gas.EVIDENCE}")


def replay_alpha(out):
    import token_book
    token_book.alpha(out, *gas.alpha_token(), gas.ALPHA["token"])
    saved = RESULTS / "token_compilers/alpha/positive.tsv"
    if (out / "positive.tsv").read_bytes() != saved.read_bytes():
        raise ValueError(f"Alpha.2 receipts differ from {saved}")


def qualify(out):
    out.mkdir(parents=True, exist_ok=False)
    src = ROOT / "examples/fixed"
    inputs = gas.snapshot()
    replay_alpha(out / "alpha")
    run("scripts/hence_alpha.py", "build", src / "Token.hence", out / "default", "--trust", "native")
    with (out / "default.json").open("xb") as report:
        run("bench/token_book.py", out / "default", "--lean", out / "token", stdout=report)
    for current in (out / "default.json", out / "token/receipts.tsv"):
        saved = RESULTS / "token_compilers/book" / current.name
        if current.read_bytes() != saved.read_bytes():
            raise ValueError(f"{current} differs from {saved}")
    for name in ("PoolAuto", "PoolMinimax", "PoolLeanOps", "PoolBoth"):
        spec = RESULTS / "project_pool/holdout/PoolLeanOps.json" if name == "PoolBoth" else src / (name + ".json")
        run("scripts/hence_alpha.py", "build", spec, out / name, "--engine", "project", "--trust", "native")
    run("bench/project_pool_compilers.py", out, "--holdout", "--check", "--linked", out / "PoolBoth",
        "--lean", out / "PoolHeld.lean")
    evidence(out, inputs)
    run("website/gas.py", "--qualify")
    print("Checked Cancun replays", out / gas.EVIDENCE.name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new directory for packages, Lean proofs and trust reports")
    parser.add_argument("--alpha-token", action="store_true",
                        help="only replay the alpha.2 token on both histories and check its Lean reports")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    out = args.output.absolute()
    if args.alpha_token:
        replay_alpha(out)
        expected = json.loads(gas.EVIDENCE.read_bytes())["proofs"]
        for name in ("strict.lean", "positive.lean"):
            if checked_proof(out / name) != expected["alpha/" + name]:
                raise ValueError(f"Stale alpha.2 proof for {name}")
        print("Checked alpha.2 token replays", out)
    else:
        qualify(out)
