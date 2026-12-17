"""Prove and refute invariant implications on two deployed table layouts."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from test_fixed_pair_certificate import GRANTS

ROOT = Path(__file__).resolve().parents[1]
WINDOW = """import FormalEVM.DSL.Fixed.Balances
open FormalEVM DSL.Fixed DSL.Fixed.Concise
contract Window (s, msg) {
  state lo, hi, supply : Nat
  state holdings : Nat[address]
  invariant sumsTo s.holdings s.supply
  invariant s.lo ≤ s.hi
  constructor(top : uint256) => return { hi := top }
  view lower() : uint256 => s.lo
}
"""


def check(folder, name, earlier, later, incompatible, trust, *options):
    def command(action, *args):
        return [sys.executable, "-B", "scripts/fem.py", action, *args,
                "--engine", "fixed", "--trust", trust]

    def build(version, program):
        directory = folder / name / version
        directory.mkdir(parents=True)
        path, package = directory / f"{name}.lean", directory / "package"
        path.write_text(program)
        subprocess.run(command("build", path, package), cwd=ROOT, check=True)
        return path, package

    old = build("old", earlier)
    for valid, source in ((True, later), (False, incompatible)):
        # Even the negative control must deploy and preserve its own invariant.
        new = build("valid" if valid else "invalid", source)
        out = new[0].with_name("Upgrade.lean")
        sidecar = out.with_suffix(".lean.trust.json")
        cmd = command("upgrade", *old, *new, "--keep-behavior", "--out", out, *options)
        if not valid:
            rejected = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            reason = ("omega could not prove" if trust == "native" else
                      f"{trust} did not establish unsat (exit 0): sat")
            assert rejected.returncode and "Certificate.lean:" in rejected.stdout, rejected.stdout
            assert reason in rejected.stdout, rejected.stdout
            assert not out.exists() and not sidecar.exists()
            continue
        subprocess.run(cmd, cwd=ROOT, check=True)
        delivery = out.read_text().split("def Delivery : Prop :=", 1)[1].split("#eval", 1)[0]
        assert "Timed.KeepsBehavior projectState" in delivery
        assert "Later.scalarSlots (migrate a) = Earlier.scalarSlots a" in delivery
        if "--proxy-config" in options:
            assert "PairProxy.Template proxyConfig" in delivery
            assert "PairHistory.Migration previous current" in delivery
            assert "Earlier.condition Later.condition migrate" in delivery
        else:
            assert "Timed.AddressMigration previous current" in delivery
        audit = json.loads(sidecar.read_text())
        assert audit["policy"] == trust and audit["theorem"] == "FormalEVM.Request.delivered"
        facts = [x for x in audit["additional"] if x["name"].startswith("FormalEVM.FixedUpgrade.compatible.")]
        if trust == "native":
            assert not facts
        else:
            assert facts and all(x["provider"] == trust and x["result"] == "unsat" and x["query"] for x in facts)
    print(f"{name}: proved implication and rejected the fresh-deployment-only invariant.")


def run(folder, trust):
    # The proxy changes its tag. The replacement constructor cannot set hi to 1.
    old = GRANTS.replace("  invariant", "  reserve 2\n  invariant")
    new = old.replace("  reserve 2", "  state lo, hi : Nat").replace(
        "  constructor", "  invariant s.lo ≤ s.hi\n  constructor")
    bad = new.replace("s.lo ≤", "s.lo <").replace("return {}", "return { hi := 1 }")
    check(folder, "Grants", old, new, bad, "native", "--proxy-config",
          *(f"0x{i:040x}" for i in (257, 258, 259)))

    # Unchanged physical layout. We need the old order and the physical word
    # bound, and must carry the symbolic conservation conjunct through both.
    bound = "s.lo ≤ s.hi + 1" if trust == "native" else "s.lo * s.lo ≤ s.hi * s.hi"
    new = WINDOW.replace("s.lo ≤ s.hi", bound).replace(
        "  constructor", "  invariant s.hi < 2^256\n  constructor")
    bad = WINDOW.replace("s.lo ≤ s.hi", "s.lo = s.hi").replace("hi := top", "lo := top, hi := top")
    check(folder, "Window", WINDOW, new, bad, trust)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--trust", choices=("native", "z3", "cvc5"), default="native",
                        help="choose arithmetic for Window, using squared bounds with a solver")
    if not __debug__:
        parser.error("assertions must be enabled")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        run(Path(tmp), args.trust)
