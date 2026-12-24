"""CLI, proof replay and mutation tests for constructors with multiple inputs."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import auto_batch
from test_auto import ROOT, WORK, parse, sample, trial
from test_auto_parameter import change

FIRST = ROOT / "examples/auto/Treasury.hence"
SECOND = ROOT / "examples/auto/TreasuryV2.hence"


def controls(base):
    simple = b"""contract Endowment {
  state receiver, owner: address
  state stake: Nat
  constructor(money: Nat, recipient: address) {
    stake = money
    owner = recipient
    receiver = recipient
  }
  external view amount() = stake
}"""
    trial(base/"split", "Two fields from the same parameter", simple)
    # Exercise all 16 positions supported by the front end, assigning in
    # reverse order so accidental argument/field index equality cannot help.
    fields = ", ".join(f"x{i}" for i in range(16))
    params = ", ".join(f"arg{i}: Nat" for i in range(16))
    writes = "\n".join(f"    x{i} = arg{15-i}" for i in range(16))
    trial(base/"wide", "Sixteen parameters", f"""contract Wide {{
  state {fields}: Nat
  constructor({params}) {{
{writes}
  }}
  external view balance() = x0
}}""".encode())
    trial(base/"invalid", "Invariant excludes valid constructor arguments", simple.replace(
        b"constructor", b"invariant stake <= 10\n  constructor"), reject=True)
    # PC 24 reads the second argument, then tests its 160-bit bound.
    # These errors reach the kernel after a fresh generation of the proof.
    for label, mutation in (("address", change(29, 160, 161)), ("caller", change(34, 0x61, 0x33))):
        trial(base/label, "Incorrect constructor " + label, simple,
              reject=True, reason="false", creation_fault=mutation)
    for raw in (simple.replace(b"stake = money", b"stake = money + 1"),
                simple.replace(b"recipient: address", b"recipient: address, flag: bool")):
        parsed = parse(raw)
        try:
            list(auto_batch.assignments(parsed))
        except ValueError as err:
            assert "constructor" in str(err)
        else:
            raise AssertionError("accepted unsupported parameter or assignment")


def cli(base, packages, out=None):
    def run(*args, fail=None):
        cmd = [sys.executable, "-B", "scripts/hence_alpha.py", *args]
        if fail is None:
            subprocess.run(cmd, cwd=ROOT, check=True)
        else:
            p = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT)
            assert p.returncode and fail in p.stdout, p.stdout

    if packages is None:
        a, b = base/"first", base/"second"
        run("build", FIRST, a)
        run("build", SECOND, b, "--layout-from", a)
        run("verify", FIRST, a)
    else:
        a, b = (p.resolve() for p in packages)
    for path, expected in ((a, ["address", "uint256", "address"]),
                           (b, ["address", "address", "uint256", "uint256"])):
        abi = json.loads((path/"abi.json").read_bytes())
        assert abi[0]["type"] == "constructor"
        assert [x["type"] for x in abi[0]["inputs"]] == expected
    old, new = [json.loads((path/"plan.json").read_bytes())["slots"] for path in (a, b)]
    assert old.items() <= new.items() and set(new) - set(old) == {"previous"}
    changed = base/"edit.hence"
    changed.write_bytes(sample("Treasury").replace(b"vault = recipient", b"vault = initial"))
    run("verify", changed, a, fail="source mismatch")
    proof = out or base/"upgrade.lean"
    run("upgrade", FIRST, a, SECOND, b, "--out", proof)
    assert "ReplacementFor true true" in proof.read_text()
    print("Batch CLI bound both sources, ABIs and deployments to one layout migration.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--linked", action="store_true", help="build both CLI packages and prove the upgrade")
    mode.add_argument("--packages", nargs=2, type=Path, metavar=("FIRST", "SECOND"),
                      help="check the upgrade from two already built Treasury packages")
    parser.add_argument("--out", type=Path, help="keep the joint Lean proof on success")
    args = parser.parse_args()
    if args.out is not None and not (args.linked or args.packages):
        parser.error("--out requires either --linked or --packages")
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        if args.linked or args.packages:
            cli(Path(tmp), args.packages, args.out.resolve() if args.out else None)
        else:
            controls(Path(tmp))
