"""Check positional reply bounds, exact overloads and the optional history lift."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import fixed_assumed as check

# The caller's first parameter is the peer's third. The other uint256 is
# unconstrained, so accidentally picking that one must fail the proof.
SOURCE = """import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Peer
open FormalEVM DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer

interface Oracle {
  view quote(address, uint256, uint256) : uint256
}

contract Quota (s, msg) {
  state oracle, cached : Nat
  invariant s.oracle < 2^160
  constructor(source : address) => return {oracle := source}
  external save(maximum : uint256, input : uint256) => do
    require (maximum ≤ 100)
    let x ← readFrom s.oracle Oracle.quote(msg.sender, input, maximum)
    update s { cached = x }
}
"""
SIGNATURE = "quote(address,uint256,uint256)"
LAW = SIGNATURE + "<=arg[2]"
ENGINE = ["--engine", "fixed"]
CLI = [sys.executable, "-B", str(check.fixed.ROOT / "scripts/fem.py")]


def validate():
    bounds = check.parse("cached≤100", ["quote(uint256,address) ≤ arg[0]", LAW, "count()<=10"])[2]
    assert bounds == {"quote(uint256,address)": check.Argument(0), SIGNATURE: check.Argument(2), "count()": 10}
    for raw in ("count()<=arg[0]", SIGNATURE + "<=arg[0]", SIGNATURE + "<=arg[3]",
                SIGNATURE + "<=arg[-1]", SIGNATURE + "<=arg[01]", SIGNATURE + "<=arg[1] + 1",
                SIGNATURE + "<=arg[1]\ndef injected", "quote(address,uint)<=arg[1]"):
        try:
            check.parse("cached<=100", [raw])
        except ValueError:
            continue
        raise AssertionError(f"accepted invalid law {raw!r}")
    for query, laws in (("cached<=arg[0]", []), ("cached<=100", [LAW, SIGNATURE+"<=100"])):
        try:
            check.parse(query, laws)
        except ValueError:
            continue
        raise AssertionError((query, laws))


def prove(src, out, law, cap=100, package=None, *, refuse=False):
    cmd = [*CLI, "prove", src, *ENGINE, "--bound", f"cached<={cap}", "--assume", law, "--out", out]
    if package:
        cmd.extend(["--package", package, "--trust", "native"])
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    sidecar = Path(str(out) + ".assumptions.json")
    if refuse:
        assert proc.returncode and "omega could not prove" in proc.stdout, proc.stdout
        assert not out.exists() and not sidecar.exists()
        return
    assert not proc.returncode and f"{SIGNATURE} <= arg[2]" in proc.stdout, proc.stdout
    meta = json.loads(sidecar.read_text())
    assert meta["sourceProofSHA256"] == hashlib.sha256(out.read_bytes()).hexdigest()
    assert meta["scope"] == ("supported-direct-histories" if package else "dsl")
    assert meta["assumptions"] == [dict(signature=SIGNATURE, target="any", arguments="any",
                                        reply="successful uint256",
                                        maximum=dict(argument=2, type="uint256", indexBase=0))]
    if package:
        assert "Timed.AssumedProperty" in out.read_text() and "Timed.TotalWithPeers" in out.read_text()


def run(folder, linked):
    src = folder / "Quota.lean"
    src.write_text(SOURCE)
    prove(src, folder / "Bound.lean", LAW)
    prove(src, folder / "WrongAmount.lean", SIGNATURE + "<=arg[1]", refuse=True)
    prove(src, folder / "WrongOverload.lean", "quote(uint256,address,uint256)<=arg[2]", refuse=True)
    # Without the guard the law alone must not prove a constant cap.
    src.write_text(SOURCE.replace("    require (maximum ≤ 100)\n", ""))
    prove(src, folder / "Unbounded.lean", LAW, refuse=True)
    print("Verified guarded reply bound. Rejected wrong argument, wrong overload and missing guard.")
    if linked:
        # The direct-read package admits arbitrary uint256 inputs. Use the
        # word ceiling to check the history lift, not the guarded bound above.
        package = folder / "package"
        subprocess.run([*CLI, "build", src, package, *ENGINE, "--trust", "native"], check=True)
        prove(src, folder / "History.lean", LAW, 2**256-1, package)
        print("Verified supported histories of the unguarded client at the uint256 ceiling.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--linked", action="store_true", help="also build and recheck an unguarded package")
    validate()
    with TemporaryDirectory() as tmp:
        run(Path(tmp), parser.parse_args().linked)
