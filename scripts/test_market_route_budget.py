"""Meter a routed Market lookup independently of the fee charged by the price kernel."""
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from test_market_imports import FEE, PROGRAM, imports, market_fee, ws
from test_market_route_guard import PRELUDE, ROOT, fixture, lake_build, literal, market


PREFIX = "IR.Auto.ServiceRouteBudget"
FRAME = "IR.Auto.ServiceRouteFrame"


def graph():
    assert not {FEE, PROGRAM} & imports(PREFIX)
    assert {"IR.Auto.ServiceBudget", "IR.Auto.ServiceTimedFunding", "IR.Auto.ServiceReadBudget",
            "IR.Auto.ServiceRouteGuard", "IR.Auto.ServiceHopTiming", "IR.Auto.Remote.Reserve"} <= imports(PREFIX)
    assert {FEE, PROGRAM, PREFIX} <= imports(FRAME)
    assert PREFIX not in imports("IR.Auto.ServiceRouteTiming")


def replay():
    # The real helper is followed by a minimal continuation that returns
    # the address without further external calls or memory expansion.
    image = market.Image()
    image.emit("0 TLOAD @reject JUMPI STOP reject: DEST 0 0 REVERT")
    market.helpers(image.emit, dict(transfer=0xa9059cbb, transferFrom=0x23b872dd, factory=0x06f2bf62))
    image.emit("reply: DEST 0 STORE 32 0 RETURN")
    source = "import FormalEVM." + PREFIX + "\n" + PRELUDE + fixture(997) + fixture(998)
    source += literal("lookupCode", "EVM.Bytes", image.link())
    source += f"""
def cold (gas : Nat) :=
  let j : State :=
    {{ledger := {{state := {{current := fun _ _ => 400}},
                    code := fun a => if a = 400 then response else lookupCode}}}}
  let p : Process :=
    {{env := ⟨200,200,100,0,[],gas,false⟩, journal := j,
     cpu := ⟨{image.labels["find"]},[77,{image.labels["reply"]}],[]⟩}}
  (eval j p).map fun o => (o.exit,o.gasLeft,o.observed.length)

-- A 16-gas registry, then JUMPDEST, PUSH0, MSTORE, PUSH1, PUSH0, RETURN.
def limit := ServiceStaticGas.searchBudget (some (16,16)) 11
#guard cold limit = some (.returned (EVM.write 32 4),0,1)
#guard cold (limit-1) = some (.exception,0,1)
#guard cold (limit+1) = some (.returned (EVM.write 32 4),1,1)
-- An unmetered child can consume the full EIP-150 grant.
#guard ServiceStaticGas.searchBudget none 11 = 2146 + 2602 + 64 * (65 + 11)
"""
    lake_build.build("FormalEVM." + PREFIX, stdout=subprocess.DEVNULL)
    lake_build.run(ROOT, "env", "lean", "--trust=0", "--stdin", input=source, text=True, check=True)


def invalidation():
    """Check Lake's own decisions on a private copy of the warm workspace."""
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=work) as tmp:
        root = Path(tmp)
        ws._sources(root, market=True)
        ws._seed(root)

        def check(name, stale=None):
            result = subprocess.run(["lake", "--no-build", "build", "FormalEVM." + name], cwd=root,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            if stale:
                assert result.returncode and "out-of-date" in result.stdout, result.stdout
                assert "Building FormalEVM." + stale in result.stdout, result.stdout
            else:
                assert not result.returncode, result.stdout

        check(FRAME)
        market_fee.configure(root, (998, 1000), (997, 1000))
        check(PREFIX)
        check(FRAME, stale=FEE)
        with (root / "FormalEVM/IR/Auto/Remote/Reserve.lean").open("a") as out:
            out.write("\n-- Recheck EIP-150 funding\n")
        check(PREFIX, stale="IR.Auto.Remote.Reserve")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", action="store_true", help="check invalidation on a warm ServiceRouteFrame build")
    args = parser.parse_args()
    graph()
    replay()
    if args.lake:
        invalidation()
    print("Market route budget checked independently at 997/1000 and 998/1000")
