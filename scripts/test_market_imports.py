"""Check which Lean objectives a Market fee edit can and must invalidate."""
import argparse
from functools import cache
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import market_fee
import pool_workspace as ws


# A change to the external ABI itself must still invalidate every consumer.
UNRELATED = (
    "Exchange.Factory", "Market.Peer", "Market.PeerAssembly", "Market.PeerCall",
    "Market.PeerQuote", "Market.Find", "Market.FindReturn", "IR.Auto.ServiceFind",
    "Market.Request", "IR.Auto.ServicePerform", "Exchange.Proportion", "Market.Proportion",
)
FEE = "DSL.Exchange.Fee"
PROGRAM = "DSL.Exchange.Program"
CHECK = "DSL.Exchange.Full"


@cache
def imports(name):
    src = ws.ROOT / "FormalEVM" / Path(*name.split(".")).with_suffix(".lean")
    deps = re.findall(r"^\s*(?:public\s+)?import\s+FormalEVM\.([.\w]+)", src.read_text(), re.M)
    return {name}.union(*(imports(dep) for dep in deps))


def graph():
    for name in UNRELATED:
        assert not {FEE, "DSL.Exchange.Source", "DSL.Exchange.Actions"} & imports(name), name
    for name in ("Market.PeerCall", "Market.Request", "Market.FindReturn"):
        assert "DSL.Exchange.Interfaces" in imports(name), name
    for name in ("Exchange.Price", "Market.Proportion"):
        assert "Exchange.Push" in imports(name), name
    for name in ("DSL.Exchange.Extended", "DSL.Exchange.Liquidity.Terms"):
        assert {FEE, PROGRAM} <= imports(name) and CHECK not in imports(name), name
    for name in ("Market.Replay", "Market.StateHistory", "Market.RootInputs"):
        assert {FEE, PROGRAM, CHECK, "DSL.Exchange.Source", "DSL.LP.Source",
                "Exchange.Price", "IR.Auto.ServicePayEth", *UNRELATED} <= imports(name), name
    print(f"Market imports OK: {len(UNRELATED)} fee-independent modules, both translations retained")


def lake():
    # Use a private copy of a warm build. No artifact or trace is changed by
    # the test. Lake itself checks all source inputs including include_str.
    stable = ("Exchange.Factory", "Market.Peer", "IR.Auto.ServicePerform", "Market.Proportion")
    work = ws.ROOT / ".work"
    work.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=work) as tmp:
        root = Path(tmp)
        ws._sources(root, market=True)
        ws._seed(root)

        def fresh(*names, stale=None):
            result = subprocess.run(["lake", "--no-build", "build",
                                     *("FormalEVM." + name for name in names)], cwd=root,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            if stale:
                assert result.returncode and "out-of-date" in result.stdout, result.stdout
                assert "Building FormalEVM." + stale in result.stdout, result.stdout
            else:
                assert result.returncode == 0, result.stdout

        fresh(*stable, "DSL.Exchange")
        market_fee.configure(root, (998, 1000), (997, 1000))
        fresh(*stable)
        fresh("DSL.Exchange", stale=FEE)
        abi = root / "FormalEVM/DSL/Exchange/Interfaces.lean"
        with abi.open("a") as f:
            f.write("\n-- invalidate ABI consumers\n")
        fresh("Market.Peer", stale="DSL.Exchange.Interfaces")
    print("Lake checked fee-only and ABI edits in a private workspace")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", action="store_true", help="also check a warm local Lake build")
    args = parser.parse_args()
    graph()
    if args.lake:
        lake()
