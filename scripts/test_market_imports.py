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
    "Exchange.PriceKernel", "Exchange.PriceExit",
    "Market.Request", "IR.Auto.ServicePerform", "Exchange.Proportion", "Market.Proportion",
)
LEDGERS = (
    "Market.Liquidity.Seed", "IR.Auto.ServiceLiquidityPath", "IR.Auto.ServiceSeed", "IR.Auto.ServiceFirstIssue",
    "IR.Auto.ServiceRouteGuard",
    "IR.Auto.ServiceBudget", "IR.Auto.ServiceReadBudget", "IR.Auto.ServiceRouteBudget",
    "IR.Auto.ServiceJournal", "IR.Auto.ServiceTopology", "IR.Auto.ServiceRoots",
    "IR.Auto.TokenPeers", "IR.Auto.TokenOrigins", "IR.Auto.ServiceUniversal",
    "IR.Auto.Batch.JournalWhole", "IR.Auto.Batch.ForecastSeries",
    "IR.Auto.ServiceEther", "IR.Auto.ServicePeerCall", "IR.Auto.ServiceCollector",
    "IR.Auto.ServicePaymentReturn", "IR.Auto.ServiceLiquidityPay",
    "IR.Auto.ServicePaymentResult", "IR.Auto.ServiceTransferFailure", "IR.Auto.ServiceCallWordResult",
)
FEE = "DSL.Exchange.Fee"
PROGRAM = "DSL.Exchange.Program"
CHECK = "DSL.Exchange.Full"


@cache
def imports(name):
    src = ws.ROOT / "Hence" / Path(*name.split(".")).with_suffix(".lean")
    deps = re.findall(r"^\s*(?:public\s+)?import\s+Hence\.([.\w]+)", src.read_text(), re.M)
    return {name}.union(*(imports(dep) for dep in deps))


def graph():
    for name in (*UNRELATED, *LEDGERS):
        assert not {FEE, "DSL.Exchange.Source", "DSL.Exchange.Actions"} & imports(name), name
    for name in ("Market.PeerCall", "Market.Request", "Market.FindReturn"):
        assert "DSL.Exchange.Interfaces" in imports(name), name
    for name in ("Exchange.Price", "Market.Proportion"):
        assert "Exchange.Push" in imports(name), name
    # The block proof and the expansion of DSL guards can run in parallel.
    for name in ("Exchange.Price", "IR.Auto.QuoteReplay"):
        assert {FEE, "DSL.Exchange.Rate", "Exchange.PriceKernel", "Exchange.PriceExit"} <= imports(name)
        assert "DSL.Exchange.Price" not in imports(name)
    for name in ("DSL.Exchange.Extended", "DSL.Exchange.Liquidity.Terms"):
        assert {FEE, PROGRAM} <= imports(name) and CHECK not in imports(name), name
    for name in ("Market.Replay", "Market.StateHistory", "Market.RootInputs", "Market.NetworkForecast"):
        assert {FEE, PROGRAM, CHECK, "DSL.Exchange.Source", "DSL.LP.Source",
                "DSL.Exchange.Price", "DSL.Exchange.Quote", "Exchange.Price",
                "IR.Auto.ServicePayEth", "IR.Auto.ServiceProportion",
                *(set(UNRELATED) - {"Market.Proportion"})} <= imports(name), name
    forecast = imports("Market.NetworkForecast")
    assert {"IR.Auto.ServicePrefixes", "Market.Network", "Market.Selection"} <= forecast
    assert "Market.NextProgress" not in forecast
    print(f"Market imports OK: {len(UNRELATED) + len(LEDGERS)} fee-independent modules, both translations retained")


def reprice(root):
    """Check the new source against both linked price routines and eight stale operands."""
    import sys
    sys.path.insert(0, str(ws.ROOT / "backend"))
    from price import Image, emit

    def routines(net, scale):
        image = Image()
        image.emit("reject: DEST 0 0 REVERT")
        emit(image, net=net, scale=scale)
        image.emit("reply: DEST 0 STORE 32 0 RETURN")
        return image.link(), image.labels

    code, labels = routines(998, 1000)
    old, old_labels = routines(997, 1000)
    wrong, wrong_labels = routines(997, 1001)
    assert labels == old_labels == wrong_labels and len(old) == len(code) == len(wrong)
    positions = [i for i, (a, b) in enumerate(zip(code, wrong, strict=True)) if a != b]
    assert len(positions) == 8
    source = f"""import Hence.IR.Auto.QuoteReplay
import Hence.DSL.Exchange.Quote
open Hence Exchange.Price
{market_fee.market.literal("compiled", "EVM.Bytes", code)}
{market_fee.market.literal("stale", "EVM.Bytes", old)}
def accepted (bs : EVM.Bytes) : Bool :=
  check bs {labels["priceInput"]} {labels["reject"]} {labels["reply"]} .input &&
  check bs {labels["priceOutput"]} {labels["reject"]} {labels["reply"]} .output
#guard (swapNet, swapScale) == (998, 1000)
example : accepted compiled = true := by decide +kernel
#guard !accepted stale
"""
    for i in positions:
        source += f"#guard !accepted (compiled.set {i} {wrong[i]})\n"
    subprocess.run(["lake", "build", "Hence.IR.Auto.QuoteReplay",
                    "Hence.DSL.Exchange.Quote"], cwd=root, check=True)
    subprocess.run(["lake", "env", "lean", "--trust=0", "--stdin"], cwd=root,
                   input=source, text=True, check=True)
    print("Repriced DSL accepted both new blocks and rejected the old code and 8 single edits")


def lake(rebuild=False):
    # Use a private copy of a warm build. No artifact or trace is changed by
    # the test. Lake itself checks all source inputs including include_str.
    stable = ("Exchange.Factory", "Market.Peer", "IR.Auto.ServicePerform", "Market.Proportion",
              "Exchange.PriceKernel", "Exchange.PriceExit", *LEDGERS)
    work = ws.ROOT / ".work"
    work.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=work) as tmp:
        root = Path(tmp)
        ws._sources(root, market=True)
        ws._seed(root)

        def fresh(*names, stale=None):
            result = subprocess.run(["lake", "--no-build", "build",
                                     *("Hence." + name for name in names)], cwd=root,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            if stale:
                assert result.returncode and "out-of-date" in result.stdout, result.stdout
                assert "Building Hence." + stale in result.stdout, result.stdout
            else:
                assert result.returncode == 0, result.stdout

        fresh(*stable, "DSL.Exchange", "Exchange.Price")
        market_fee.configure(root, (998, 1000), (997, 1000))
        fresh(*stable)
        fresh("Exchange.Price", stale=FEE)
        if rebuild:
            reprice(root)
        abi = root / "Hence/DSL/Exchange/Interfaces.lean"
        with abi.open("a") as f:
            f.write("\n-- invalidate ABI consumers\n")
        fresh("Market.Peer", stale="DSL.Exchange.Interfaces")
    print("Lake checked fee-only and ABI edits in a private workspace")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", action="store_true", help="also check a warm local Lake build")
    parser.add_argument("--reprice", action="store_true", help="also rebuild and test the changed pricing rules")
    args = parser.parse_args()
    graph()
    if args.lake or args.reprice:
        lake(args.reprice)
