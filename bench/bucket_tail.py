"""Replay both aligned table layouts on the same Cancun histories and check their routers."""
import argparse
import hashlib
import json
from pathlib import Path

import v1_market as v1
import three_pool_runtime as curve
import bucket
import regions

OUT = Path(__file__).with_name("results") / "bucket-tail.json"


def router(name, methods, build, fallback=None):
    """Replay the emitted table, including its relocated targets. Corrupt one live entry."""
    runtime, labels, mode = build
    table = ", ".join(f"⟨{tag}, {labels[n]}⟩" for n, (tag, *_) in methods.items())
    first = next(iter(methods.values()))[0]
    index = 11 + bucket.index(mode, first)
    assert runtime[index] != 0
    arm = f"some {labels[fallback]}" if fallback else "none"
    pick = f".{mode}" if isinstance(mode, str) else f".divisor {mode}"
    return f"""
namespace {name}
{regions.image(runtime, 0, packed=True)}
def plan : IR.Bucket.Plan := {{
  mode := {pick}
  methods := [{table}]
  fallback := {arm} }}
example : IR.GatedBucket.check code plan true = true := by native_decide
example : IR.GatedBucket.check (code.set {index} 0) plan true = false := by native_decide
end {name}
"""


def exchange_run(rpc, common, token, code):
    with v1.isolated(rpc):
        info = common.copy()
        run = v1.Market(rpc, info, token, (v1.init(code), code))
        run.run(False)
        pools = info["deployed"]
        assert pools["poolA"]["gas"] == pools["poolB"]["gas"]
        return run, pools["poolA"]["gas"]


def market(images):
    runs, costs = [], []
    with v1.chain.anvil() as rpc:
        v1.check_gas_schedule(rpc)
        _, token, common = v1.images(rpc)
        common["users"] = rpc.call("eth_accounts")[:3]
        for code in images:
            run, cost = exchange_run(rpc, common, token, code)
            runs.append(run)
            costs.append(cost)
    a, b = runs
    assert (a.rows, a.probes, a.evidence) == (b.rows, b.probes, b.evidence)
    # Include transactions to either exchange. Exclude token fixture transactions.
    direct = [r for r, (tx, *_) in zip(a.rows, a.evidence, strict=True) if int(tx["to"], 16) in a.p]
    return report(images, costs, {"exchanges": calls([r[-1] for r in direct])})


def calls(prices):
    return {"transactions": len(prices), "gas": sum(prices)}


def pool(images):
    results = {}
    costs = None
    for mode in ("pool", "linked"):
        a, b = (curve.run(mode, code) for code in images)
        assert a[1:] == b[1:] and a[0]["calls"] == b[0]["calls"] and a[0]["tokens"] == b[0]["tokens"]
        deployment = [a[0]["deployment"], b[0]["deployment"]]
        assert costs is None or deployment == costs
        costs = deployment
        results[mode] = calls(a[0]["calls"].values())
    return report(images, costs, results)


def report(images, costs, histories):
    assert costs[0] > costs[1]
    return {"images": {
        key: {"bytes": len(code), "runtimeSha256": hashlib.sha256(code).hexdigest(), "create": gas}
        for key, code, gas in zip(("default", "compact"), images, costs, strict=True)},
        "savedPerCreate": costs[0] - costs[1], "identicalCalls": histories}


def check_routers(examples):
    lean = """import FormalEVM.IR.GatedBucket
open FormalEVM
set_option maxRecDepth 80000
set_option maxHeartbeats 80000000
"""
    v1.market.fixed._lake("build", "FormalEVM.IR.GatedBucket")
    v1.market.fixed._lake("env", "lean", "--stdin", source=lean + examples)


def compare():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    version = v1.toolchain.activate()["anvil"]
    source = (v1.toolchain.ROOT / "examples/historical/ExchangeActions.fem").read_text()
    plan, = v1.market.trade_plans([source])
    exchanges, pools = [], []
    lean = ""
    for opt, label in [(False, "Default"), (True, "Compact")]:
        x = v1.market.link_runtime(plan, compact_tail=opt)
        y = curve.poolgen.runtime(compact_tail=opt)
        lean += router("Market" + label, v1.market.entries(plan), x, "receive")
        lean += router("ThreePool" + label, curve.poolgen.catalogue()[0], y)
        exchanges.append(x[0])
        pools.append(y[0])
    assert exchanges[0] == v1.hexfile(v1.toolchain.ROOT / "backend/market.runtime.hex")
    check_routers(lean)
    return {"anvil": version, "hardfork": "Cancun", "routerCheck": "GatedBucket.check native_decide",
            "market": market(exchanges), "threePool": pool(pools)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    opts = parser.parse_args()
    result = json.dumps(compare(), indent=2) + "\n"
    if opts.write:
        OUT.write_text(result)
    if opts.check:
        assert OUT.read_text() == result, OUT
    print(result, end="")
