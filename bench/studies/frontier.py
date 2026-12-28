"""Compare optimizer settings against both pinned 3pool histories.

Run from the repository root with no arguments to vary one setting at
a time, with --cross to combine settings, or with a list of settings such
as width=128,byte_price=2.75. These are candidate measurements. Only the
separate verified package benchmark can publish gas figures.
"""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import core_gas as gas
import core_packages as packages
import core_pools as pools
import run


def measure(rpc, world, init, budget):
    costs, receipts = [], []
    for key, history in [("all", pools.pool), ("busy", pools.busy)]:
        trial = pools.replay(rpc, world, history, init)
        if trial.history_digest() != budget[key]["historySha256"]:
            raise ValueError(f"{key} requests or observations differ from {budget['commit']}")
        deployed = trial.gas["deployment"]
        if not costs:
            costs.extend([deployed, sum(trial.gas[tag] for tag, ok, *_ in trial.rows if ok)])
        elif deployed != costs[0]:
            raise ValueError("deployment price changed between histories")
        calls = [trial.gas[tag] for tag, *_ in trial.rows]
        costs.append(sum(calls))
        receipts.extend(calls)
    return tuple(costs), receipts


def comparison(cost, baseline):
    delta = [x-y for x, y in zip(cost, baseline, strict=True)]
    if not any(delta):
        return "same"
    if max(delta) <= 0:
        return "better"
    if min(delta) >= 0:
        return "worse"
    return "tradeoff"


def main(options):
    budget = json.loads(packages.POOL_BUDGET.read_text())
    run.toolchain.activate()
    world = pools.world()
    seen = {}
    print(f"{'options':35} {'deployment':>11} {'success':>10} {'all':>10} {'busy':>10}   vs default   dearer   max rise")
    with run.chain.anvil("--steps-tracing") as rpc:
        run.check_gas_schedule(rpc)
        for setting in ["", *options]:
            place = "tree:.,packing=true" + ("," + setting if setting else "")
            init, _ = gas.image(place, gas.SOURCES["pool"])
            if init not in seen:
                seen[init] = measure(rpc, world, init, budget)
            cost, receipts = seen[init]
            if not setting:
                baseline, original = cost, receipts
            # The history digests also pin the order of requests on the two fresh pools.
            rises = [x - y for x, y in zip(receipts, original, strict=True) if x > y]
            print(f"{setting or 'default':35} {cost[0]:11,} {cost[1]:10,} {cost[2]:10,} {cost[3]:10,}"
                  f"   {comparison(cost, baseline):10} {len(rises):8} {max(rises, default=0):10,}", flush=True)


if __name__ == "__main__":
    prices = [f"byte_price={p}" for p in (1.08, 2, 2.5, 2.75, 3.25, 3.5, 4, 6, 10, 16)]
    switches = ["adjoin=false", "order_calls=false", "void_returns=false", "results=1", "results=3",
                "results=4", "results=6", "width=12", "width=96", "aliases=false", "sparse=false", "forward=false"]
    if sys.argv[1:] == ["--cross"]:
        variants = ["", ",byte_price=2.75", ",byte_price=2.5", ",results=3", ",results=3,byte_price=2.75"]
        main([f"width={w}{variant}" for w in (32, 64, 96, 128) for variant in variants])
    else:
        main(sys.argv[1:] or prices + switches)
