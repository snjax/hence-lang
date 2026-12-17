"""Measure dispatch and reentrancy gates inside individual Cancun call frames."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import project_market as pm
from project_methods import references


def charges(steps):
    """Separate selector dispatch from global ABI checks and transient storage."""
    ops = [s["op"] for s in steps]
    gas = [s["gasCost"] for s in steps]
    start = ops.index("CALLDATALOAD") - 1
    assert ops[start:start+4] == ["PUSH0", "CALLDATALOAD", "PUSH1", "SHR"]
    # A hit branches immediately after selector equality. An index jump or
    # the split of a binary search tree does not terminate the search.
    if ops[start+5:start+13] == ["PUSH1", "DUP3", "MOD", "PUSH1", "ADD", "BYTE", "PC", "ADD"]:
        # The packed arm fuses the selector test with the ABI and value gate.
        # Count PUSH4, XOR, OR less the POP paid by a conventional arm.
        assert ops[start+13:start+19] == ["JUMP", "JUMPDEST", "PUSH4", "XOR", "CALLVALUE", "OR"]
        route = sum(gas[start:start+14]) + gas[start+15] + gas[start+16] + gas[start+18] - 2
    else:
        end = next(i for i in range(start+4, len(ops)) if ops[i] == "JUMPDEST"
                   and ops[i-1] == "JUMPI" and ops[i-3] == "EQ")
        route = sum(gas[start:end])
    lock = write = 0
    for i, op in enumerate(ops):
        if op == "TLOAD":
            assert ops[i-1:i+3] == ["PUSH0", "TLOAD", "PUSH1", "JUMPI"]
            lock += sum(gas[i-1:i+3])
        if op == "TSTORE":
            # Includes set/reset and the local STATICCALL tripwire.
            assert ops[i-2] in ("PUSH0", "PUSH1") and ops[i-1] == "PUSH0"
            write += sum(gas[i-2:i+1])
    return route, lock, write


def trace(rpc, tx):
    steps = rpc.call("debug_traceTransaction", tx, dict(disableMemory=True, disableStack=True,
                                                          disableStorage=True))["structLogs"]
    frames = [[]]
    for step in steps:
        depth = step["depth"]
        assert depth in (1, 2)
        if depth == 2 and step["pc"] == 0:
            frames.append([])
        frames[0 if depth == 1 else -1].append(step)
    return map(charges, frames)


def measure(paths, abi, replay, prices):
    counters = {}
    with pm.chain.anvil() as rpc:
        history = pm.History(rpc, paths, abi)
        for row, price in zip(replay.workload.trace, prices, strict=True):
            tx = dict(data=row["input"], gas=hex(row["gasLimit"]))
            tx["from"] = row["from"]
            if row["type"] == "CREATE":
                init, _ = history.market if row["role"] == history.client else history.token
                tx["data"] = "0x"+init.hex()+row["input"][2:]
            else:
                tx["to"] = row["to"]
            receipt = history.send(tx)
            assert history.steps[-1] == row and history.gas[-1] == price, row["index"]
            if "to" not in tx:
                continue
            for frame, gas in zip([row, *row["children"]], trace(rpc, receipt["transactionHash"]), strict=True):
                part = pm.PARTS[int(history.roles[frame["to"]] != history.client)]
                method = history.methods[frame["input"][:10]]
                counters.setdefault((part, method), Counter())[gas] += 1
    return counters


def report(name, package):
    pm.toolchain.activate()
    plan = pm.fixed_project.read(pm.EXAMPLES / f"{name}.json")
    paths, abi, _ = pm.checked_images(package, plan, pm.liq.MARKET)
    settings = []
    for folder in (pm.OUT, pm.OUT / "holdout"):
        gas, best = references(folder, frontier=True)
        ref, = (r for r in best if r["client"].startswith("solar/"))
        settings.append((folder, ref, [int(r[ref["image"]]) for r in gas]))
    pairs = [(r["client"], r["token"]) for _, r, _ in settings]
    variants = pm.references(paths, abi, pairs, {})
    popen = pm.chain.subprocess.Popen

    def tracing(cmd, **kw):
        if cmd[0] == "anvil":
            cmd = [*cmd, "--steps-tracing"]
        return popen(cmd, **kw)

    print("workload", "image", "part", "method", "frames", "route", "lockRead", "transientWrites", sep="\t")
    with patch.object(pm.chain.subprocess, "Popen", tracing), TemporaryDirectory() as tmp:
        other = tuple(Path(tmp) / part for part in pm.PARTS)
        for d in other:
            d.mkdir()
        for replay, (folder, ref, solar), pair in zip(plan.history.replays, settings, pairs, strict=True):
            for d, name, images in zip(other, pair, variants, strict=True):
                for field, data in zip(("creation", "runtime"), images[name], strict=True):
                    (d / (field+".hex")).write_text(data.hex())
            for key, dirs, prices in ((replay.column, paths, replay.used), (ref["image"], other, solar)):
                counters = measure(dirs, abi, replay, prices)
                for (part, method), counts in sorted(counters.items()):
                    sums = [sum(g[i]*n for g, n in counts.items()) for i in range(3)]
                    print(folder.name, key, part, method, sum(counts.values()), *sums, sep="\t")


def providers(name, package, baseline):
    """Replay the separate direct-token corpus on unmodified project images."""
    pm.toolchain.activate()
    plan = pm.fixed_project.read(pm.EXAMPLES / f"{name}.json")
    paths, abi, _ = pm.checked_images(package, plan, pm.liq.MARKET)
    prior = pm.fixed_project.read(pm.EXAMPLES / "MarketPacked.json")
    old, old_abi, _ = pm.checked_images(baseline, prior, pm.liq.MARKET)
    assert old_abi == abi
    _, best = references(pm.OUT, frontier=True)
    choices = [(r["client"], r["token"]) for r in best]
    variants = pm.references(paths, abi, choices, {})[1]
    images = {r["image"]: variants[r["token"]] for r in best}
    images.update(MarketPacked=pm.code(old[1]))
    images[name] = pm.code(paths[1])
    requests = (pm.tok.OUT / "strict" / "requests.json").read_text()
    columns = []
    saved = None
    for image in images.values():
        with pm.chain.anvil() as rpc:
            pm.tok.check_gas_schedule(rpc)
            rows, costs, history = pm.tok.replay(rpc, *image, abi[1], True, constructor_suffix=False)
        assert pm.tok.requests_json(history) == requests
        pm.tok.tally(rows, costs, history)
        if saved is not None:
            assert saved == (rows, history)
        saved = rows, history
        columns.append(costs)
    data = [row + list(gas) for row, gas in zip(rows, zip(*columns, strict=True), strict=True)]
    print(pm.tsv([["case", "method", "status", *images], *data]), end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("name", choices=("MarketTopic", "MarketEntry", "MarketMemory", "MarketMemoryTopic",
                                         "MarketPacked", "MarketPackedTopic", "MarketStack", "MarketStackTopic", "MarketSized"))
    parser.add_argument("package", type=Path)
    parser.add_argument("--provider-baseline", type=Path,
                        help="run the direct provider corpus against this MarketPacked package")
    if not __debug__:
        parser.error("assertions must be enabled")
    args = parser.parse_args()
    if args.provider_baseline is not None:
        providers(args.name, args.package, args.provider_baseline)
    else:
        report(args.name, args.package)
