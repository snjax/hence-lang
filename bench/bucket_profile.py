"""Tune compact gated tables on Cancun traces and replay the exact same transactions."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path

from bucket_tail import bucket, check_routers, curve, exchange_run, router, v1

OUT = Path(__file__).with_name("results") / "bucket-profile.json"


def selector(data):
    return int.from_bytes(bytes.fromhex(data[2:10]).ljust(4, b"\0"), "big")


def table(name, build, methods, arms, fallback=None):
    """Compute and check a new prefix that preserves the original physical landings."""
    code, labels, mode = build
    tags = {tag: n for n, (tag, *_) in methods.items()}
    targets = {tag: labels.get(n + ".landing", labels[n]) for tag, n in tags.items()}
    receive = labels[fallback] if fallback else None
    counts = Counter(tag for row in arms for tag in row)
    tuned = bucket.tune(code, targets, receive, mode, counts, compact_tail=True)
    assert tuned.targets == targets and receive == tuned.fallback
    assert len(code) == len(tuned.code) and code[tuned.size:] == tuned.code[tuned.size:]
    ranked = {tags[tag]: methods[tags[tag]] for tag in tuned.targets}
    old, new = name + "Compact", name + "Profile"
    proof = router(old, methods, build, fallback)
    proof += router(new, ranked, (tuned.code, labels, tuned.mode), fallback)
    proof += f"""
example : {old}.plan.methods.Perm {new}.plan.methods := by native_decide
example : {old}.plan.fallback = {new}.plan.fallback := by native_decide
example : {old}.code.drop {tuned.size} = {new}.code.drop {tuned.size} := by native_decide
"""
    before = bucket.sample_costs(targets, receive, mode, counts)
    after = bucket.sample_costs(tuned.targets, receive, tuned.mode, counts)
    # Group pricing depends on a zero-padded selector, even for fallback.
    for namespace, prices in ((old, before), (new, after)):
        proof += f"""
example : List.map (fun t => IR.GatedBucket.cost {namespace}.plan ⟨EVM.write 4 t, 0⟩)
    {list(prices)} = {list(prices.values())} := by native_decide
"""
    saved = {k: before[k] - after[k] for k in counts}
    result = {
        "runtimeBytes": len(code), "prefixBudget": tuned.size,
        "compact": {"mode": mode, "sha256": hashlib.sha256(code).hexdigest()},
        "profile": {"mode": tuned.mode, "sha256": hashlib.sha256(tuned.code).hexdigest()},
        "entries": sum(counts.values()),
        "changedDispatches": [
            {"method": tags.get(tag, f"0x{tag:08x}"), "count": counts[tag], "savedEach": saved[tag]}
            for tag in sorted(counts) if saved[tag]],
    }
    return tuned.code, saved, result, proof


def history(arms, saved, prices, receipts):
    """Assert the predicted difference against every receipt, including failed transactions."""
    assert prices[0] >= prices[1]
    rows = []
    for tags, (label, ok, gas, tuned) in zip(arms, receipts, strict=True):
        predicted = sum(saved[tag] for tag in tags)
        assert gas - tuned == predicted, (label, tags, gas, tuned, predicted)
        rows.append((ok, gas, tuned))

    def summary(group):
        a = sum(x for _, x, _ in group)
        b = sum(y for _, _, y in group)
        return {"n": len(group), "compact": a, "profile": b, "saved": a-b,
                "cheaper": sum(x > y for _, x, y in group), "costlier": sum(x < y for _, x, y in group)}

    return {"create": dict(zip(("compact", "profile"), prices, strict=True)),
            "success": summary([r for r in rows if r[0]]),
            "revert": summary([r for r in rows if not r[0]]), "calls": summary(rows)}


def market():
    source = (v1.toolchain.ROOT / "examples/historical/ExchangeActions.hence").read_text()
    plan, = v1.market.trade_plans([source])
    build = v1.market.link_runtime(plan, compact_tail=True)
    with v1.chain.anvil() as rpc:
        v1.check_gas_schedule(rpc)
        _, token, common = v1.images(rpc)
        common["users"] = rpc.call("eth_accounts")[:3]
        a, deployment = exchange_run(rpc, common, token, build[0])
        grouped = {"exchanges": [], "factory": []}
        for index, (tx, observed, _, nested) in enumerate(a.evidence):
            inner = [selector(data) for _, _, to, data, *_ in nested if int(to, 16) in a.p]
            if int(tx["to"], 16) in a.p:
                grouped["exchanges"].append((index, observed[0], [selector(tx["data"]), *inner]))
            elif inner:
                assert int(tx["to"], 16) == a.f
                grouped["factory"].append((index, observed[0], inner))
        arms = [row for entries in grouped.values() for _, _, row in entries]
        candidate, saved, result, proof = table("Market", build, v1.market.entries(plan), arms, "receive")
        b, other = exchange_run(rpc, common, token, candidate)
    assert (a.probes, a.evidence) == (b.probes, b.evidence)
    assert [r[:-1] for r in a.rows] == [r[:-1] for r in b.rows]
    for name, entries in grouped.items():
        receipts = [(a.rows[i][:3], ok, a.rows[i][-1], b.rows[i][-1]) for i, ok, _ in entries]
        result[name] = history([row for _, _, row in entries], saved, (deployment, other), receipts)
    return result, proof


def pool():
    build = curve.poolgen.runtime(compact_tail=True)
    for mode in ("pool", "linked"):
        a = curve.run(mode, build[0])
        steps = a[3]
        requests = [[selector(s["trace"]["input"])] for s in steps.values()]
        if mode == "pool":
            arms = requests
            tuned, saved, result, proof = table("ThreePool", build, curve.poolgen.catalogue()[0], arms)
        else:
            assert arms == requests
        b = curve.run(mode, tuned)
        assert a[1:] == b[1:] and a[0]["tokens"] == b[0]["tokens"]
        prices = a[0]["deployment"], b[0]["deployment"]
        rows = [(k, s["success"], a[0]["calls"][k], b[0]["calls"][k]) for k, s in steps.items()]
        result[mode] = history(arms, saved, prices, rows)
    return result, proof


def compare():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    version = v1.toolchain.activate()["anvil"]
    exchange, x = market()
    pool_result, y = pool()
    check_routers(x + y)
    return {"anvil": version, "hardfork": "Cancun",
            "routerCheck": "GatedBucket.check and costs, method permutation, fallback and suffix equality via native_decide",
            "market": exchange, "threePool": pool_result}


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
