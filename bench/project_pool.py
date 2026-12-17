"""Replay Pool.json from fresh constructors on Cancun, including local LP allowances."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import project_market as pm

OUT = pm.RESULTS / "project_pool"
ROLES = ("coinX", "coinY", "pool")


def check_scope(traced, name, requests):
    """Cover allowance lookups from transactions, reverted children and eth_call probes."""
    keys = set()
    for sender, value, data in requests:
        assert value == 0
        method = traced.tags["0x"+data[:4].hex()].split("(")[0]
        x, y = int.from_bytes(data[4:36], "big"), int.from_bytes(data[36:68], "big")
        keys.add({"allowance": (x, y), "approve": (sender, x), "transferFrom": (x, sender)}[method])
    seen = traced.rows[name].keys()
    assert seen and seen <= keys, (name, seen - keys)
    return dict(observed=len(seen), declared=len(keys))


def exercise(paths, abis):
    with pm.chain.anvil() as rpc:
        pm.check_gas_schedule(rpc)
        history = pm.History(rpc, paths, abis, roles=ROLES)
        traced = pm.ScopeTrace(history, *paths, "SharePool", "Token", True)
        pm.liq.pool.exercise(traced, paths[0], history_only=True, token_package=paths[1])
        assert tuple(history.roles.values()) == ROLES
        x, y, pool = history.roles
        pm.liq.share.transfers(traced, pool, (x, y))
    assert {s["method"] for s in history.steps if s["group"] == "market"} == pm.liq.share.PUBLIC.keys()
    assert any(not s["ok"] and s["children"] for s in history.steps)
    return history, traced


def replay(package):
    metadata = dict(versions=pm.toolchain.activate(), hardfork="Cancun")
    source = pm.EXAMPLES / "Pool.json"
    files = ["Pool.json", *json.loads(source.read_bytes()).values()]
    metadata["sources"] = {f: pm.digest((pm.EXAMPLES / f).read_bytes()) for f in files}
    plan = pm.fixed_project.read(source)
    assert plan.roles == dict.fromkeys(ROLES[:-1], "provider1")
    paths, abis, metadata["project"] = pm.checked_images(package, plan, pm.liq.SHARE)
    history, traced = exercise(paths, abis)
    metadata["keys"] = {name: check_scope(traced, name, requests)
                        for name, requests in ((traced.client, plan.requests),
                                               (traced.provider, plan.peer_requests))}
    keys = ("index", "group", "role", "method", "ok")
    rows = [[*keys, "children", "logs", "Pool"]]
    for step, gas in zip(history.steps, history.gas, strict=True):
        rows.append([*(step[k] for k in keys), len(step["children"]), len(step["logs"]), gas])
    data = "".join(json.dumps(s, sort_keys=True, separators=(",", ":"))+"\n" for s in history.steps)
    with TemporaryDirectory() as tmp:
        log = Path(tmp) / "history.jsonl"
        log.write_text(data)
        workload = pm.fixed_project.fixed_project_history.read(log, ROLES[-1], plan.rules.tokens, plan.indices)
        metadata["history"] = workload.report()
    metadata["stateChecks"] = dict(count=len(history.reads), sha256=pm.digest(json.dumps(
        history.reads, sort_keys=True, separators=(",", ":")).encode()))
    return {"history.jsonl": data, "gas.tsv": pm.tsv(rows),
            "inputs.json": json.dumps(metadata, indent=2, sort_keys=True)+"\n"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    if not __debug__:
        parser.error("assertions must be enabled")
    args = parser.parse_args()
    tables = replay(args.package)
    print(tables["gas.tsv"], end="")
    for name, text in tables.items():
        if args.write:
            OUT.mkdir(parents=True, exist_ok=True)
            (OUT / name).write_text(text)
        if args.check:
            assert (OUT / name).read_bytes() == text.encode(), f"{name} differs"


if __name__ == "__main__":
    main()
