"""Check automatically selected joint images against frozen workloads on Cancun."""
import argparse
import json
from pathlib import Path

import project_market as pm
import project_market_holdout as holdout
import project_pool as pp


def measure(name, package):
    versions = pm.toolchain.activate()
    market = name.startswith("Market")
    minimax = name.endswith("Minimax")
    sized = name.endswith("Sized")
    stack = sized or name.endswith("Stack")
    packed = stack or name.endswith("Packed")
    memory = packed or name.endswith("Memory")
    guard = memory or name.endswith("Guard")
    entry = guard or name.endswith("Entry")
    topic = name.endswith("Topic")
    compact = topic or name.endswith("LeanOps")
    folder = pm.OUT if market else pp.OUT
    variant = "minimax" if minimax else ("compact" if compact else "auto")
    client = "fixed/auto" if variant == "auto" else "fixed/auto-" + variant
    token = "fixed/auto"
    if entry:
        variant, token, client = "entry", "fixed/auto+early-topic+header", "fixed/auto-entry"
    if guard:
        variant, client = "guard", "fixed/auto-guard"
    if memory:
        variant, token = "memory", token + "+size-keys"
    if packed:
        variant, token = "packed", token + "+packed"
    if stack:
        variant, token = "stack", token + "+stack"
    if sized:
        variant, client = "sized", "fixed/auto-sized"
    if topic:
        variant, token = "topic", "fixed/auto+early-topic"
    source = pm.EXAMPLES / (name + ".json")
    plan = pm.fixed_project.read(source)
    expected = pm.fixed_project.automatic_profiles(True, minimax=minimax, compact=compact, entry=entry,
                                                   guard=guard, memory=memory, packed=packed, stack=stack, sized=sized)
    if topic:
        expected["providers"]["early_topic"] = True
    if name in ("MarketGuardTopic", "MarketMemoryTopic", "MarketPackedTopic", "MarketStackTopic"):
        variant, client = "guard-topic", "fixed/auto-compact+guard"
        expected["client"]["guard_args"] = True
    if name in ("MarketMemoryTopic", "MarketPackedTopic", "MarketStackTopic"):
        variant, token = "memory-topic", token + "+size-keys"
        expected["providers"]["size_keys"] = True
    if name in ("MarketPackedTopic", "MarketStackTopic"):
        variant, token = "packed-topic", token + "+packed"
        expected["providers"]["packed_entry"] = True
    if name == "MarketStackTopic":
        variant, token = "stack-topic", token + "+stack"
        expected["providers"]["stack_windows"] = True
    assert plan.guided and plan.profiles == expected
    paths, abis, project = pm.checked_images(package, plan, pm.liq.MARKET if market else pm.liq.SHARE)
    assert project["history"]["sha256"] == plan.history.digest
    images = {k: pm.fingerprints(pm.code(d)) for k, d in zip(pm.PARTS, paths, strict=True)}
    runs = [(folder, pm.replay(paths, abis) if market else pp.exercise(paths, abis)[0])]
    if market:
        runs.append((holdout.OUT, holdout.replay(paths, abis, plan.history.addresses)))
    for base, h in runs:
        saved = (base / "history.jsonl").read_bytes()
        assert list(map(json.loads, saved.splitlines())) == h.steps, f"{base} observable history changed"
        groups = dict.fromkeys(pm.GROUPS, 0)
        fields = ("index", "group", "role", "method", "ok")
        rows = [[*fields, "children", "logs", name]]
        for row, gas in zip(h.steps, h.gas, strict=True):
            groups[row["group"]] += gas
            rows.append([*(row[k] for k in fields), len(row["children"]), len(row["logs"]), gas])
        deploy = groups["deployMarket"] + groups["deployToken"]
        total = sum(h.gas)
        summary = [["image", "client", "token", *groups, "deploy", "calls", "total"],
                   [name, client, token, *groups.values(), deploy, total-deploy, total]]
        # Keep measurement independent of the choice to package receipts later.
        meta = dict(images={name: images}, hardfork="Cancun", versions=versions,
                    historySHA256=pm.digest(saved), profileSHA256=plan.history.digest,
                    forecasts=project["history"]["forecasts"], compilerOptions=plan.profiles)
        yield base / variant, {"settings.tsv": pm.tsv(summary), "gas.tsv": pm.tsv(rows),
                               "inputs.json": json.dumps(meta, indent=2, sort_keys=True) + "\n"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("name", choices=("MarketAuto", "PoolAuto", "MarketMinimax", "PoolMinimax",
                                         "MarketLeanOps", "PoolLeanOps", "MarketTopic", "MarketEntry", "MarketGuard", "MarketGuardTopic",
                                         "MarketMemory", "MarketMemoryTopic", "MarketPacked", "MarketPackedTopic",
                                         "MarketStack", "MarketStackTopic", "MarketSized"))
    parser.add_argument("package", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    if not __debug__:
        parser.error("assertions must be enabled")
    args = parser.parse_args()
    for out, data in measure(args.name, args.package):
        print(out, data["settings.tsv"], sep="\n")
        for name, text in data.items():
            if args.write:
                out.mkdir(parents=True, exist_ok=True)
                (out / name).write_text(text)
            if args.check:
                assert (out / name).read_bytes() == text.encode(), f"{name} differs"
