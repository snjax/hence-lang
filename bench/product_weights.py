"""Replay guarded Product compiler comparisons with and without Fixed call weights."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from auto_compare import digest
from dispatch_volume import REFERENCES, file_json, image, table
from fixed_profile import RESULTS, package
import product
from run import chain, check_gas_schedule, toolchain
from backend import bucket, fixed_dispatch

# Compile each forecast once. Every image sees the same unweighted history
# followed by both periods, including the one it was not optimized for.
WEIGHTS = {
    "swaps": dict(sellX=40, sellY=40, reserveX=9, reserveY=9, supply=2),
    "reads": dict(sellX=4, sellY=4, reserveX=45, reserveY=45, supply=2),
}
FIXED = ("fixed", "uniform", *WEIGHTS)


def periods(trade, views):
    """Real ERC-20 trades with the unlimited approvals from the common history."""
    for name, pairs in (("swaps", 40), ("reads", 4)):
        for i in range(49):
            key = f"{name}.{i:02}"
            if i in (0, 25):
                trade("supply", key, 10, 20)
            if i < pairs:
                trade("sellX", key, 10, 1)
                trade("sellY", key, 20, 1)
            else:
                views(key)


def build(base, report):
    packages = {}
    report["fixed"] = {}
    for label in FIXED:
        path = base / label
        args = dict(expected_calls=None if label == "fixed" else 100, call_weights=WEIGHTS.get(label))
        src, _, abi, init, rt = package("Product", path, False, "fixed", **args)
        product.surface(abi)
        assumptions = file_json(path / "assumptions.json")
        assert assumptions["profile"] == "abi-only" and assumptions["acknowledgement"] == "true-only"
        for key, value in (("source_sha256", src), ("abi_sha256", digest((path / "abi.json").read_bytes())),
                           ("assumptions", assumptions)):
            assert report.setdefault(key, value) == value
        report["fixed"][label] = dict(**args, **image(init, rt), trust=file_json(path / "trust.json"))
        packages[label] = (init, rt)
    assert len(set(packages.values())) == len(FIXED)
    return packages


def check_routes(trial, packages, report):
    """Check compiler predictions against receipts, without using predictions as measurements."""
    tags = {int(trial["tags"][name], 16): name for name in product.METHODS}
    prices = {}
    for label, (_, rt) in packages.items():
        order = fixed_dispatch.linear_order(rt, tags)
        if order:
            layout, mode = "linear", None
        else:
            # Product's default has an absolute table with no collisions.
            layout, order = "absolute", list(tags)
            mode, = [m for m in bucket.MODES if bucket.front(m, rt[11:43], absolute=True) == rt[5:49]]
            assert all(len(g) <= 1 for g in bucket.groups(order, mode, sized_arms=True))
        prices[label] = {name: fixed_dispatch.hits(order, mode, layout, Counter([tag]))
                         for tag, name in tags.items()}
        report["fixed"][label]["dispatch"] = dict(layout=layout, mode=mode, hit_gas=prices[label])
    rows = {k: r for r in trial["measurements"] for k in r["labels"] if k in packages}
    for key, step in trial["cases"].items():
        if step["ok"] and step["target"] == rows["fixed"]["client"]:
            method = step["method"]
            for label, row in rows.items():
                delta = row["gas"][key] - rows["fixed"]["gas"][key]
                assert delta == prices[label][method] - prices["fixed"][method], (key, label, delta)


def groups(trial):
    client = trial["measurements"][0]["client"]
    result = {}
    for key, step in trial["cases"].items():
        period = key.split(".")[1:2]
        if step["target"] != client:
            group = "probe"
        elif period and period[0] in WEIGHTS:
            assert step["ok"]
            group = period[0]
        else:
            group = "history_ok" if step["ok"] else "history_revert"
        result[key] = group
    for key in trial["measurements"][0]["gas"].keys() - result.keys():
        assert key.startswith("deploy.")
        result[key] = "create_control"
    for period, expected in WEIGHTS.items():
        assert Counter(trial["cases"][k]["method"] for k, v in result.items() if v == period) == expected
    assert Counter(result.values()) == dict(history_ok=13, history_revert=27, swaps=100, reads=100,
                                            probe=20, create_control=4)
    return result


def tabulate(trial, report):
    group = groups(trial)
    rows = {label: row for row in trial["measurements"] for label in row["labels"]}
    assert len(rows) == len(FIXED) + 33
    summary = [["image", "runtime_B", "deploy", "history_ok", "history_revert", *WEIGHTS,
                "calls_240", "deploy_and_calls"]]
    totals = {}
    report["images"] = []
    for row in trial["measurements"]:
        assert row["gas"].keys() == group.keys()
        report["images"].append({k: row[k] for k in ("labels", "init_sha256", "runtime_sha256",
                                                     "accepts_extra_constructor_byte")})
    for label, row in rows.items():
        if label in FIXED:
            assert all(report["fixed"][label][k] == row[k] for k in
                       ("init_sha256", "runtime_sha256", "init_bytes", "runtime_bytes"))
            assert row["transient"] == rows["fixed"]["transient"]
            assert row["accepts_extra_constructor_byte"] == rows["fixed"]["accepts_extra_constructor_byte"]
        parts = [sum(gas for k, gas in row["gas"].items() if group[k] == g)
                 for g in ("history_ok", "history_revert", *WEIGHTS)]
        totals[label] = [row["deploy"], *parts, sum(parts), row["deploy"] + sum(parts)]
        summary.append([label, row["runtime_bytes"], *totals[label]])

    # One deployable reference build per compiler and subtotal. Only the
    # individual transaction table may switch images from one call to another.
    refs = {c: [k for k in rows if k.startswith(c + "/")] for c in REFERENCES}
    best = [["metric", *FIXED, *(x for c in refs for x in (c, c + "_image"))]]
    for i, metric in enumerate(summary[0][2:]):
        entry = [metric, *(totals[k][i] for k in FIXED)]
        for candidates in refs.values():
            cost, label = min((totals[k][i], k) for k in candidates)
            entry.extend((cost, label))
        best.append(entry)
    calls = [["transaction", "group", *FIXED, *refs]]
    for key in rows["fixed"]["gas"]:
        def cost(label):
            return rows[label]["gas"][key]
        calls.append([key, group[key], *map(cost, FIXED), *(min(map(cost, ks)) for ks in refs.values())])
    return {"summary.tsv": table(summary), "best.tsv": table(best), "calls.tsv": table(calls)}


def measure(base):
    report = dict(tools=toolchain.activate(), hardfork="Cancun", engine="fixed", trust_policy="native")
    packages = build(base, report)
    extra = {pair: [key] for key, pair in packages.items() if key != "fixed"}
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        trial = product.compare(rpc, base / "fixed", extra=extra, extra_calls=periods)
    report.update(references=trial["references"], peer_sha256=trial["peer_sha256"],
                  probe_runtime_sha256=trial["mock_runtime_sha256"],
                  trial_sha256=digest(json.dumps(trial, sort_keys=True).encode()))
    check_routes(trial, packages, report)
    files = tabulate(trial, report)
    return {**files, "measurements.json": json.dumps(report, indent=2) + "\n"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    with TemporaryDirectory() as tmp:
        files = measure(Path(tmp))
    print(files["best.tsv"], end="")
    for name, data in files.items():
        path = RESULTS / "product_weights" / name
        if args.write:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(data)
        elif path.read_text() != data:
            raise SystemExit(f"measurement differs from {path}")


if __name__ == "__main__":
    main()
