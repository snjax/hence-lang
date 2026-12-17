"""Compare methods of pinned project images against each compiler's lowest call total."""
import argparse
import csv
import json
from pathlib import Path

BASE = Path(__file__).resolve().parent / "results" / "project_market"
KEYS = ("index", "group", "role", "method", "ok", "children", "logs")


def rows(directory, name):
    with (directory / f"{name}.tsv").open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def references(directory, *, frontier=False):
    """Allow the full base Cartesian product and holdout's pinned pairs."""
    gas, settings = rows(directory, "gas"), rows(directory, "settings")
    if frontier and directory == BASE:
        settings = [dict(r, image=r["pair"]) for r in rows(directory / "frontier", "settings")]
        for receipt in rows(directory / "frontier", "receipts"):
            for row in gas:
                row[receipt["pair"]] = receipt[row["index"]]
    best = [min((row for row in settings if row["client"].startswith(comp + "/")
                 and row["token"].startswith(comp + "/")), key=lambda row: int(row["calls"]))
            for comp in ("solc", "solar", "lithe")]
    return gas, best


def report(directory, *, entry=False, memory=False, packed=False, stack=False, sized=False):
    stack = stack or sized
    packed = packed or stack
    memory = memory or packed
    # One measured binary pair per compiler and workload, even for losing methods.
    gas, best = references(directory, frontier=entry or memory)
    layouts = ("compact", "topic", "entry") if entry else ("compact", "topic")
    if memory:
        layouts += ("guard-topic", "memory-topic", "guard", "memory")
    if packed:
        layouts += ("packed-topic", "packed")
    if stack:
        layouts += ("stack-topic", "stack")
    if sized:
        layouts += ("sized",)
        old, new = (json.loads((directory / label / "inputs.json").read_text()) for label in ("stack", "sized"))
        left, = old["images"].values()
        right, = new["images"].values()
        if left["provider1"] != right["provider1"] or old["forecasts"] != new["forecasts"]:
            raise ValueError(f"{directory} provider or forecast changed for sized")
    for before, after in (("guard", "memory"), ("memory", "packed"), ("packed", "stack")):
        if after not in layouts:
            continue
        for suffix in ("", "-topic"):
            prior, newer = [json.loads((directory / (label + suffix) / "inputs.json").read_text())
                            for label in (before, after)]
            old, = prior["images"].values()
            new, = newer["images"].values()
            if old["client"] != new["client"] or prior["forecasts"] != newer["forecasts"]:
                raise ValueError(f"{directory} client or forecast differs for {after}{suffix}")
            if new["provider1"]["runtime"]["bytes"] >= old["provider1"]["runtime"]["bytes"]:
                raise ValueError(f"{directory} {after}{suffix} did not reduce the provider runtime")
    for layout in layouts:
        extra, = rows(directory / layout, "settings")
        best.append(extra)
        name = extra["image"]
        for row, other in zip(gas, rows(directory / layout, "gas"), strict=True):
            if any(row[k] != other[k] for k in KEYS):
                raise ValueError(f"{directory} {layout} receipt {row['index']} differs")
            row[name] = other[name]
    for image in best:
        name = image["image"]
        deploy = sum(int(r[name]) for r in gas if r["method"] == "constructor")
        total = sum(int(r[name]) for r in gas)
        if (deploy, total-deploy, total) != tuple(int(image[k]) for k in ("deploy", "calls", "total")):
            raise ValueError(f"{directory} {name} inconsistent settings")
    cols = [e["image"] for e in best]
    groups = {}
    for row in gas:
        delta = int(row["MarketTopic"]) - int(row["MarketLeanOps"])
        expected = -3 if row["method"] == "approve" and row["ok"] == "True" else 0
        if delta != expected:
            raise ValueError(f"{directory} unexpected topic delta {delta} on receipt {row['index']}")
        if memory:
            for suffix in ("", "Topic"):
                savings = int(row["MarketGuard" + suffix]) - int(row["MarketMemory" + suffix])
                if savings < 0:
                    raise ValueError(f"{directory} MSIZE regression on receipt {row['index']}")
        if stack and any(int(row["MarketStack" + s]) > int(row["MarketPacked" + s]) for s in ("", "Topic")):
            raise ValueError(f"{directory} stack regression on receipt {row['index']}")
        if sized and int(row["MarketSized"]) > int(row["MarketStack"]):
            raise ValueError(f"{directory} merged header regression on receipt {row['index']}")
        key = row["group"], row["method"], row["ok"]
        groups.setdefault(key, []).append(row)
    print(directory.relative_to(BASE.parent))
    print("group", "method", "ok", "count", *cols, *(f"losses/{name}" for name in cols[:3]), sep="\t")
    for key, group in sorted(groups.items()):
        counts = [sum(int(r[cols[-1]]) > int(r[name]) for r in group) for name in cols[:3]]
        print(*key, len(group), *(sum(int(r[name]) for r in group) for name in cols), *counts, sep="\t")
    for field in ("deploy", "calls", "total"):
        print(field, "", "", "", *(r[field] for r in best), sep="\t")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--entry", action="store_true",
                        help="include MarketEntry and select base competitors from the Cartesian product")
    parser.add_argument("--memory", action="store_true",
                        help="include the pair memory profiles and compare MarketMemory by method")
    parser.add_argument("--packed", action="store_true",
                        help="include packed selectors and compare MarketPacked by method")
    parser.add_argument("--stack", action="store_true",
                        help="compare stack windows with packed entry per receipt and method")
    parser.add_argument("--sized", action="store_true",
                        help="compare the merged length check and word return with the stack profile")
    args = parser.parse_args()
    for path in (BASE, BASE / "holdout"):
        report(path, entry=args.entry, memory=args.memory, packed=args.packed, stack=args.stack, sized=args.sized)
