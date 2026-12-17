"""Compare methods of pinned project images against each compiler's lowest call total."""
import csv
from pathlib import Path

BASE = Path(__file__).resolve().parent / "results" / "project_market"
KEYS = ("index", "group", "role", "method", "ok", "children", "logs")


def rows(directory, name):
    with (directory / f"{name}.tsv").open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def report(directory):
    gas, settings = rows(directory, "gas"), rows(directory, "settings")
    # One measured binary pair per compiler and workload, even for losing methods.
    best = [min((row for row in settings if row["client"].startswith(comp + "/")),
                key=lambda row: int(row["calls"])) for comp in ("solc", "solar", "lithe")]
    layouts = ("compact", "topic")
    for layout in layouts:
        extra, = rows(directory / layout, "settings")
        best.append(extra)
        name = extra["image"]
        for row, other in zip(gas, rows(directory / layout, "gas"), strict=True):
            if any(row[k] != other[k] for k in KEYS):
                raise ValueError(f"{directory} {layout} receipt {row['index']} differs")
            row[name] = other[name]
    for entry in best:
        name = entry["image"]
        deploy = sum(int(r[name]) for r in gas if r["method"] == "constructor")
        total = sum(int(r[name]) for r in gas)
        if (deploy, total-deploy, total) != tuple(int(entry[k]) for k in ("deploy", "calls", "total")):
            raise ValueError(f"{directory} {name} inconsistent settings")
    cols = [e["image"] for e in best]
    groups = {}
    for row in gas:
        delta = int(row[cols[-1]]) - int(row[cols[-2]])
        expected = -3 if row["method"] == "approve" and row["ok"] == "True" else 0
        if delta != expected:
            raise ValueError(f"{directory} unexpected topic delta {delta} on receipt {row['index']}")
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
    for path in (BASE, BASE / "holdout"):
        report(path)
