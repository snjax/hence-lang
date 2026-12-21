"""Read the committed Anvil receipts. Run with --write to refresh the Markdown tables."""
import csv
import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "bench/results"
GUIDE = ROOT / "docs/gas.md"
COMPILERS = ("fixed", "solc", "solar", "lithe")
WORKLOADS = {
    "Token": "token_compilers/strict",
    "MeasuredMarket": "measured_compilers",
    "DistinctMarket": "distinct_compilers",
    "QuotedMarket": "quoted_compilers",
    "LiquidityMarket": "liquidity_compilers",
    "PoolShares": "pool_shares_compilers",
    "SharePool": "share_pool_compilers/strict",
    "Pool + tokens": "project_pool/holdout",
}


def read(path):
    with path.open() as src:
        return list(csv.DictReader(src, delimiter="\t"))


class Run:
    def __init__(self, folder):
        self.folder = folder
        settings = read(RESULTS / folder / "settings.tsv")
        rows = read(RESULTS / folder / "gas.tsv")
        self.project = "group" in rows[0]
        if self.project:
            self.deploy = [r for r in rows if r["group"].startswith("deploy")]
            self.calls = [r for r in rows if r["group"] in {"market", "direct"}]
            key = "client"
        else:
            self.deploy = rows[:1]
            # Exclude per-method and per-status subtotals appended to the receipt log.
            self.calls = [r for r in rows[1:] if r.get("case") != "sum"
                          and r["method"] != "calls" and r["status"] in {"ok", "revert"}]
            key = "setting"
        for s in settings:
            dep = sum(int(r[s["image"]]) for r in self.deploy)
            calls = sum(int(r[s["image"]]) for r in self.calls)
            if (dep, calls, dep + calls) != tuple(int(s[k]) for k in ("deploy", "calls", "total")):
                raise ValueError(f"Receipt mismatch in {folder} for {s['image']}")
        # Optimize one objective for all four compilers. Keep this image for every row.
        self.images = [min((s for s in settings if s[key].split("/")[0] == compiler),
                           key=lambda s: int(s["total"]))["image"] for compiler in COMPILERS]

    def totals(self, rows):
        return [sum(int(r[i]) for r in rows) for i in self.images]

    def line(self, label, rows):
        values = self.totals(rows)
        if not rows:
            raise ValueError(label)
        cells = [f"**{x:,}**" if x == min(values) else f"{x:,}" for x in values]
        return "| " + " | ".join([label, *cells]) + " |"

    def summary(self):
        return [self.line("Deploy", self.deploy),
                self.line(f"{len(self.calls)} calls", self.calls),
                self.line("Total", self.deploy + self.calls)]

    def selected(self):
        # Use actual indices in the held-out trace, not per-method minima.
        labels = {("coinX", "constructor"): "Deploy X", ("coinY", "constructor"): "Deploy Y",
                  ("pool", "constructor"): "Deploy pool", ("coinX", "approve"): "Approve X",
                  ("coinX", "transfer"): "Transfer X", ("pool", "addLiquidity"): "Add liquidity",
                  ("pool", "quoteX"): "Quote X", ("pool", "sellX"): "Swap X",
                  ("pool", "removeLiquidity"): "Remove liquidity"}
        by_index = {int(r["index"]): r for r in self.deploy + self.calls}
        for index in (1, 2, 3, 4, 5, 16, 31, 32, 34, 44):
            r = by_index[index]
            label = labels[r["role"], r["method"]]
            yield self.line(label + (" · revert" if r["ok"] == "False" else ""), [r])


def table(label, lines):
    return "\n".join([f"| {label} | Hence | solc | Solar | Lithe |", "|---|---:|---:|---:|---:|", *lines])


def book_table():
    """Check both histories against the source, saved measurements and raw competitor receipts."""
    base = RESULTS / "token_compilers"
    default, deploy, guided = (json.loads((base / "book" / (name + ".json")).read_bytes())
                               for name in ("default", "deploy", "guided"))
    digest = hashlib.sha256((ROOT / "examples/fixed/Token.hence").read_bytes()).hexdigest()
    if guided != default or any(item["source_sha256"] != digest for item in (default, deploy)):
        raise ValueError("Remeasure the source account book and check the strict forecast")
    histories = json.loads((base / "mixed/inputs.json").read_bytes())["histories"]
    settings = read(base / "strict/settings.tsv")
    images = {s["image"]: s["setting"].split("/")[0] for s in settings if s["image"] != "v00"}
    lines = ["| Gas | Default | `--expected-calls 0` | Best Solar |", "|---|---:|---:|---:|"]
    for name, path in (("strict", "strict/gas.tsv"), ("positive", "mixed/positive.tsv")):
        rows = [r for r in read(base / path) if r["case"] != "sum"]
        if len(rows) != 48 or rows[0]["method"] != "constructor":
            raise ValueError(f"Expected deployment and 47 calls on {name}")
        price = {}
        for image in images:
            start = int(rows[0][image])
            calls = sum(int(row[image]) for row in rows[1:])
            price[image] = dict(deployment=start, calls=calls, total=start + calls)
        records = [item["workloads"][name] for item in (default, deploy)]
        for record in records:
            if (record["history_sha256"] != histories[name]
                    or record["success"] + record["revert"] != record["calls"]
                    or record["deployment"] + record["calls"] != record["total"]):
                raise ValueError(f"Stale account book totals on {name}")
        for metric, title in (("deployment", "Deploy"), ("calls", "47 calls"), ("total", "deploy and call")):
            for family in COMPILERS[1:]:
                best = min((i for i in images if images[i] == family), key=lambda i: price[i][metric])
                gas = price[best][metric]
                for record in records:
                    if record["competitors"][family][metric] != dict(
                            image=best, gas=gas, hence_minus_best=record[metric] - gas):
                        raise ValueError(f"Stale {family} {metric} comparison on {name}")
            if metric == "deployment" and name != "strict":
                if any(r[metric] != item["workloads"]["strict"][metric]
                       for r, item in zip(records, (default, deploy))):
                    raise ValueError("The two histories priced different deployments")
                continue
            label = title if metric == "deployment" else f"{name.capitalize()}, {title}"
            values = [r[metric] for r in records] + [records[0]["competitors"]["solar"][metric]["gas"]]
            cells = [f"**{x:,}**" if x == min(values) else f"{x:,}" for x in values]
            lines.append("| " + " | ".join([label, *cells]) + " |")
    return "\n".join(lines)


def tables():
    runs = {k: Run(v) for k, v in WORKLOADS.items()}
    pool, token = runs["Pool + tokens"], runs["Token"]
    groups = []
    for group, title in (("direct", "Token calls"), ("market", "Pool calls")):
        rows = [r for r in pool.calls if r["group"] == group]
        groups.append(pool.line(f"{title} ({len(rows)})", rows))
    tx = [token.line("`" + r["case"] + "`" + (" · revert" if r["status"] == "revert" else ""), [r])
          for r in token.calls if r["case"] in {
              "transfer.new", "transfer.existing", "transfer.self", "transfer.zero", "transfer.insufficient",
              "approve.finite", "approve.change", "transferFrom.partial", "transferFrom.infinite", "balance.initial"}]
    matrix, images = [], []
    for title, run in runs.items():
        for label in run.summary():
            matrix.append(label.replace("| ", f"| {title} · ", 1))
        links = f"[{title}](../bench/results/{run.folder}/gas.tsv) · [settings](../bench/results/{run.folder}/settings.tsv)"
        images.append("| " + " | ".join([links, *run.images]) + " |")
    selected = list(pool.selected())
    hence, solc, *_ = pool.totals(pool.deploy + pool.calls)
    return {
        "saving": f"{1 - hence / solc:.1%}",
        "home": table("Transaction", selected + pool.summary()),
        "pool": table("Transaction", selected + groups + pool.summary()),
        "token": table("Transaction", [token.summary()[0], *tx, *token.summary()[1:]]),
        "book": book_table(),
        "matrix": table("Workload", matrix),
        "images": table("Receipts and builds", images),
    }


def checked_tables(write=False):
    data = tables()
    text = updated = GUIDE.read_text()
    for key in ("pool", "token", "book", "matrix", "images"):
        updated, count = re.subn(rf"(<!-- {key} -->\n).*?(?=\n<!-- end -->)",
                                 lambda m: m[1] + data[key], updated, flags=re.S)
        if count != 1:
            raise ValueError(f"Missing or duplicate {key} table in {GUIDE}")
    if write:
        GUIDE.write_text(updated)
    elif updated != text:
        raise ValueError("Stale gas table. Review receipts and run python3 website/gas.py --write")
    return data


if __name__ == "__main__":
    checked_tables(sys.argv[1:] == ["--write"])
