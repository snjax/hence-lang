"""Check committed Anvil receipts. Refresh tables with --write or enforce the beta targets with --qualify."""
import argparse
import csv
from dataclasses import dataclass
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "bench/results"
GUIDE = ROOT / "docs/gas.md"
EVIDENCE = RESULTS / "beta_performance.json"
COMPILERS = ("fixed", "solc", "solar", "lithe")
PROOFS = ("alpha/strict.lean", "alpha/positive.lean", "token/strict.lean", "token/positive.lean", "PoolHeld.lean")
ALPHA = dict(tag="v0.1.0-alpha.2", commit="b02b721f89c32cc1ba2291694c73dd9f36c05df0",
             token="v00", pool="PoolLeanOps")
# Independent of the refreshable beta manifest. Each archive binds the image
# hashes and/or observable histories for the selections in the tagged guide.
TAGGED_INPUTS = {
    "token_compilers/strict/inputs.json": "a14ce9ac54740e4d67f9882588514763a962b2ac04c3a657b89744e43b7cdf79",
    "token_compilers/strict/gas.tsv": "d4ddd068046df21358281b3b872efd18389c7688fa4edd53763cd615d0c067c3",
    "token_compilers/mixed/inputs.json": "f1d15c80275ce10fcf20ea89415fbea833ad39b9d14c20419fb60d36d21d69f3",
    "project_pool/holdout/gas.tsv": "149d3ad8e643d80831054a90081a8dedb1f64a5928ed10a610b0ef5969e7e68b",
    "project_pool/holdout/inputs.json": "21c536c8355698a055fd8d31cc8128ed3cd1902eced038dddfe4fbf3b4756e5f",
}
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


def digests(root, folders):
    return {f"{folder}/{file}": hashlib.sha256((root / folder / file).read_bytes()).hexdigest()
            for folder, names in folders.items() for file in names}


def evidence_inputs(root=RESULTS):
    """Pin individual receipts too. Moving gas between calls can preserve all totals."""
    data = {
        "token_compilers/alpha": ("creation.hex", "runtime.hex", "positive.tsv"),
        "token_compilers/book": ("default.json", "deploy.json", "guided.json", "receipts.tsv"),
        "token_compilers/strict": ("inputs.json", "settings.tsv", "gas.tsv", "requests.json"),
        "token_compilers/mixed": ("inputs.json", "positive.tsv", "positive.json"),
        "project_pool": ("inputs.json", "history.jsonl"),
        "project_pool/compilers": ("inputs.json", "settings.tsv"),
        "project_pool/holdout": ("inputs.json", "settings.tsv", "gas.tsv", "history.jsonl", "PoolLeanOps.json"),
    }
    for folder in (*WORKLOADS.values(), "project_pool/auto", "project_pool/compact", "project_pool/minimax"):
        data.setdefault(folder, ("inputs.json", "settings.tsv", "gas.tsv"))
    return digests(root, data)


def tagged_inputs(folder):
    def checked(name):
        path = f"{folder}/{name}"
        data = (RESULTS / path).read_bytes()
        if hashlib.sha256(data).hexdigest() != TAGGED_INPUTS[path]:
            raise ValueError(f"Stale alpha.2 archive in {path}")
        return data

    if folder + "/gas.tsv" in TAGGED_INPUTS:
        checked("gas.tsv")
    return json.loads(checked("inputs.json"))


def alpha_token():
    strict = tagged_inputs("token_compilers/strict")
    mixed = tagged_inputs("token_compilers/mixed")
    expected = strict["images"][ALPHA["token"]]
    image = []
    for kind in ("creation", "runtime"):
        data = bytes.fromhex((RESULTS / "token_compilers/alpha" / (kind + ".hex")).read_text())
        if hashlib.sha256(data).hexdigest() != expected[kind + "_sha256"]:
            raise ValueError(f"Wrong alpha.2 token {kind} bytes")
        image.append(data)
    return strict, mixed, tuple(image)


def snapshot():
    # These are the files read by the current replay. The alpha metadata
    # records historical source hashes from before the Lean namespace rename.
    # Token.hence is bound independently by book_table and default.json.
    sources = {
        "examples/fixed": ("PoolAuto.json", "PoolLeanOps.json", "PoolMinimax.json",
                           "SharePool.lean", "SharePool.rules", "Token.lean"),
        "bench/fixed_profile": ("Token.sol", "Token.lithe", "PoolShares.sol", "PoolShares.lithe",
                                "SharePool.sol.part", "SharePool.pair.sol.part", "SharePool.lithe.part"),
    }
    return dict(inputsSHA256=evidence_inputs(), sourceInputsSHA256=digests(ROOT, sources), alpha=ALPHA)


def check_evidence():
    saved = json.loads(EVIDENCE.read_bytes())
    for group, actual in snapshot().items():
        expected = saved.get(group)
        if not isinstance(expected, dict):
            raise ValueError(f"Missing beta gas input group {group}")
        if actual != expected:
            changed = [k for k in actual.keys() | expected.keys() if actual.get(k) != expected.get(k)]
            raise ValueError(f"Stale beta gas measurements in {sorted(changed)}")

    proofs = saved.get("proofs", {})
    if set(proofs) != set(PROOFS) or any(
            set(proof) != {"sourceProofSHA256", "reportSHA256"}
            or any(not re.fullmatch("[0-9a-f]{64}", digest) for digest in proof.values())
            for proof in proofs.values()):
        raise ValueError("Incomplete beta gas evidence")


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


@dataclass(frozen=True)
class Price:
    image: str
    size: int
    deployment: int
    paid: tuple[int, ...]
    success: int

    @property
    def calls(self):
        return sum(self.paid)

    @property
    def total(self):
        return self.deployment + self.calls


def price(image, size, deployment, paid, ok):
    if min(size, deployment, *paid) <= 0 or not paid:
        raise ValueError(f"Invalid size or receipt for {image}")
    success = sum(fee for fee, passed in zip(paid, ok, strict=True) if passed)
    return Price(image, size, deployment, tuple(paid), success)


def competition(history, candidate, references, failures, receipts, losses):
    """Keep one Hence program. A rival can optimize separately for each objective."""
    names = {"solc": "solc", "solar": "Solar", "lithe": "Lithe"}

    def row(title, start, calls, images):
        # The table counts losses to one whole-history winner. The detailed
        # report includes every measured build, even if it lost both targets.
        count = 0
        for image in images:
            for name, a, b in zip(receipts, candidate.paid, image.paid, strict=True):
                if a > b:
                    losses.append(f"{history} {name} vs {title} {image.image} (+{a - b:,} gas)")
                    if image == calls:
                        count += 1
        label = f"{title} · {start.image}" + (f" / {calls.image}" if calls != start else "")
        sizes = f"{start.size:,}" + (f" / {calls.size:,}" if calls != start else "")
        return (f"| {history} | {label} | {start.deployment:,} | {sizes} | {calls.success:,} | "
                f"{calls.calls - calls.success:,} | {calls.calls:,} | {count if title != 'Hence' else '—'} |")

    lines = [row("Hence", candidate, candidate, ())]
    for family, title in names.items():
        peers = references.get(family)
        if not peers:
            raise ValueError(f"Missing {title} comparison on {history}")
        start = min(peers, key=lambda p: p.deployment)
        calls = min(peers, key=lambda p: p.calls)
        for metric, winner in (("deployment", start), ("calls", calls)):
            delta = getattr(candidate, metric) - getattr(winner, metric)
            if delta >= 0:
                failures.append(f"{history} {metric} vs {title} {winner.image} ({delta:+,} gas)")
        lines.append(row(title, start, calls, peers))
    # Alpha is a mandatory historical comparison. Strict wins apply only to the rivals above.
    if len(references.get("fixed", [])) != 1:
        raise ValueError(f"Expected one alpha comparison on {history}")
    baseline, = references["fixed"]
    lines.append(row("Alpha.2", baseline, baseline, (baseline,)))
    return lines


def pool_prices(run):
    folder = RESULTS / run.folder
    training = folder.parent / "compilers"
    inputs = tagged_inputs(run.folder)
    selected = json.loads((training / "inputs.json").read_bytes())
    history = (folder / "history.jsonl").read_bytes()
    if (inputs["historySHA256"] != hashlib.sha256(history).hexdigest()
            or inputs["trainingSHA256"] != selected["historySHA256"]
            or inputs["trainingSHA256"] != hashlib.sha256((folder.parent / "history.jsonl").read_bytes()).hexdigest()
            or inputs["selectionSHA256"] != hashlib.sha256((training / "settings.tsv").read_bytes()).hexdigest()
            or any(inputs[k] != selected[k] for k in ("images", "versions", "sources", "hardfork"))):
        raise ValueError("Pool history or frozen programs changed")
    if len(run.deploy) != 3 or len(run.calls) != 62:
        raise ValueError("Expected three deployments and 62 pool project calls")
    for r, line in zip(run.deploy + run.calls, history.splitlines(), strict=True):
        tx = json.loads(line)
        if (any(r[k] != str(tx[k]) for k in ("index", "group", "role", "method", "ok"))
                or any(int(r[k]) != len(tx[k]) for k in ("logs", "children"))):
            raise ValueError(f"Pool receipt {r['index']} does not match the holdout")
    settings = read(folder / "settings.tsv")
    refs = {}
    for setting, frozen in zip(settings, read(training / "settings.tsv"), strict=True):
        if any(setting[k] != frozen[k] for k in ("image", "client", "token")):
            raise ValueError("Pool selection changed since training")
        key = setting["image"]
        family = setting["client"].split("/")[0]
        if setting["token"].split("/")[0] != family:
            raise ValueError(f"Mixed compilers in {key}")
        if family == "fixed" and key != ALPHA["pool"]:
            continue
        images = inputs["images"][key]
        size = images["client"]["runtime"]["bytes"] + 2 * images["provider1"]["runtime"]["bytes"]
        item = price(key, size, int(setting["deploy"]), [int(r[key]) for r in run.calls],
                     [r["ok"] == "True" for r in run.calls])
        refs.setdefault(family, []).append(item)
    # The holdout checker requires the fresh images and receipts to match
    # this exact tagged pair. The same measurement therefore describes both.
    candidate, = refs["fixed"]
    return candidate, refs


def book_table(performance, failures, losses):
    """Check both histories against the source, saved measurements and raw competitor receipts."""
    base = RESULTS / "token_compilers"
    default, deploy, guided = (json.loads((base / "book" / (name + ".json")).read_bytes())
                               for name in ("default", "deploy", "guided"))
    digest = hashlib.sha256((ROOT / "examples/fixed/Token.hence").read_bytes()).hexdigest()
    if guided != default or any(item["source_sha256"] != digest for item in (default, deploy)):
        raise ValueError("Remeasure the source account book and check the strict forecast")
    strict, mixed, (init, runtime) = alpha_token()
    histories = mixed["histories"]
    receipts = read(base / "book/receipts.tsv")
    settings = read(base / "strict/settings.tsv")
    images = {s["image"]: (s["setting"].split("/")[0], int(s["runtime_B"])) for s in settings}
    if (mixed["strict_inputs_sha256"] != TAGGED_INPUTS["token_compilers/strict/inputs.json"]
            or set(images) != set(strict["images"]) or len(images) != 58 or len(receipts) != 96):
        raise ValueError("Incomplete token measurements")
    alpha, = [s for s in settings if s["setting"] == "fixed"]
    if (alpha["image"] != ALPHA["token"] or int(alpha["init_B"]) != len(init)
            or int(alpha["runtime_B"]) != len(runtime)):
        raise ValueError("Wrong alpha.2 image settings")
    lines = ["| Gas | Default | `--expected-calls 0` | Best Solar |", "|---|---:|---:|---:|"]
    for name, path in (("strict", "strict/gas.tsv"), ("positive", "mixed/positive.tsv")):
        rows = [r for r in read(base / path) if r["case"] != "sum"]
        if len(rows) != 48 or rows[0]["method"] != "constructor":
            raise ValueError(f"Expected deployment and 47 calls on {name}")
        saved = [r for r in receipts if r["history"] == name]
        for r, original in zip(saved, rows, strict=True):
            if (r["status"] not in ("ok", "revert")
                    or any(r[k] != original[k] for k in ("case", "method", "status"))):
                raise ValueError(f"Token receipt does not match {name}")
        ok = [r["status"] == "ok" for r in saved[1:]]
        candidate = price("Default", default["runtime_bytes"], int(saved[0]["gas"]),
                          [int(r["gas"]) for r in saved[1:]], ok)
        baseline = rows if name == "strict" else read(base / "alpha/positive.tsv")
        for r, original in zip(baseline, rows, strict=True):
            if any(r[k] != original[k] for k in ("case", "method", "status")):
                raise ValueError(f"Alpha receipt does not match {name}")
        if baseline[0][ALPHA["token"]] != alpha["deploy"]:
            raise ValueError(f"Alpha deployment changed on {name}")
        refs = {}
        for image, (family, size) in images.items():
            prices = baseline if family == "fixed" else rows
            item = price(image, size, int(prices[0][image]), [int(row[image]) for row in prices[1:]], ok)
            refs.setdefault(family, []).append(item)
        records = [item["workloads"][name] for item in (default, deploy)]
        if any(records[0][k] != getattr(candidate, k) for k in ("deployment", "calls", "success")):
            raise ValueError(f"Default receipts disagree with {name} totals")
        performance.extend(competition(name.capitalize(), candidate, refs, failures,
                                       [r["case"] for r in saved[1:]], losses))
        for record in records:
            if (record["history_sha256"] != histories[name]
                    or record["success"] + record["revert"] != record["calls"]
                    or record["deployment"] + record["calls"] != record["total"]):
                raise ValueError(f"Stale account book totals on {name}")
        for metric, title in (("deployment", "Deploy"), ("calls", "47 calls"), ("total", "deploy and call")):
            for family in COMPILERS[1:]:
                best = min(refs[family], key=lambda p: getattr(p, metric))
                gas = getattr(best, metric)
                for record in records:
                    if record["competitors"][family][metric] != dict(
                            image=best.image, gas=gas, hence_minus_best=record[metric] - gas):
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


def tables(qualify=False):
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
    performance = ["| History | Build | Deploy | Runtime B | Successful | Reverted | Calls | Losses |",
                   "|---|---|---:|---:|---:|---:|---:|---:|"]
    failures, losses = [], []
    book = book_table(performance, failures, losses)
    labels = [f"#{r['index']} {r['role']}.{r['method']}" for r in pool.calls]
    performance.extend(competition("Pool", *pool_prices(pool), failures, labels, losses))
    if qualify and failures:
        raise ValueError("Strict gas targets missed\n" + "\n".join(failures))
    return {
        "saving": f"{1 - hence / solc:.1%}",
        "home": table("Transaction", selected + pool.summary()),
        "pool": table("Transaction", selected + groups + pool.summary()),
        "token": table("Transaction", [token.summary()[0], *tx, *token.summary()[1:]]),
        "book": book,
        "performance": "\n".join(performance),
        "losses": "\n".join(losses),
        "matrix": table("Workload", matrix),
        "images": table("Receipts and builds", images),
    }


def checked_tables(write=False, qualify=False):
    check_evidence()
    data = tables(qualify)
    text = updated = GUIDE.read_text()
    for key in ("pool", "token", "book", "performance", "matrix", "images"):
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
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--qualify", action="store_true")
    args = parser.parse_args()
    data = checked_tables(args.write, args.qualify)
    if args.qualify:
        print(data["performance"])
        print(data["losses"])
