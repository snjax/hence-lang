"""Measure the full Cartesian product of independent market and strict Token images."""
import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
import csv
from itertools import product
import json
import multiprocessing
from pathlib import Path
from tempfile import TemporaryDirectory

import project_market as pm

OUT = pm.OUT / "frontier"
PROJECTS = ("Market", "MarketProfiled", "MarketCompact")
GOALS = ("deploy", "calls", "total")


def variants(paths, abis, sources):
    """Include every source variant, independent of any previous gas result."""
    clients = pm.alternatives((pm.SOURCES / "LiquidityMarket.sol").read_text(), True, True)
    tokens = pm.tok.references(strict=True)["sol"]
    # references selects by source suffix only. add_references checks the
    # complete 16-setting Solidity grid and Lithe ABI for every source.
    images = pm.references(paths, abis, list(product(clients, tokens)), sources)
    unique, aliases = [], {}
    for prefix, by_setting in zip(("m", "t"), images, strict=True):
        labels = defaultdict(list)
        for setting, image in sorted(by_setting.items()):
            if setting != "fixed":
                labels[image].append(setting)
        group = {}
        for i, (image, names) in enumerate(labels.items(), 1):
            key = f"{prefix}{i:02}"
            group[key] = image
            aliases[key] = dict(settings=names, **pm.fingerprints(image))
        unique.append(group)
    return unique, aliases


def fixture(paths, abis):
    h = pm.replay(paths, abis)
    history = "".join(json.dumps(step, sort_keys=True, separators=(",", ":"))+"\n" for step in h.steps)
    reads = json.dumps(h.reads, sort_keys=True, separators=(",", ":")).encode()
    assert history.encode() == (pm.OUT / "history.jsonl").read_bytes()
    state = dict(count=len(h.reads), sha256=pm.digest(reads))
    assert state == json.loads((pm.OUT / "inputs.json").read_bytes())["stateChecks"]
    return h.steps, h.reads, h.gas, dict(historySHA256=pm.digest(history.encode()), stateChecks=state)


def initialize(abis, variants, steps, reads):
    # Each process gets immutable input by convention, never a shared RPC
    # connection. pm.replay redirects stdout and needs process isolation.
    global ABI, IMAGES, STEPS, READS
    ABI, IMAGES, STEPS, READS = abis, variants, steps, reads


def run(pair):
    with TemporaryDirectory() as tmp:
        paths = tuple(Path(tmp) / part for part in pm.PARTS)
        for key, by_key, folder, abi in zip(pair, IMAGES, paths, ABI, strict=True):
            folder.mkdir()
            (folder / "abi.json").write_text(json.dumps(abi))
            for part, code in zip(("creation", "runtime"), by_key[key], strict=True):
                (folder / (part+".hex")).write_text(code.hex())
        h = pm.replay(paths, ABI)
        for expected, actual in zip(STEPS, h.steps, strict=True):
            assert expected == actual, (pair, expected, actual)
        assert READS == h.reads, pair
        return h.gas


def tools(aliases, key):
    return {name.split("/")[0] for name in aliases[key]["settings"]}


def measure(packages, jobs):
    inputs = dict(versions=pm.toolchain.activate(), hardfork="Cancun", projects={}, sources={})
    fixed = {}
    for name, package in zip(PROJECTS, packages, strict=True):
        paths, abis, info = pm.project(name, package)
        if not fixed:
            base, abi = paths, abis
            steps, reads, gas, reference = fixture(base, abi)
            inputs.update(reference)
        else:
            assert abi == abis
            h = pm.replay(paths, abis)
            assert steps == h.steps and reads == h.reads
            gas = h.gas
        fixed[name] = gas
        inputs["projects"][name] = info["images"]
    images, aliases = variants(base, abi, inputs["sources"])
    inputs["images"] = aliases
    pairs = list(product(*images))
    same = [p for p in pairs if tools(aliases, p[0]) & tools(aliases, p[1])]
    print(len(images[0]), "x", len(images[1]), "=", len(pairs), "bytecode pairs,", len(same),
          "with a common compiler", flush=True)
    # Priority affects scheduling only. Every pair is replayed before publication.
    selected = set(same)
    queue = same + [p for p in pairs if p not in selected]
    measured = {}
    with ProcessPoolExecutor(max_workers=jobs, mp_context=multiprocessing.get_context("fork"),
                             initializer=initialize,
                             initargs=(abi, images, steps, reads)) as pool:
        for i, (pair, gas) in enumerate(zip(queue, pool.map(run, queue), strict=True), 1):
            measured[pair] = gas
            if i % 100 == 0 or i in (len(same), len(pairs)):
                print(f"{i}/{len(pairs)}", flush=True)
    return inputs, steps, fixed, measured


def costs(steps, gas):
    totals = dict.fromkeys(pm.GROUPS, 0)
    for step, value in zip(steps, gas, strict=True):
        assert type(value) is int and value > 0
        totals[step["group"]] += value
    return [*totals.values(), totals["deployMarket"] + totals["deployToken"],
            totals["market"] + totals["direct"], sum(gas)]


def frontier(rows):
    """All ties, excluding points strictly dominated on deployment or calls."""
    best = None
    for row in sorted(rows, key=lambda r: (r[-3], r[-2], r[0])):
        deploy, calls = row[-3:-1]
        if best is None or calls < best[1] or best == (deploy, calls):
            yield row
            best = deploy, calls


def original_costs(aliases, receipts):
    """Use the published subset for a cross-check only after every replay."""
    lookup = {name: key for key, image in aliases.items() for name in image["settings"]}
    with (pm.OUT / "settings.tsv").open() as f, (pm.OUT / "gas.tsv").open() as g:
        gas = list(csv.DictReader(g, delimiter="\t"))
        for row in csv.DictReader(f, delimiter="\t"):
            name = row["image"]
            pair = name if name in PROJECTS else lookup[row["client"]] + "-" + lookup[row["token"]]
            assert receipts[pair] == [int(r[name]) for r in gas], (name, pair)


def tables(inputs, steps, fixed, measured):
    aliases = inputs["images"]
    keys = [[k for k in aliases if k.startswith(prefix)] for prefix in ("m", "t")]
    assert set(measured) == set(product(*keys)) and set(fixed) == set(PROJECTS)
    assert len(aliases) == sum(map(len, keys))
    # Match every external image and setting from the two existing grids.
    # Previous rankings and gas measurements do not enter the selection.
    grids = (pm.liq.MARKET.out, pm.tok.OUT / "strict")
    for group, directory in zip(keys, grids, strict=True):
        images = json.loads((directory / "inputs.json").read_bytes())["images"]
        with (directory / "settings.tsv").open() as f:
            expected = {r["setting"]: images[r["image"]] for r in csv.DictReader(f, delimiter="\t")
                        if r["setting"] != "fixed"}
        names = [s for k in group for s in aliases[k]["settings"]]
        assert set(names) == expected.keys() and len(names) == len(expected)
        hashes = set()
        for k in group:
            image = aliases[k]
            pair = image["creation"]["sha256"], image["runtime"]["sha256"]
            for name in image["settings"]:
                old = expected[name]
                assert pair == (old["creation_sha256"], old["runtime_sha256"]), name
            hashes.add(pair)
        assert len(hashes) == len(group)
    files = [*(name+".json" for name in PROJECTS), "LiquidityMarket.peers.rules", "LiquidityInterleave.scope.json"]
    inputs["sources"]["project"] = {name: pm.digest((pm.EXAMPLES / name).read_bytes()) for name in files}
    header = ["pair", "client", "token", *pm.GROUPS, *GOALS]
    rows, receipts = [], {}
    by_tools = defaultdict(list)
    for name in PROJECTS:
        receipts[name] = fixed[name]
        rows.append([name, "fixed", "fixed", *costs(steps, fixed[name])])
    for (m, t), gas in sorted(measured.items()):
        label = m + "-" + t
        receipts[label] = gas
        row = [label, aliases[m]["settings"][0], aliases[t]["settings"][0], *costs(steps, gas)]
        rows.append(row)
        for left, right in product(tools(aliases, m), tools(aliases, t)):
            by_tools[left + "/" + right].append(row)
    original_costs(aliases, receipts)
    by_tools["all"] = rows[len(PROJECTS):]
    best = [["compilers", "pairs", *header]]
    for group, subset in sorted(by_tools.items()):
        best.extend([[group, len(subset), *r] for r in frontier(subset)])
    return {"inputs.json": json.dumps(inputs, sort_keys=True, indent=2)+"\n",
            "settings.tsv": pm.tsv([header, *rows]),
            "frontier.tsv": pm.tsv(best),
            "receipts.tsv": pm.tsv([["pair", *(s["index"] for s in steps)],
                                    *([key, *gas] for key, gas in receipts.items())])}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("market", type=Path)
    parser.add_argument("profiled", type=Path)
    parser.add_argument("compact", type=Path)
    parser.add_argument("--jobs", type=int, default=2, help="parallel local Anvil instances")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not __debug__ or args.jobs < 1:
        parser.error("enable assertions and supply a positive --jobs")
    results = tables(*measure((args.market, args.profiled, args.compact), args.jobs))
    print(results["frontier.tsv"], end="")
    for name, text in results.items():
        if args.write:
            OUT.mkdir(parents=True, exist_ok=True)
            (OUT / name).write_text(text)
        if args.check:
            assert (OUT / name).read_bytes() == text.encode(), f"{name} differs"


if __name__ == "__main__":
    main()
