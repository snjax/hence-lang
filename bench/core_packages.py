"""Measure Core packages against solc, Solar and Lithe with the existing histories.

    python3 -B bench/core_packages.py --build
    python3 -B bench/core_packages.py --token DIR --allocation DIR --exchange DIR --factory DIR --pool DIR

DIR holds a package of the token, of Allocation, of the Uniswap V1 market, of its factory or of
3pool. SOURCES below names their specifications. --build creates all five, or those it names, and
the packages they call. Every package is verified first by scripts/core.py. The token runs the two
histories of bench/token_book.py, Allocation the one of bench/auto_compare.py, and the others those
of bench/core_pools.py. The references are compiled and replayed next to them. The factory has no
reference, so the report has only its price, its bounds and the check of its results.

The token references leave out the extra TSTORE of the "strict" series, which only makes them
fail earlier in a static call. Core has no such rule, so prices of that series would favor Core.
The plain series is in results/token_compilers/call.

The strict history of the token contains transfers of zero. The best references skip the storage
for them and Core does not, by decision, so most of its loss in that total comes from these
calls. The positive history has the usual calls.

The histories of the token and of Allocation are then repeated with exactly the certified gas
for each call. The market, the factory and the pool call other contracts, whose gas a bound leaves out. There
the trace shows what each frame uses itself.

The report lists losses next to gains. "references" says where a reference is not an exact
equivalent of the specification. --unverified skips the verifier and takes the gas claims
from hints.json. Such numbers are for development only. --table prints the totals for reading,
with the best image of each compiler for each number.
"""
import argparse
import csv
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "bench"), str(ROOT / "untrusted")]
import auto_compare
import core_pools
import core_suite
from core_suite import need
import run
import token_book

MILESTONES = core_suite.load()
LIMIT = MILESTONES["blockGasLimit"]
SOURCES = dict(token="examples/fixed/Token.hence", allocation="examples/auto/Allocation.hence",
               exchange="examples/core/uniswap/Exchange.hence", factory="examples/core/uniswap/Factory.hence", pool="examples/core/ThreePool.hence")
# Where a reference does less than the specification or is missing. Every report repeats this next to its numbers.
CHEAPER = dict(
    factory="There is no reference, so nothing was compared. A creation includes the price of the whole market.",
    exchange="The reference reverts for reserves, shares and traded amounts from 2^122 on, where the specification has an answer. "
             "It therefore needs no products of more than one word. An equivalent contract would cost more, so Core loses less against one. "
             "How much less was not measured.",
    pool="ramp_A of the reference refuses times from 2^56 on, and the specification accepts all. The reference therefore keeps both "
         "times of the ramp in one slot with other parameters. An equivalent contract would cost more, so Core loses less against one. "
         "How much less was not measured.")
CASES = {case["source"]: case for milestone in MILESTONES["milestones"] for case in milestone["cases"]}
bench, mixed = token_book.bench, token_book.mixed


def options(source, callees):
    """The premises of a case and the packages it calls, as options of the driver."""
    clock = CASES[source].get("clock")
    return [*(("--clock", clock) if clock else ()), *(x for _, *pair in callees for x in ("--callee", *pair))]


def package(folder, source, verified, driver=core_suite.DRIVER, callees=None):
    """Return both images, the ABI and the gas bounds. Only a verified package has certified ones.
    Without `callees` the contract must not call others at all."""
    more, source = options(source, callees or ()), ROOT / source
    init, runtime = (core_suite.read_hex(folder / f"{k}.hex") for k in ("creation", "runtime"))
    if verified:
        report = core_suite.accept(driver, "verify", source, folder, "--block-gas-limit", LIMIT, *more)
        found = core_suite.check_package(report, folder, source, LIMIT, others=callees or ())
        need(callees is not None or not any(row["calls"] for row in found.values()), "these histories expect no external calls")
        gas = {name: row["gas"] for name, row in found.items()}
        abi = json.loads((folder / "abi.json").read_text())
    else:
        hints = json.loads((folder / "hints.json").read_text())
        gas = {row["signature"]: row["gas"]["max"] for row in hints["methods"]}
        abi = None
    return init, runtime, abi, gas


def intrinsic(data, creation=False):
    return run.intrinsic(data) + (32_000 + 2 * ((len(data) + 31) // 32) if creation else 0)


def exact_limits(rpc, sender, creation, runtime, history, gas):
    """Repeat a history with the gas that the bounds allow and require the same results."""
    limits = {rpc.keccak(name.encode())[:10]: (name, bound) for name, bound in gas.items() if name != "constructor"}
    launch = {"from": sender, "data": "0x" + creation.hex(),
              "gas": hex(intrinsic(creation, True) + gas["constructor"] if "constructor" in gas else 2_000_000)}
    receipt = rpc.send(launch)
    address = receipt["contractAddress"]
    need(receipt["status"] == "0x1" and rpc.call("eth_getCode", address, "latest") == "0x" + runtime.hex(),
         "the deployment needs more gas than its bound")
    used = {}
    for i, (tx, ok, output, logs) in enumerate(history):
        data = bytes.fromhex(tx["data"][2:])
        name, bound = limits.get("0x" + data[:4].hex(), (None, None))
        base = intrinsic(data)
        limit = 2_000_000 if name is None or len(data) < 4 else base + bound
        tx = dict(tx, to=address, gas=hex(limit))
        try:
            observed = rpc.query(tx)
        except RuntimeError as exc:
            # Anvil reports an exhausted call as an error of its own.
            observed = exc
        need(observed == (ok, output), f"call {i} to {name} gives another result with {limit} gas: {observed}")
        receipt = rpc.send(tx)
        need(receipt["status"] == hex(int(ok)) and [(x["topics"], x["data"]) for x in receipt["logs"]]
             == [(x["topics"], x["data"]) for x in logs], f"call {i} to {name} has another receipt with {limit} gas")
        if name is not None:
            # After refunds, so the frame may have used more at its peak.
            used[name] = max(used.get(name, 0), int(receipt["gasUsed"], 16) - base)
    return {name: dict(bound=bound, largest_measured=used.get(name)) for name, bound in gas.items()}


def cheapest(costs, prices):
    """Compare with the best image of each compiler. Each metric can have another image."""
    best = {}
    for label, row in prices:
        minima = best.setdefault(label.split("/")[0], {})
        for metric, gas in row.items():
            if metric not in minima or gas < minima[metric]["gas"]:
                minima[metric] = dict(image=label, gas=gas, core_minus_best=costs[metric] - gas)
    return best


def totals(costs):
    return dict(deployment=costs[0], calls=costs[-2], total=costs[-1])


def token_references(abi):
    """Prices of every reference on both histories, checked against the recorded ones where they exist."""
    folder = bench.OUT / "call"
    recorded = json.loads((folder / "inputs.json").read_bytes())
    need(not recorded["strict_static"], "expected the plain series")
    need(bench.toolchain.activate() == recorded["tools"], "the recorded prices come from other tools")
    with (folder / "gas.tsv").open() as rows:
        table = list(csv.DictReader(rows, delimiter="\t"))
    with bench.chain.anvil() as rpc:
        ids = {bench.signature(e): rpc.keccak(bench.signature(e).encode())[2:10] for e in abi if e["type"] == "function"}
    images, report = {None: ["fixed"]}, {"sources": {}}
    bench.add_references("Token", bench.references(False), ids, bench.check_abi, report, images)
    del images[None]
    prices = {"strict": [], "positive": []}
    for i, ((init, runtime), labels) in enumerate(images.items(), 1):
        for name, cases in (("strict", bench.workload), ("positive", mixed.positive)):
            _, costs, _ = bench.measured_replay(init, runtime, abi, False, cases=cases)
            if name == "strict":
                need(costs == [int(row[f"v{i:02}"]) for row in table], f"{labels[0]} has another price than recorded")
            prices[name] += [(label, totals(costs)) for label in labels]
    return prices


def token(folder, verified, driver=core_suite.DRIVER, callees=()):
    init, runtime, abi, gas = package(folder, SOURCES["token"], verified, driver)
    inputs = json.loads((mixed.profiles.STRICT / "inputs.json").read_bytes())
    pinned = json.loads((mixed.OUT / "inputs.json").read_bytes())
    if abi is not None:
        bench.check_abi(abi)
    abi = abi or inputs["abi"]
    prices = token_references(abi)
    result = {}
    series = token_book.histories(init, runtime, abi, pinned, token_book.reference_tables(),
                                  constructor_suffix=False, strict=None)
    for name, actor, history, costs, _, _ in series:
        with bench.chain.anvil() as rpc:
            bounds = exact_limits(rpc, actor, init + bytes.fromhex(bench.word(bench.SUPPLY)), runtime, history, gas)
        result[name] = dict(totals(costs), bounds=bounds, competitors=cheapest(totals(costs), prices[name]))
    result["strict"]["note"] = "includes transfers of zero, for which the best references skip the storage"
    return result


def allocation(folder, verified, driver=core_suite.DRIVER, callees=()):
    init, runtime, _, gas = package(folder, SOURCES["allocation"], verified, driver)
    run.toolchain.activate()
    name = "Allocation"
    with run.chain.anvil() as rpc:
        run.check_gas_schedule(rpc)
        tags, variants = auto_compare.images(rpc, name)
        cases = auto_compare.scenario(name, tags)

        def price(image, layout=None, derived=None):
            with run.isolated(rpc):
                row = auto_compare.measure(rpc, *image, layout, derived, auto_compare.START[name], tags, cases)
            calls = sum(row["gas"].values())
            return dict(deployment=row["deploy"], calls=calls, total=row["deploy"] + calls)

        costs = price((init, runtime))
        prices = []
        for slots, derived, image, labels in variants:
            row = price(image, slots, derived)
            prices += [(label.removeprefix("derived/"), row) for label in labels]
        users = rpc.call("eth_accounts")
        history = [({"from": users[i % 2], "data": case["input"], "value": hex(case["value"])},
                    case["status"], case["output"], []) for i, case in enumerate(cases.values())]
        with run.isolated(rpc):
            bounds = exact_limits(rpc, users[0], init, runtime, history, gas)
    return {"calls": dict(costs, bounds=bounds, competitors=cheapest(costs, prices))}


def protocol(name, folder, verified, driver, callees):
    """The market, the factory or the pool, among other contracts."""
    init, runtime, _, gas = package(folder, SOURCES[name], verified, driver, callees)
    run.toolchain.activate()
    with run.chain.anvil("--steps-tracing") as rpc:
        run.check_gas_schedule(rpc)
        ours, prices = core_pools.compare(rpc, name, init, runtime, gas)

    def price(row):
        calls = sum(v for tag, v in row.items() if tag != "deployment")
        return dict(deployment=row["deployment"], calls=calls, total=row["deployment"] + calls)

    each = cheapest(ours.gas, prices)
    costs = price(ours.gas)
    return {"calls": dict(costs, competitors=cheapest(costs, [(label, price(row)) for label, row in prices]),
                          bounds={k: dict(bound=v, largest_measured=ours.used.get(k)) for k, v in gas.items()},
                          each={tag: dict(core=paid, **{c: rows[tag]["core_minus_best"] for c, rows in each.items()})
                                for tag, paid in ours.gas.items()})}


def exchange(folder, verified, driver=core_suite.DRIVER, callees=()):
    return protocol("exchange", folder, verified, driver, callees)


def factory(folder, verified, driver=core_suite.DRIVER, callees=()):
    return protocol("factory", folder, verified, driver, callees)


def pool(folder, verified, driver=core_suite.DRIVER, callees=()):
    return protocol("pool", folder, verified, driver, callees)


def comparison(workloads):
    """Every difference, losses first."""
    rows = [dict(workload=f"{contract}/{name}", metric=metric, compiler=compiler, image=row["image"],
                 best=row["gas"], core_minus_best=row["core_minus_best"])
            for contract, series in workloads.items() for name, item in series.items()
            for compiler, minima in item["competitors"].items() for metric, row in minima.items()]
    rows.sort(key=lambda row: -row["core_minus_best"])
    return dict(losses=[r for r in rows if r["core_minus_best"] > 0], gains=[r for r in rows if r["core_minus_best"] < 0],
                equal=[r for r in rows if r["core_minus_best"] == 0])


def measure(folders, verified, driver=core_suite.DRIVER, callees=None):
    workloads = {name: globals()[name](folder.resolve(), verified, driver, (callees or {}).get(name, ()))
                 for name, folder in folders.items()}
    return dict(schema="hence.core.gas.v1", verified=verified, hardfork="Cancun",
                references={name: CHEAPER[name] for name in workloads if name in CHEAPER},
                comparison=comparison(workloads), workloads=workloads)


def table(report):
    """The totals as Markdown. The last column compares Core with the lowest number of all references."""
    lines = ["| Workload | Cost | Core | solc | Solar | Lithe | Core minus best |", "|---|---|---:|---:|---:|---:|---:|"]
    for contract, series in report["workloads"].items():
        for name, item in series.items():
            for metric in "deployment", "calls", "total":
                best = [item["competitors"][c][metric]["gas"] for c in ("solc", "solar", "lithe") if c in item["competitors"]]
                cells = [f"**{x:,}**" if x == min(item[metric], *best) else f"{x:,}" for x in (item[metric], *best)] if best else \
                    [f"{item[metric]:,}", "–", "–", "–"]
                lines.append(" | ".join([f"| {contract}/{name}", metric, *cells, f"{item[metric] - min(best):+,} |" if best else "– |"]))
    notes = [f"{contract}: {text}" for contract, text in report["references"].items()]
    if not report["verified"]:
        notes.insert(0, "The packages were not verified, so these numbers are for development only.")
    return "\n\n".join(["\n".join(lines), *notes]) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in SOURCES:
        parser.add_argument("--" + name, type=Path, metavar="DIR")
    parser.add_argument("--callee", nargs=3, action="append", default=[], metavar=("NAME", "SOURCE", "DIR"),
                        help="a package that one of the contracts calls as NAME")
    parser.add_argument("--build", nargs="*", choices=SOURCES, metavar="WORKLOAD",
                        help="build these packages with scripts/core.py, or all of them")
    parser.add_argument("--unverified", action="store_true", help="development only, skip the verifier")
    parser.add_argument("--out", type=Path, help="also write the report to a new file")
    parser.add_argument("--table", action="store_true", help="print the totals as a Markdown table instead of the report")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    chosen = {name: getattr(args, name) for name in SOURCES if getattr(args, name)}
    if (args.build is not None) == bool(chosen) or args.build is not None and (args.unverified or args.callee):
        parser.error("use either --build or package directories, and other options only with directories")
    callees = {}
    for name in chosen:
        names = core_suite.callees(MILESTONES, CASES[SOURCES[name]])
        callees[name] = [(x, Path(source).resolve(), Path(folder).resolve()) for x, source, folder in args.callee if x in names]
        if not args.unverified and {x for x, *_ in callees[name]} != names.keys():
            parser.error(f"--{name} needs --callee for {', '.join(names)}")
    try:
        with TemporaryDirectory() as tmp:
            if args.build is not None:
                built = {}

                def build(source):
                    """Each specification once, after those it calls."""
                    if source not in built:
                        others = [(name, *build(x)) for name, x in core_suite.callees(MILESTONES, CASES[source]).items()]
                        folder = Path(tmp) / Path(source).stem
                        core_suite.accept(core_suite.DRIVER, "build", ROOT / source, folder, "--block-gas-limit", LIMIT,
                                          *options(source, others))
                        built[source] = ROOT / source, folder
                        callees[source] = others
                    return built[source]

                for name in args.build or SOURCES:
                    chosen[name] = build(SOURCES[name])[1]
                    callees[name] = callees[SOURCES[name]]
            report = measure(chosen, not args.unverified, callees=callees)
    except core_suite.Failure as exc:
        raise SystemExit(f"Core packages: {exc}") from exc
    text = json.dumps(report, indent=2) + "\n"
    if args.out:
        with args.out.open("x") as target:
            target.write(text)
    print(table(report) if args.table else text, end="")


if __name__ == "__main__":
    main()
