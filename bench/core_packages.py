"""Measure Core packages against solc, Solar and Lithe with the existing histories.

    python3 -B bench/core_packages.py --build
    python3 -B bench/core_packages.py --token DIR --allocation DIR

DIR holds a package of examples/fixed/Token.hence or examples/auto/Allocation.hence.
--build creates both. Every package is verified first by scripts/core.py. The token runs the two
histories of bench/token_book.py and Allocation the one of bench/auto_compare.py.
The references are compiled and replayed next to them.

The token references leave out the extra TSTORE of the "strict" series, which
only makes them fail earlier in a static call. Core has no such rule, so prices
of that series would favor Core. The plain series is in results/token_compilers/call.

The strict history of the token contains transfers of zero. The best references
skip the storage for them and Core does not, by decision, so most of its loss in
that total comes from these calls. The positive history has the usual calls.

Every history is then repeated with exactly the certified gas for each call. The
report lists losses next to gains. --unverified skips the verifier and takes the
gas claims from hints.json. Such numbers are for development only.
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
import core_suite
from core_suite import need
import run
import token_book

LIMIT = core_suite.load()["blockGasLimit"]
SOURCES = dict(token="examples/fixed/Token.hence", allocation="examples/auto/Allocation.hence")
bench, mixed = token_book.bench, token_book.mixed


def package(folder, source, verified, driver=core_suite.DRIVER):
    """Return both images, the ABI and the gas bounds. Only a verified package has certified ones."""
    source = ROOT / source
    init, runtime = (core_suite.read_hex(folder / f"{k}.hex") for k in ("creation", "runtime"))
    if verified:
        report = core_suite.accept(driver, "verify", source, folder, "--block-gas-limit", LIMIT)
        found = core_suite.check_package(report, folder, source, LIMIT)
        need(not any(row["calls"] for row in found.values()), "these histories expect no external calls")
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


def token(folder, verified, driver=core_suite.DRIVER):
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


def allocation(folder, verified, driver=core_suite.DRIVER):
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


def comparison(workloads):
    """Every difference, losses first."""
    rows = [dict(workload=f"{contract}/{name}", metric=metric, compiler=compiler, image=row["image"],
                 best=row["gas"], core_minus_best=row["core_minus_best"])
            for contract, series in workloads.items() for name, item in series.items()
            for compiler, minima in item["competitors"].items() for metric, row in minima.items()]
    rows.sort(key=lambda row: -row["core_minus_best"])
    return dict(losses=[r for r in rows if r["core_minus_best"] > 0], gains=[r for r in rows if r["core_minus_best"] < 0],
                equal=[r for r in rows if r["core_minus_best"] == 0])


def measure(folders, verified, driver=core_suite.DRIVER):
    workloads = {name: globals()[name](folder.resolve(), verified, driver) for name, folder in folders.items()}
    return dict(schema="hence.core.gas.v1", verified=verified, hardfork="Cancun",
                comparison=comparison(workloads), workloads=workloads)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in SOURCES:
        parser.add_argument("--" + name, type=Path, metavar="DIR")
    parser.add_argument("--build", action="store_true", help="build both packages with scripts/core.py")
    parser.add_argument("--unverified", action="store_true", help="development only, skip the verifier")
    parser.add_argument("--out", type=Path, help="also write the report to a new file")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    chosen = {name: getattr(args, name) for name in SOURCES if getattr(args, name)}
    if args.build == bool(chosen) or args.build and args.unverified:
        parser.error("use either --build or package directories, and --unverified only with directories")
    try:
        with TemporaryDirectory() as tmp:
            if args.build:
                for name, source in SOURCES.items():
                    chosen[name] = Path(tmp) / name
                    core_suite.accept(core_suite.DRIVER, "build", ROOT / source, chosen[name], "--block-gas-limit", LIMIT)
            report = measure(chosen, not args.unverified)
    except core_suite.Failure as exc:
        raise SystemExit(f"Core packages: {exc}") from exc
    text = json.dumps(report, indent=2) + "\n"
    if args.out:
        with args.out.open("x") as target:
            target.write(text)
    print(text, end="")


if __name__ == "__main__":
    main()
