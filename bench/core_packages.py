"""Measure Core packages against solc, Solar and Lithe with the existing histories.

    python3 -B bench/core_packages.py --build --packages DIR --packages DIR --out REPORT --write
    python3 -B bench/core_packages.py --token DIR --allocation DIR --exchange DIR --factory DIR --pool DIR

The first command makes the published table. --build creates the packages of the token, of Allocation, of
the Uniswap V1 market, of its factory and of 3pool, or of those it names, and the packages they call. SOURCES
below names their specifications. --packages takes those that untrusted/core_suite.py --milestone ID --build
--packages DIR has verified at this commit, so that the long ones are not proved again. --write puts
the table into PAGES.

In the second command DIR holds a package. Every package is verified first by scripts/core.py. The token and Allocation
run the histories of bench/core_local.py, and the others those of bench/core_pools.py. The references
are compiled and replayed next to them. The factory has no reference, so the report has only its
price, its bounds and the check of its results.

The strict history of the token contains transfers of zero. The best references skip the storage
for them and Core does not, by decision, so most of its loss in that total comes from these
calls. The positive history has the usual calls.

The histories of the token and of Allocation are then repeated with exactly the certified gas
for each call. The market, the factory and the pool call other contracts, whose gas a bound leaves out. There
the trace shows what each frame uses itself.

The report lists losses next to gains. "references" says where a reference is not an exact
equivalent of the specification. --unverified skips the verifier and takes the gas claims
from hints.json. With --build it only compiles. Such numbers are for development only, and --write refuses them.
--table prints the totals for reading, with the best image of each compiler for each number.
--check-gas compares the verified 3pool with the two histories in bench/core/pool-gas.json. --write includes this check.
"""
import argparse
from functools import partial
import hashlib
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "bench"), str(ROOT / "untrusted")]
import core_local
import core_pools
import core_suite
from core_suite import need
import run

PAGES = ("docs/gas.md",)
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


def options(source, callees):
    """The premises of a case and the packages it calls, as options of the driver."""
    clock = CASES[source].get("clock")
    return [*(("--clock", clock) if clock else ()), *(x for _, *pair in callees for x in ("--callee", *pair))]


def package(folder, source, verified, driver=core_suite.DRIVER, callees=None):
    """Return both images and the gas bounds. Only a verified package has certified ones.
    `verified` is the report about these files, or True to verify them now.
    Without `callees` the contract must not call others at all."""
    clock = CASES[source].get("clock")
    more, source = options(source, callees or ()), ROOT / source
    init, runtime = (core_suite.read_hex(folder / f"{k}.hex") for k in ("creation", "runtime"))
    runtime = core_local.image(runtime, json.loads((folder / "hints.json").read_text()))
    if verified:
        report = verified if verified is not True else core_suite.accept(driver, "verify", source, folder, "--block-gas-limit", LIMIT, *more)
        need(report.get("status") == "verified", "a partial or rejected report cannot certify gas measurements")
        need(report.get("clock") == clock, "the clock in the theorem differs from the milestone")
        found = core_suite.check_package(report, folder, source, LIMIT, others=callees or ())
        need(callees is not None or not any(row["calls"] for row in found.values()), "these histories expect no external calls")
        gas = {name: row["gas"] for name, row in found.items()}
    else:
        hints = json.loads((folder / "hints.json").read_text())
        gas = {row["signature"]: row["gas"]["max"] for row in hints["methods"]}
    return init, runtime, gas


def intrinsic(data, creation=False):
    return run.intrinsic(data) + (32_000 + 2 * ((len(data) + 31) // 32) if creation else 0)


def exact_limits(rpc, sender, creation, runtime, history, gas):
    """Repeat a history with the gas that the bounds allow and require the same results."""
    limits = {rpc.keccak(name.encode())[:10]: (name, bound) for name, bound in gas.items() if name != "constructor"}
    launch = {"from": sender, "data": "0x" + creation.hex(),
              "gas": hex(intrinsic(creation, True) + gas["constructor"] if "constructor" in gas else 2_000_000)}
    receipt = rpc.send(launch)
    address = receipt["contractAddress"]
    need(receipt["status"] == "0x1" and core_local.matches(rpc.call("eth_getCode", address, "latest"), runtime),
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


def local(name, folder, verified, driver, histories):
    """The token or Allocation. Every image runs every history."""
    init, runtime, gas = package(folder, SOURCES[name.lower()], verified, driver)
    run.toolchain.activate()
    images = core_local.references(name)
    result = {}
    with run.chain.anvil() as rpc:
        run.check_gas_schedule(rpc)

        def price(history, image):
            with run.isolated(rpc):
                creation, calls, gas = history(rpc, *image)
            return creation, calls, dict(deployment=gas[0], calls=sum(gas[1:]), total=sum(gas))

        for series, history in histories.items():
            creation, calls, costs = price(history, (init, runtime))
            prices = [(label, row) for image, labels in images.items() for row in [price(history, image)[2]] for label in labels]
            with run.isolated(rpc):
                bounds = exact_limits(rpc, rpc.call("eth_accounts")[0], bytes.fromhex(creation[2:]), runtime, calls, gas)
            result[series] = dict(costs, count=len(calls), size=len(runtime), bounds=bounds, competitors=cheapest(costs, prices))
    return result


def token(folder, verified, driver=core_suite.DRIVER, callees=()):
    result = local("Token", folder, verified, driver, {"strict": partial(core_local.token, zero=True), "positive": partial(core_local.token, zero=False)})
    result["strict"]["note"] = "includes transfers of zero, for which the best references skip the storage"
    return result


def allocation(folder, verified, driver=core_suite.DRIVER, callees=()):
    return local("Allocation", folder, verified, driver, {"calls": core_local.allocation})


def series(ours, prices, gas, runtime, successful=True):
    """Use identical receipt sets for the measured code and every reference."""
    tags = ["deployment", *(tag for tag, ok, *_ in ours.rows if ok or not successful)]

    def price(row):
        calls = sum(row[tag] for tag in tags[1:])
        return dict(deployment=row["deployment"], calls=calls, total=row["deployment"] + calls)

    each = cheapest(ours.gas, prices)
    costs = price(ours.gas)
    return dict(costs, count=len(tags) - 1, size=runtime and len(runtime),
                competitors=cheapest(costs, [(label, price(row)) for label, row in prices]),
                bounds={k: dict(bound=v, largest_measured=ours.used.get(k)) for k, v in gas.items()},
                each={tag: dict(core=ours.gas[tag], **{c: rows[tag]["core_minus_best"] for c, rows in each.items()}) for tag in tags})


def protocol(name, folder, verified, driver, callees):
    """The market, the factory or the pool, among other contracts."""
    init, runtime, gas = package(folder, SOURCES[name], verified, driver, callees)
    run.toolchain.activate()
    with run.chain.anvil("--steps-tracing") as rpc:
        run.check_gas_schedule(rpc)
        images = core_pools.references("ThreePool")[0] if name == "pool" else None
        ours, prices = core_pools.compare(rpc, name, init, runtime, gas, images=images)
        result = {"calls": series(ours, prices, gas, runtime)}
        if name == "pool":
            # Keep the historical successful-only row. Refusals are real receipts too.
            result["all"] = series(ours, prices, gas, runtime, successful=False)
            busy, prices = core_pools.compare(rpc, name, init, runtime, gas, history=core_pools.busy, images=images)
            result["busy"] = series(busy, prices, gas, runtime, successful=False)
            for kind, trial in (("all", ours), ("busy", busy)):
                result[kind].update(historySha256=trial.history_digest(), creationSha256=hashlib.sha256(init).hexdigest(),
                                    refused=sum(not row[1] for row in trial.rows))
        return result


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


def measure(folders, verified, driver=core_suite.DRIVER, callees=None, reports=None):
    """REPORTS has what the verifier has already said about some of these packages."""
    proofs = reports if verified and reports else {}
    workloads = {name: globals()[name](folder.resolve(), proofs.get(name) or verified, driver, (callees or {}).get(name, ()))
                 for name, folder in folders.items()}
    return dict(schema="hence.core.gas.v1", verified=verified, commit=core_suite.revision(), hardfork="Cancun",
                references={name: CHEAPER[name] for name in workloads if name in CHEAPER},
                comparison=comparison(workloads), workloads=workloads)


COMPILERS = dict(solc="solc", solar="Solar", lithe="Lithe")
# The first word of a row is the contract. The front page of the website takes the rows of the token.
NAMES = {("token", "strict"): ("Token", ""), ("token", "positive"): ("Token", ", none of zero"), ("allocation", "calls"): ("Allocation", ""),
         ("exchange", "calls"): ("Uniswap V1 market", ""), ("factory", "calls"): ("Uniswap V1 factory", ""), ("pool", "calls"): ("3pool", ""),
         ("pool", "all"): ("3pool", ", including refusals"), ("pool", "busy"): ("3pool", ", busy")}


def signed(x, base):
    share = 100 * x / base
    return f"{x:+,} ({share:+.{1 if abs(share) >= 0.05 else 2}f} %)".replace("-", "−") if x else "0"


def table(report):
    """The totals as Markdown. The last column compares Hence with the lowest number of all references."""
    lines = [f"| History | Hence | {' | '.join(COMPILERS.values())} | Hence minus best |", "| --- | ---: | ---: | ---: | ---: | ---: |"]
    for (contract, series), (name, kind) in NAMES.items():
        item = report["workloads"].get(contract, {}).get(series)
        # Show a deployment once, even for an image with several histories.
        for metric in ("deployment", "calls")[series in ("positive", "all", "busy"):] if item else ():
            what = f"{name}, " + ("deployment" if metric == "deployment" else f"{item['count']} calls{kind}")
            best = [item["competitors"][c][metric]["gas"] for c in COMPILERS if c in item["competitors"]]
            cells = [f"**{x:,}**" if x == min(item[metric], *best) else f"{x:,}" for x in (item[metric], *best)] if best else \
                [f"{item[metric]:,}", "–", "–", "–"]
            lines.append(f"| {what} | {' | '.join(cells)} | {signed(item[metric] - min(best), min(best)) if best else '–'} |")
    text = "\n".join(lines) + "\n"
    each = [(NAMES[name, "calls"][0], item["calls"]["each"]) for name, item in report["workloads"].items() if item.get("calls", {}).get("competitors") and "each" in item["calls"]]
    if each:
        text += "\n" + spread(each)
    # The bounds of every row were checked when it was measured, see `exact_limits` and core_pools.replay.
    said = "Every package was verified first, and no frame used more gas than its proved bound." if report["verified"] else \
        "**No package was verified. For development only.**"
    if factory := report["workloads"].get("factory"):
        name, item = "createExchange(address)", factory["calls"]
        text += (f"\nThe factory has no reference. Its `createExchange` cost {item['each']['createExchange']['core']:,} gas, with the creation of the market. "
                 f"The frame of the factory used {item['bounds'][name]['largest_measured']:,} of it, and its bound is {item['bounds'][name]['bound']:,}.\n")
    # A commit is long. Changes without a commit have to stay visible.
    commit = re.sub(r"^(tree )?([0-9a-f]{9})[0-9a-f]+", r"\1\2", report["commit"])
    return text + f"\nMeasured at `{commit}`. {said}\n"


def spread(each):
    """How far single calls lie from the cheapest reference for that call, gains and losses."""
    lines = ["| Single calls | Hence is cheaper | Hence costs more | Largest gain | Largest loss |", "| --- | ---: | ---: | ---: | ---: |"]
    for name, calls in each:
        rows = [(max(x for c, x in row.items() if c != "core"), row["core"], tag) for tag, row in calls.items() if tag != "deployment"]
        cells = [f"{signed(x, core - x)} in `{tag}`" if x * side > 0 else "–" for side, (x, core, tag) in ((-1, min(rows)), (1, max(rows)))]
        lines.append(f"| {name} | {sum(x < 0 for x, *_ in rows)} of {len(rows)} | {sum(x > 0 for x, *_ in rows)} of {len(rows)} | {' | '.join(cells)} |")
    return "\n".join(lines) + "\n"


def write(text, page):
    """Replace what stands between the marks of a page."""
    begin, end = "<!-- gas-table -->\n", "<!-- /gas-table -->"
    old = page.read_text()
    need(old.count(begin) == old.count(end) == 1 and old.index(begin) < old.index(end), f"{page.name} has no place for the gas table")
    page.write_text(old[:old.index(begin)] + begin + "\n" + text + "\n" + old[old.index(end):])


def compiled(source, folder, others, clock, apart=False, estimates=True):
    """Make a package that nobody has verified, with the bytes of the driver."""
    sys.path.append(str(ROOT / "scripts"))
    import core
    with mock.patch.object(core, "verify", lambda *_, **__: dict(methods=[], example=None, storage={}, engraved={})):
        try:
            core.build(source, folder, LIMIT, [pair for _, *pair in others], clock=clock, apart=apart, estimates=estimates)
        except core.Rejected as exc:
            raise core_suite.Failure(f"{source.name} does not compile: {json.dumps(exc.open)}") from exc


def make(names, folder, stores=(), verified=True):
    """For each workload return its folder, callees, report and the digest of the store that provided it.
    Rebuilding a missing workload in FOLDER gives no digest, even when its callees came from a store."""
    made = {}

    def get(source, clock):
        """Each specification once, after those it calls. The callees share the limit for the block time, as in the suite."""
        if (source, clock) not in made:
            others = [(name, ROOT / x, get(x, clock)[0]) for name, x in core_suite.callees(MILESTONES, CASES[source]).items()]
            key = source if clock is None else f"{source} --clock {clock}"
            for store in stores:
                if key in store.rows:
                    made[source, clock] = store.folder / store.rows[key]["folder"], others, store.rows[key]["report"], store.digest()
                    break
            else:
                target, report = folder / f"{Path(source).stem}-{clock}", False
                if verified:
                    report = core_suite.accept(core_suite.DRIVER, "build", ROOT / source, target, "--block-gas-limit", LIMIT,
                                               *(("--clock", clock) if clock else ()), *(x for _, *pair in others for x in ("--callee", *pair)),
                                               *core_suite.layout(CASES[source]))
                else:
                    case = CASES[source]
                    compiled(ROOT / source, target, others, clock, apart=case.get("apart", False), estimates=case.get("estimates", True))
                made[source, clock] = target, others, report, None
        return made[source, clock]

    return {name: get(SOURCES[name], CASES[SOURCES[name]].get("clock")) for name in names}


POOL_BUDGET = ROOT / "bench/core/pool-gas.json"


def check_gas(report):
    """Keep deployment, successes, the whole history and the busy replay as separate budgets."""
    need(report["verified"] is True, "the gas check needs a verified package")
    budget = json.loads(POOL_BUDGET.read_text())
    pool = report["workloads"].get("pool", {})
    need({"calls", "all", "busy"} <= pool.keys(), "the gas check needs both 3pool histories")
    for key in ("all", "busy"):
        series = pool[key]
        need(series["historySha256"] == budget[key]["historySha256"],
             f"3pool {key}: the requests or results differ from {budget['commit']}")
        need(series["creationSha256"] == pool["all"]["creationSha256"], "3pool histories use different bytecode")
        need(series["deployment"] == pool["calls"]["deployment"], "3pool histories have different deployment costs")
    for key, cost in (("calls", "deployment"), ("calls", "calls"), ("all", "calls"), ("busy", "calls")):
        measured, limit = pool[key][cost], budget[key][cost]
        need(measured <= limit, f"3pool {key} {cost}: {measured:,} gas exceeds {limit:,} at {budget['commit']}")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in SOURCES:
        parser.add_argument("--" + name, type=Path, metavar="DIR")
    parser.add_argument("--callee", nargs=3, action="append", default=[], metavar=("NAME", "SOURCE", "DIR"),
                        help="a package that one of the contracts calls as NAME")
    parser.add_argument("--build", nargs="*", choices=SOURCES, metavar="WORKLOAD",
                        help="build these packages with scripts/core.py, or all of them")
    parser.add_argument("--packages", type=Path, action="append", default=[], metavar="DIR",
                        help="with --build: take the packages that untrusted/core_suite.py has verified and stored there")
    parser.add_argument("--unverified", action="store_true", help="development only, skip the verifier")
    parser.add_argument("--check-gas", action="store_true", help="check both 3pool histories against the stored budgets")
    parser.add_argument("--out", type=Path, help="also write the report to a new file")
    parser.add_argument("--table", action="store_true", help="print the totals as a Markdown table instead of the report")
    parser.add_argument("--write", action="store_true", help=f"put the table into {' and '.join(PAGES)}")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    chosen = {name: getattr(args, name) for name in SOURCES if getattr(args, name)}
    if (args.build is not None) == bool(chosen) or args.build is not None and args.callee:
        parser.error("use either --build or package directories, and --callee only with directories")
    if args.packages and (args.build is None or args.unverified):
        parser.error("--packages belongs to --build with verified packages")
    workloads = (args.build or SOURCES) if args.build is not None else chosen
    if args.check_gas and (args.unverified or "pool" not in workloads):
        parser.error("--check-gas needs a verified 3pool")
    if args.write and (args.unverified or args.build != []):
        parser.error("--write needs --build with all packages, each of them verified")
    if args.write and " with changes " in core_suite.revision():
        parser.error("--write needs a checkout without changes, so that the commit in the table tells what was measured")
    callees, reports, used = {}, {}, {}
    for name in chosen:
        names = core_suite.callees(MILESTONES, CASES[SOURCES[name]])
        callees[name] = [(x, Path(source).resolve(), Path(folder).resolve()) for x, source, folder in args.callee if x in names]
        if not args.unverified and {x for x, *_ in callees[name]} != names.keys():
            parser.error(f"--{name} needs --callee for {', '.join(names)}")
    try:
        with TemporaryDirectory() as tmp:
            if args.build is not None:
                stores = [core_suite.Packages(MILESTONES, core_suite.DRIVER, x.resolve(), stored=True) for x in args.packages]
                for name, (folder, others, report, digest) in make(args.build or SOURCES, Path(tmp), stores, not args.unverified).items():
                    chosen[name], callees[name] = folder, others
                    if report:
                        reports[name] = report
                    if digest:
                        used[name] = digest
            report = measure(chosen, not args.unverified, callees=callees, reports=reports)
        if args.check_gas or args.write:
            check_gas(report)
        if used:
            report["packages"] = used
            for name, digest in used.items():
                print(f"Measured {name} from packages {digest}.", file=sys.stderr, flush=True)
        if args.write:
            for page in PAGES:
                write(table(report), ROOT / page)
    except core_suite.Failure as exc:
        raise SystemExit(f"Core packages: {exc}") from exc
    text = json.dumps(report, indent=2) + "\n"
    if args.out:
        with args.out.open("x") as target:
            target.write(text)
    print(table(report) if args.table else text, end="")


if __name__ == "__main__":
    main()
