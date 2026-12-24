"""Certify each distinct Token image found in a workload sweep and replay the strict history."""
import argparse
import csv
import json
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

import token_compilers as bench
import fixed_views
from backend import constructor, fixed_update_image
from run import hexfile

ROOT = bench.toolchain.ROOT
SOURCE = ROOT / "examples/fixed/Token.lean"
STRICT = bench.OUT / "strict"
REQUESTS = STRICT / "requests.json"
OUT = bench.OUT / "sweep"
EXPECTED = (0, 47, 100, 500, 1000, 5000, 10000, 100000)
FACTORS = (0, 1, 8)


def self_move(case):
    if case.method not in ("transfer", "transferFrom"):
        return False
    src = case.sender if case.method == "transfer" else case.args[0]
    return src == case.args[-2]


def training():
    with bench.chain.anvil() as rpc:
        bench.check_gas_schedule(rpc)
        cases = list(bench.workload(rpc.call("eth_accounts")[:3]))
    assert len(cases) == 47
    counts = Counter(c.method for c in cases)
    aliases = Counter(c.method for c in cases if self_move(c))
    weights = {"uniform": None}
    for k in FACTORS:
        weights[f"self{k}"] = {m: n + (k-1)*aliases[m] for m, n in sorted(counts.items())}
    return cases, weights


def plans_for(abi):
    """Infer Token once per sweep. Inputs and storage come from the specification."""
    fixed_views.build_modules(*fixed_views.address_modules(SOURCE.read_text()))
    plans = fixed_views.propose(fixed_views.prelude(SOURCE), SOURCE.stem)
    plan, getters, updates, methods, inferred, remotes, sends, calls = plans
    assert not (remotes or sends or calls) and inferred == abi
    return dict(plan, allow_suffix=True), getters, updates, methods


def proposals(weights, abi):
    """Infer the plans once. Every distinct byte string must also survive the CLI."""
    plan, getters, updates, methods = plans_for(abi)
    names = {tag: name for name, (tag, _, _) in methods.items()}
    creation = {k: v for k, v in plan.items() if k != "width"}
    images = {}
    for n, zero, label in product(EXPECTED, (0, 20), weights):
        image = fixed_update_image.compile_runtime(
            updates, getters=getters, methods=methods, order=list(methods), creation_plan=plan,
            expected_calls=n, zero_transfer_percent=zero, call_weights=weights[label])
        key = constructor.creation(image.code, **creation), image.code
        group = images.setdefault(key, dict(encoding=image.encoding, mode=image.mode,
                                             order=[names[t] for t in image.dispatch_tags], profiles=[]))
        group["profiles"].append((n, zero, label))
    return images


def certify(folder, profile, weights, *, direct=False, mixed_jumps=False, compact_debits=False,
            fuse_widths=False, compact_indexed=False, compact_pairs=False, requests=REQUESTS):
    expected, zero, label = profile
    args = [sys.executable, "-B", ROOT / "scripts/hence_alpha.py", "certify", SOURCE, folder,
            "--engine", "fixed", "--trust", "native", "--allow-constructor-suffix",
            "--expected-calls", str(expected), "--pair-scope", requests,
            "--zero-transfer-percent", str(zero)]
    if direct:
        args.append("--direct-entry")
    if compact_pairs:
        args.append("--compact-pairs")
    if compact_indexed:
        args.append("--compact-indexed")
    if fuse_widths:
        args.append("--fuse-widths")
    if compact_debits:
        args.append("--compact-debits")
    if mixed_jumps:
        args.append("--mixed-jumps")
    for method, n in (weights[label] or {}).items():
        args.extend(("--call-weight", f"{method}={n}"))
    subprocess.run(args, check=True, cwd=ROOT)


def check_package(folder, init, rt, baseline):
    path = folder / "package"
    assert (hexfile(path/"creation.hex"), hexfile(path/"runtime.hex")) == (init, rt)
    assert json.loads((path/"abi.json").read_bytes()) == baseline["abi"]
    assert bench.digest((path/"assumptions.json").read_bytes()) == baseline["assumptions_sha256"]
    trust = json.loads((path/"trust.json").read_bytes())
    scope = json.loads((folder/"PairScope.lean.trust.json").read_bytes())
    base_count = baseline["native_obligations"]
    scope_count = baseline.get("scope_native_obligations", base_count + 1)
    for n, report in ((base_count, trust), (scope_count, scope)):
        assert report["policy"] == "native" and report["theorem"] == "Hence.Request.delivered"
        assert all(item["provider"] == "native_decide" for item in report["additional"])
        assert len(report["additional"]) == n
    assert scope["sourceProofSHA256"] == bench.digest((folder/"PairScope.lean").read_bytes())
    return dict(creation_sha256=bench.digest(init), runtime_sha256=bench.digest(rt),
                trust_sha256=bench.digest((path/"trust.json").read_bytes()),
                scope_sha256=scope["sourceProofSHA256"], scope_native_obligations=len(scope["additional"]))


def sensitivity(cases, columns):
    """Reweight recorded fees. Do not change any state or replay a different sequence."""
    result = [["self_factor", "compiler", "objective", "image", "deploy", "calls", "total"]]
    for k, (tool, series) in product(FACTORS, columns.items()):
        prices = []
        for name, costs in series.items():
            calls = sum(g * (k if self_move(c) else 1)
                        for c, g in zip(cases, costs[1:1+len(cases)], strict=True))
            if k == 1:
                assert calls == costs[-2] and costs[0]+calls == costs[-1]
            prices.append([name, costs[0], calls, costs[0]+calls])
        for i, metric in enumerate(("calls", "total"), 2):
            result.append([k, tool, metric, *min(prices, key=lambda row: row[i])])
    return bench.tsv(result)


def measure(root, jobs):
    baseline = json.loads((STRICT/"inputs.json").read_bytes())
    assert bench.toolchain.activate() == baseline["tools"]
    assert bench.digest(SOURCE.read_bytes()) == baseline["source_sha256"]
    assert baseline["strict_static"] and str(bench.SUPPLY) == baseline["supply"]
    with (STRICT/"gas.tsv").open() as f:
        fees = list(csv.DictReader(f, delimiter="\t"))
    with (STRICT/"settings.tsv").open() as f:
        refs = list(csv.DictReader(f, delimiter="\t"))
    columns = {tool: {} for tool in bench.TOOLS}
    for row in refs:
        tool, key = row["setting"].split("/")[0], row["image"]
        if tool != "fixed":
            assert key in baseline["images"]
            columns[tool][key] = [int(r[key]) for r in fees]
    cases, weights = training()
    assert [c.label for c in cases] == [r["case"] for r in fees[1:1+len(cases)]]
    report = {k: baseline[k] for k in ("history_sha256", "tools", "source_sha256", "hardfork",
                                       "assumptions_sha256", "native_obligations", "supply", "strict_static")}
    report.update(requests_sha256=bench.digest(REQUESTS.read_bytes()), weights=weights, images={})
    gas = [["case", "method", "status"]] + [[r["case"], r["method"], r["status"]] for r in fees]
    settings = [["image", "expected", "zero_percent", "weights", "encoding", "init_B", "runtime_B",
                 "deploy", "success", "revert", "calls", "total"]]
    images = proposals(weights, baseline["abi"])
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        tasks = {}
        for i, (pair, plan) in enumerate(images.items()):
            key = f"p{i:02}"
            profile = min(plan["profiles"], key=lambda p: (p[2] != "self1", p[0]))
            tasks[key] = pool.submit(certify, root/key, profile, weights), pair, plan, profile
        for key, (task, (init, rt), plan, profile) in tasks.items():
            task.result()
            meta = check_package(root/key, init, rt, baseline)
            report["images"][key] = dict(meta, certified_profile=profile, encoding=plan["encoding"],
                                          mode=plan["mode"], order=plan["order"])
            rows, costs, history = bench.measured_replay(init, rt, baseline["abi"], True)
            assert bench.requests_json(history).encode() == REQUESTS.read_bytes()
            assert bench.digest(json.dumps(history, sort_keys=True).encode()) == baseline["history_sha256"]
            assert rows == [r[:3] for r in gas[1:]]
            if (100, 0, "uniform") in plan["profiles"]:
                assert costs == [int(r["v00"]) for r in fees]
                assert all(meta[k] == v for k, v in baseline["images"]["v00"].items())
            columns["fixed"][key] = costs
            gas[0].append(key)
            for r, price in zip(gas[1:], costs, strict=True):
                r.append(price)
            for flags in plan["profiles"]:
                settings.append([key, *flags, plan["encoding"], len(init), len(rt), costs[0], *costs[-4:]])
    return {"settings.tsv": bench.tsv(settings), "gas.tsv": bench.tsv(gas),
            "inputs.json": json.dumps(report, indent=2, sort_keys=True)+"\n",
            "sensitivity.tsv": sensitivity(cases, columns)}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    p.add_argument("--jobs", type=int, default=1, help="parallel certifications")
    args = p.parse_args()
    if not __debug__ or args.jobs < 1:
        p.error("enable assertions and use at least one job")
    with TemporaryDirectory() as root:
        outputs = measure(Path(root), args.jobs)
    print(outputs["sensitivity.tsv"], end="")
    for name, data in outputs.items():
        if args.write:
            OUT.mkdir(exist_ok=True)
            (OUT/name).write_text(data)
        else:
            assert (OUT/name).read_text() == data, name


if __name__ == "__main__":
    main()
