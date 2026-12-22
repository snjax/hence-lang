"""Reprice mixed-width linear Token dispatch under two strict STATICCALL histories."""
import argparse
import csv
import json
from dataclasses import replace
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

import token_profiles as profiles
from backend import constructor, fixed_dispatch
from fixed_pair_certificate import direct

bench = profiles.bench
OUT = bench.OUT / "mixed"


def positive(actors):
    """Change only zero-valued moves. Keep approval amounts, caller and addresses."""
    for case in bench.workload(actors):
        if case.method in ("transfer", "transferFrom") and case.args[-1] == 0:
            case = replace(case, args=(*case.args[:-1], 1))
        yield case


def data(name):
    with (profiles.STRICT / name).open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def receipts(init, rt, strict):
    output = {}
    for name, cases in (("strict", bench.workload), ("positive", positive)):
        rows, costs, history = bench.measured_replay(init, rt, strict["abi"], True, cases=cases)
        assert len(history) == 47
        output[name] = dict(rows=rows, costs=costs, requests=bench.requests_json(history),
                            history=bench.digest(json.dumps(history, sort_keys=True).encode()))
    assert output["strict"]["history"] == strict["history_sha256"]
    assert output["strict"]["requests"].encode() == profiles.REQUESTS.read_bytes()
    return output


def references(strict, *, capture=None):
    """Recompile each reference. Re-run the original observations and prices before comparing."""
    assert bench.toolchain.activate() == strict["tools"] and strict["strict_static"]
    with bench.chain.anvil() as rpc:
        bench.check_gas_schedule(rpc)
        ids = {bench.signature(e): rpc.keccak(bench.signature(e).encode())[2:10]
               for e in strict["abi"] if e["type"] == "function"}
    images, report = {None: ["fixed"]}, {"sources": {}}
    bench.add_references("Token", bench.references(True), ids, bench.check_abi, report, images)
    assert report["sources"] == strict["sources"]
    del images[None]
    fees = data("gas.tsv")
    labels = data("settings.tsv")
    assert len(images)+1 == len(strict["images"])
    for i, ((init, rt), settings) in enumerate(images.items(), 1):
        key = f"v{i:02}"
        print(key, flush=True)
        assert strict["images"][key] == dict(creation_sha256=bench.digest(init), runtime_sha256=bench.digest(rt))
        assert settings == [r["setting"] for r in labels if r["image"] == key]
        assert {(int(r["init_B"]), int(r["runtime_B"])) for r in labels if r["image"] == key} == {(len(init), len(rt))}
        series = receipts(init, rt, strict)
        assert series["strict"]["costs"] == [int(r[key]) for r in fees]
        if capture is not None:
            capture[key] = (init, rt)
        yield key, series


def sweep(weights, strict, template):
    """Check each unique byte sequence in Anvil. Four images also go through certify."""
    plan, getters, updates, methods = profiles.plans_for(strict["abi"])
    creation = {k: v for k, v in plan.items() if k != "width"}
    args = dict(getters=getters, methods=methods, creation_plan=plan, order=list(methods), guarded=False)
    build = profiles.fixed_update_image.compile_runtime
    seen, selected = {}, {}
    rows = [["expected", "zero_percent", "weights", "old", "mixed", "old_B", "mixed_B",
             "deploy_delta", "weighted_dispatch_delta", "old_sha256", "mixed_sha256",
             "old_deploy", "mixed_deploy", "strict_calls", "positive_calls"]]
    for n, z, label in product(profiles.EXPECTED, (0, 20), weights):
        opts = dict(expected_calls=n, zero_transfer_percent=z, call_weights=weights[label])
        counts = fixed_dispatch.profile(methods, weights[label] or dict.fromkeys(methods, 1))
        pair, prices = [], []
        for mixed in (False, True):
            image = build(updates, **args, **opts, mixed_jumps=mixed)
            if image.code not in seen:
                assert build(updates, **args, match_code=image.code) == image
                init = constructor.creation(image.code, **creation)
                trial = receipts(init, image.code, strict)
                for series in template:
                    assert trial[series]["history"] == template[series]["history"]
                seen[image.code] = trial
            if n == 100 and label == "self1":
                selected[z, mixed] = image.code
            pair.append(image)
            prices.append((fixed_dispatch.deployment(image.code, plan),
                           fixed_dispatch.routing(image.dispatch_tags, image.mode, image.encoding, counts)))
        before, after = pair
        deploy, dispatch = (b-a for a, b in zip(*prices))
        measured = []
        for series in ("strict", "positive"):
            a, b = (seen[image.code][series]["costs"] for image in pair)
            assert b[0] - a[0] == deploy and a[1:-1] == b[1:-1]
            if not measured:
                measured.extend([a[0], b[0]])
            assert measured[:2] == [a[0], b[0]]
            measured.append(a[-2])
        rows.append([n, z, label, before.encoding, after.encoding, len(before.code), len(after.code),
                     deploy, dispatch, bench.digest(before.code), bench.digest(after.code), *measured])
    return bench.tsv(rows), selected, seen


def combined_scope(series):
    original, changed = (json.loads(series[name]["requests"]) for name in ("strict", "positive"))
    additions = []
    for a, b in zip(original, changed, strict=True):
        if a != b:
            assert a["data"].endswith(bench.word(0)) and b == a | {"data": a["data"][:-64] + bench.word(1)}
            additions.append(b)
    assert len(additions) == 7
    return json.dumps(original + additions, indent=2) + "\n"


def measure(root):
    inputs = profiles.STRICT / "inputs.json"
    strict = json.loads(inputs.read_bytes())
    assert strict["hardfork"] == "Cancun" and str(bench.SUPPLY) == strict["supply"]
    assert bench.digest(profiles.SOURCE.read_bytes()) == strict["source_sha256"]
    images = dict(references(strict))
    template = images["v01"]
    output = {"positive.json": template["positive"]["requests"]}
    requests = root / "scope.json"
    requests.write_text(combined_scope(template))
    _, weights = profiles.training()
    output["profiles.tsv"], selected, trials = sweep(weights, strict, template)
    report = dict(strict_inputs_sha256=bench.digest(inputs.read_bytes()),
                  histories={s: t["history"] for s, t in template.items()},
                  scope_requests_sha256=bench.digest(requests.read_bytes()),
                  weights=weights, expected_calls=100, profile="self1", direct_entry=True, images={})
    for (zero, mixed), code in selected.items():
        key = ("mixed" if mixed else "wide") + str(zero)
        path = root / key
        profiles.certify(path, (100, zero, "self1"), weights, direct=True, mixed_jumps=mixed, requests=requests)
        init, rt, info = bench.fixed_image(path / "package", True)
        assert all(info[k] == strict[k] for k in ("source_sha256", "abi", "assumptions_sha256"))
        assert rt == code and direct(rt)
        widths = fixed_dispatch.linear_widths(rt, 6, guarded=False)
        assert set(widths) == ({1, 2} if mixed else {2})
        facts = profiles.check_package(path, init, rt, strict)
        report["images"][key] = dict(facts, zero_transfer_percent=zero, mixed_jumps=mixed,
                                     widths=widths, init_B=len(init), runtime_B=len(rt))
        images[key] = receipts(init, rt, strict)
        assert images[key] == trials[rt]
    labels = {r["image"]: r["setting"].split("/")[0] for r in data("settings.tsv")}
    totals = [["series", "image", "compiler", "deploy", "success", "revert", "calls", "total"]]
    for series, target in template.items():
        gas = [["case", "method", "status", *images]]
        gas.extend(row.copy() for row in target["rows"])
        for key, series_data in images.items():
            test = series_data[series]
            for name in ("requests", "history", "rows"):
                assert test[name] == target[name], (key, series, name)
            costs = test["costs"]
            totals.append([series, key, labels.get(key, "fixed"), costs[0], *costs[-4:]])
            for row, fee in zip(gas[1:], costs, strict=True):
                row.append(fee)
        for zero in (0, 20):
            wide, mixed = (images[k+str(zero)][series]["costs"] for k in ("wide", "mixed"))
            assert wide[1:-1] == mixed[1:-1] and wide[0] > mixed[0]
        output[series+".tsv"] = bench.tsv(gas)
    output["totals.tsv"] = bench.tsv(totals)
    output["inputs.json"] = json.dumps(report, indent=2, sort_keys=True) + "\n"
    return output


def main():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    if not __debug__:
        p.error("enable assertions")
    args = p.parse_args()
    with TemporaryDirectory() as folder:
        output = measure(Path(folder))
    print(output["totals.tsv"], end="")
    for name, contents in output.items():
        if args.write:
            OUT.mkdir(exist_ok=True)
            (OUT / name).write_text(contents)
        else:
            assert (OUT / name).read_text() == contents, name


if __name__ == "__main__":
    main()
