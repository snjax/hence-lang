"""Measure skipping redundant writes to unlimited allowances on two 47-call Token series."""
import argparse
import csv
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import token_mixed as mixed
import auto_trust
import fixed_certify
import fixed_pair_scope

bench, profiles = mixed.bench, mixed.profiles
views = profiles.fixed_views
OUT = bench.OUT / "unlimited"
PROJECT = bench.OUT.parent / "project_market"


def settings():
    """Keep both old recipes, then change the forecast separately from the write policy."""
    stack, sized = (json.loads((PROJECT / tag / "inputs.json").read_bytes()) for tag in ("stack", "sized"))
    hints = stack["compilerOptions"]["providers"]
    forecast = stack["forecasts"]["provider1"]
    assert hints == sized["compilerOptions"]["providers"] and forecast == sized["forecasts"]["provider1"]
    previous = stack["images"]["MarketStack"]["provider1"]
    assert previous == sized["images"]["MarketSized"]["provider1"]
    uniform = dict(expected_calls=50, zero_transfer_percent=20)
    pairs = dict(guarded=False, mixed_jumps=True, compact_debits=True, fuse_widths=True,
                 compact_indexed=True, compact_pairs=True)
    assert pairs.items() <= hints.items() and forecast["zero_transfer_percent"] == 0
    return previous, {
        "pairs20": pairs | uniform,
        "stack0": hints | forecast,
        "stack20": hints | dict(forecast, zero_transfer_percent=20),
        "uniform0": hints | dict(uniform, zero_transfer_percent=0),
        "uniform20": hints | uniform,
    }


def certify(folder, hints, scope, strict):
    """Use the project builder's hints, then lift again without any hints to check the exact bytes."""
    src, policy = profiles.SOURCE, "native"
    program = src.read_text()
    package = folder / "package"
    files = views.generate_package("build", src, None, policy, program, mixed_built=True,
                                   allow_constructor_suffix=True, inline_images=True, late_windows=False, **hints)
    views.finish("build", src, package, policy, files, None)
    files = views.generate_package("verify", src, package, policy, program, mixed_built=True)
    parts = fixed_pair_scope.obligation(src.stem, files, policy, scope, True, source=program)
    job, proof = fixed_certify.extension("PairScope", *parts, files, policy, "ScopeProof")
    with TemporaryDirectory() as tmp:
        report = auto_trust.check(files, Path(tmp), files["Expected.lean"], files["Request.lean"],
                                  policy, ("FixedRequest",), extensions=[job])
    auto_trust.publish(folder / "PairScope.lean", proof, job[-1].report, announce=False)
    (package / "trust.json").write_text(json.dumps(report, sort_keys=True, indent=2)+"\n")
    views.finish("verify", src, package, policy, files, report)
    init, rt = (bytes.fromhex(files[key+".hex"]) for key in ("creation", "runtime"))
    assert mixed.direct(rt)
    facts = profiles.check_package(folder, init, rt, strict)
    return init, rt, dict(facts, init_B=len(init), runtime_B=len(rt), settings=hints)


def column(path, name):
    with path.open() as f:
        return [int(r[name]) for r in csv.DictReader(f, delimiter="\t")]


def measure(root):
    inputs = (profiles.STRICT / "inputs.json").read_bytes()
    strict = json.loads(inputs)
    baseline = json.loads((mixed.OUT / "inputs.json").read_bytes())
    assert bench.digest(inputs) == baseline["strict_inputs_sha256"]
    assert strict["hardfork"] == "Cancun" and str(bench.SUPPLY) == strict["supply"]
    assert bench.digest(profiles.SOURCE.read_bytes()) == strict["source_sha256"]
    assert bench.toolchain.activate() == strict["tools"] and strict["strict_static"]
    requests = root / "scope.json"
    requests.write_text(mixed.combined_scope({
        "strict": dict(requests=profiles.REQUESTS.read_text()),
        "positive": dict(requests=(mixed.OUT / "positive.json").read_text())}))
    assert bench.digest(requests.read_bytes()) == baseline["scope_requests_sha256"]
    scope = fixed_pair_scope.read(requests)
    report = {k: baseline[k] for k in ("strict_inputs_sha256", "histories", "scope_requests_sha256")}
    report.update(allow_constructor_suffix=True, images={})
    previous, options = settings()
    program = profiles.SOURCE.read_text()
    views.build_modules(*views.MIXED, "IR.Auto.Batch.PairScope", *views.address_modules(program))
    fixed = {}
    for name, hints in options.items():
        for skip in (False, True):
            key = name + ("_skip" if skip else "")
            print(key, flush=True)
            init, rt, info = certify(root / key, dict(hints, skip_unlimited=skip), scope, strict)
            report["images"][key] = info
            fixed[key] = mixed.receipts(init, rt, strict)
            if skip:
                assert info["runtime_sha256"] != report["images"][name]["runtime_sha256"]
            if key == "pairs20":
                prior = json.loads((bench.OUT / "pairs/inputs.json").read_bytes())["images"][key]
                assert all(info[k] == prior[k] for k in ("creation_sha256", "runtime_sha256"))
                for series, trial in fixed[key].items():
                    assert trial["costs"] == column(bench.OUT / f"pairs/{series}.tsv", key)
            if key == "stack0":
                assert info["runtime_sha256"] == previous["runtime"]["sha256"]
                # The project pinned the exact init length (XOR). Here all builds accept a suffix (LT).
                assert init[4] == 0x10
                assert bench.digest(init[:4] + b"\x18" + init[5:]) == previous["creation"]["sha256"]
                assert fixed[key]["strict"]["costs"] == column(PROJECT / "stack/provider.tsv", "MarketStack")
    refs = dict(mixed.references(strict))
    return tables(report, fixed, refs, options)


def prior_references():
    """Identify all three providers from the project comparison by both hashes."""
    frontier = json.loads((PROJECT / "frontier/inputs.json").read_bytes())["images"]
    strict = json.loads((profiles.STRICT / "inputs.json").read_bytes())["images"]
    for pair in ("m29-t53", "m08-t13", "m01-t01"):
        token = frontier[pair.split("-")[1]]
        digests = {k + "_sha256": token[k]["sha256"] for k in ("creation", "runtime")}
        key, = [key for key, entry in strict.items() if entry == digests]
        yield pair, key


def tables(report, fixed, refs, options):
    assert bench.digest(mixed.combined_scope(refs["v01"]).encode()) == report["scope_requests_sha256"]
    labels = {r["image"]: r["setting"].split("/")[0] for r in mixed.data("settings.tsv")}
    totals = [["series", "image", "compiler", "deploy", "success", "revert", "calls", "total"]]
    report["project_refs"] = dict(prior_references())
    for pair, key in report["project_refs"].items():
        assert refs[key]["strict"]["costs"] == column(PROJECT / "stack/provider.tsv", pair)
    output = {}
    for series, digest in report["histories"].items():
        target = refs["v01"][series]
        assert target["history"] == digest
        candidates = refs | fixed
        for key, trials in candidates.items():
            assert all(trials[series][k] == target[k] for k in ("history", "requests", "rows")), key
        # One real build per metric. Never take a different minimum per method.
        selected = dict.fromkeys(report["project_refs"].values())
        for tool in bench.TOOLS[1:]:
            group = [k for k in refs if labels[k] == tool]
            for i in (-1, -2, 0):
                selected[min(group, key=lambda k: refs[k][series]["costs"][i])] = None
        keys = [*fixed, *selected]
        gas = [["case", "method", "status", *keys], *[row.copy() for row in target["rows"]]]
        for key in keys:
            costs = candidates[key][series]["costs"]
            totals.append([series, key, labels.get(key, "fixed"), costs[0], *costs[-4:]])
            for row, fee in zip(gas[1:], costs, strict=True):
                row.append(fee)
        for name in options:
            base, skip = (fixed[k][series]["costs"] for k in (name, name+"_skip"))
            assert skip[0] > base[0] and skip[-2] < base[-2]
            # Re-layout can change other paths even when only the allowance hint changed.
            moves = [new-old for (case, method, _), old, new in zip(target["rows"], base, skip, strict=True)
                     if method == "transferFrom" and case != "sum"]
            assert min(moves) < -100 and max(moves) > 0
        output[series+".tsv"] = bench.tsv(gas)
    output["totals.tsv"] = bench.tsv(totals)
    output["inputs.json"] = json.dumps(report, indent=2, sort_keys=True)+"\n"
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    if not __debug__:
        parser.error("enable assertions")
    args = parser.parse_args()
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
