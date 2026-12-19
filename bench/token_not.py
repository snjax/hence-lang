"""Replay the published Token images against auto-latest NOT guards on Anvil."""
import argparse
import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

import token_unlimited as previous
import fixed_pair_scope

# Resolve scripts/hence.py before bench/hence.py, as in project_market.
sys.path.insert(0, str(previous.profiles.ROOT / "scripts"))
import fixed_project
sys.path.pop(0)

bench, profiles, mixed = previous.bench, previous.profiles, previous.mixed
OUT = bench.OUT / "not"
NAMES = ("uniform0", "uniform0_skip", "uniform20", "uniform20_skip")


def inputs(root):
    baseline = json.loads((previous.OUT / "inputs.json").read_bytes())
    data = (profiles.STRICT / "inputs.json").read_bytes()
    strict = json.loads(data)
    assert baseline["strict_inputs_sha256"] == bench.digest(data)
    assert strict["hardfork"] == "Cancun" and strict["tools"] == bench.toolchain.activate()
    assert strict["strict_static"] and strict["supply"] == str(bench.SUPPLY)
    assert strict["source_sha256"] == bench.digest(profiles.SOURCE.read_bytes())
    requests = root / "scope.json"
    requests.write_text(mixed.combined_scope({
        "strict": dict(requests=profiles.REQUESTS.read_text()),
        "positive": dict(requests=(mixed.OUT / "positive.json").read_text())}))
    assert bench.digest(requests.read_bytes()) == baseline["scope_requests_sha256"]
    return strict, baseline, requests


def certify(root, strict, baseline, requests):
    """Use the old compiler options for the controls and the public CLI for each candidate."""
    views = previous.views
    views.build_modules(*views.MIXED, "IR.Auto.Batch.PairScope", *views.address_modules(profiles.SOURCE.read_text()))
    scope = fixed_pair_scope.read(requests)
    for name in NAMES:
        print(name, flush=True)
        hints = baseline["images"][name]["settings"]
        _, _, info = previous.certify(root / name, hints, scope, strict)
        assert info == baseline["images"][name], name
        folder = root / (name + "_not")
        args = [sys.executable, "-B", profiles.ROOT / "scripts/hence.py", "certify", profiles.SOURCE, folder,
                "--engine", "fixed", "--trust", "native", "--allow-constructor-suffix",
                "--expected-calls", str(hints["expected_calls"]), "--optimize", "--pair-scope", requests,
                "--zero-transfer-percent", str(hints["zero_transfer_percent"])]
        if hints["skip_unlimited"]:
            args.append("--skip-unlimited")
        subprocess.run(args, check=True, cwd=profiles.ROOT)
        # Independently lift the package without supplying the optimization settings.
        bench.fixed_image(folder / "package", True)


def compare(root, strict, baseline):
    """Compare the provider generator against the standalone CLI, then measure both layouts."""
    src = profiles.SOURCE
    latest = fixed_project.automatic_profiles(guided=True, latest=True)["providers"]
    report = {k: baseline[k] for k in ("strict_inputs_sha256", "histories", "scope_requests_sha256")}
    report.update(allow_constructor_suffix=True, images={})
    with bench.chain.anvil() as rpc:
        bench.check_gas_schedule(rpc)
    trials = {}
    for name in NAMES:
        old = baseline["images"][name]["settings"]
        new = dict(latest, expected_calls=50, zero_transfer_percent=20 if "20" in name else 0,
                   skip_unlimited=name.endswith("_skip"))
        assert new == dict(old, invert_max=True)
        for key, options in ((name, old), (name + "_not", new)):
            package = root / key / "package"
            if key != name:
                files = previous.views.generate_package(
                    "build", src, None, "native", src.read_text(), mixed_built=True,
                    allow_constructor_suffix=True, **options)
                # Require equality for the entire generated Lean request as well as both byte strings.
                proof = json.loads((package / "trust.json").read_bytes())
                previous.views.finish("verify", src, package, "native", files, proof)
            print("Anvil", key, flush=True)
            init, rt = (profiles.hexfile(package / f"{part}.hex") for part in ("creation", "runtime"))
            assert mixed.direct(rt)
            facts = profiles.check_package(root / key, init, rt, strict)
            info = dict(facts, init_B=len(init), runtime_B=len(rt), settings=options)
            report["images"][key] = info
            if key == name:
                assert info == baseline["images"][name], name
                assert rt.count(bytes.fromhex("805480600101")) == 1  # DUP1 SLOAD DUP1 PUSH1 1 ADD
            else:
                assert rt.count(bytes.fromhex("80548019")) == 1  # DUP1 SLOAD DUP1 NOT
                assert all(info[k] == report["images"][name][k] - 2 for k in ("init_B", "runtime_B"))
            trials[key] = mixed.receipts(init, rt, strict)
            assert bench.digest(mixed.combined_scope(trials[key]).encode()) == report["scope_requests_sha256"]
    return tables(report, trials)


def tables(report, trials):
    output = {}
    totals = [["series", "image", "init_B", "runtime_B", "deploy", "success", "revert", "calls", "total"]]
    for series, digest in report["histories"].items():
        target = trials[NAMES[0]][series]
        assert target["history"] == digest
        gas = [["case", "method", "status"], *[row.copy() for row in target["rows"]]]
        for name in NAMES:
            a, b = name, name + "_not"
            for key in (a, b):
                trial = trials[key][series]
                assert all(trial[k] == target[k] for k in ("history", "requests", "rows")), key
                info, costs = report["images"][key], trial["costs"]
                totals.append([series, key, info["init_B"], info["runtime_B"], costs[0], *costs[-4:]])
            before, after = (trials[k][series]["costs"] for k in (a, b))
            assert before == previous.column(previous.OUT / f"{series}.tsv", a)
            gas[0].extend([a, b, name + "_delta"])
            for row, old, new in zip(gas[1:], before, after, strict=True):
                if row[0] not in ("sum", "create") and row[1] != "transferFrom":
                    assert new == old, (name, row)
                row.extend([old, new, new-old])
        output[series + ".tsv"] = bench.tsv(gas)
    output["totals.tsv"] = bench.tsv(totals)
    output["inputs.json"] = json.dumps(report, indent=2, sort_keys=True) + "\n"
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
        root = Path(folder)
        strict, baseline, requests = inputs(root)
        certify(root, strict, baseline, requests)
        output = compare(root, strict, baseline)
    print(output["totals.tsv"], end="")
    for name, contents in output.items():
        if args.write:
            OUT.mkdir(exist_ok=True)
            (OUT / name).write_text(contents)
        else:
            assert (OUT / name).read_text() == contents, name


if __name__ == "__main__":
    main()
