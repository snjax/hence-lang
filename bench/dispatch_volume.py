"""Measure Fixed default vs --expected-calls 100 on existing Cancun histories."""
import argparse
import csv
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_profile
import product
import treasury
from auto_compare import ROOT, digest
from fixed_profile import RESULTS
from run import chain, check_gas_schedule, hexfile, isolated, toolchain

VOLUME = 100
ARM = f"fixed/{VOLUME}"
REFERENCES = ("solc", "solar", "lithe")


def file_json(path):
    return json.loads(path.read_bytes())


def image(init, rt):
    return dict(init_bytes=len(init), runtime_bytes=len(rt), init_sha256=digest(init), runtime_sha256=digest(rt))


def receipts(rpc, path, package):
    """Adapt the Treasury fixture's mined transactions to the common report."""
    _, _, abi, init, rt = package
    with isolated(rpc):
        text = treasury.measure(rpc, path, abi, init)
    cases, gas = {}, {}
    for item in csv.DictReader(text.splitlines(), delimiter="\t"):
        label = item.pop("block") + "." + item["method"]
        price = int(item.pop("gas"))
        ok = item.pop("status") == "success"
        if item["method"] == "deploy":
            item["input_bytes"] = int(item["input_bytes"]) - len(init)  # ABI suffix only
            if ok:
                deploy = price
                continue
        cases[label] = dict(group="create_control" if item["method"] == "deploy" else "call", ok=ok, **item)
        gas[label] = price
    return cases, dict(deploy=deploy, gas=gas, **image(init, rt))


def replay(rpc, name, paths, packages):
    a, b = packages
    extra = {b[3:]: [ARM]}
    if name == "Treasury":
        cases, original = receipts(rpc, paths[0], a)
        repeated, compact = receipts(rpc, paths[1], b)
        assert cases == repeated
        return cases, {"fixed": original, ARM: compact}, {}
    cases = {}
    if name == "Product":
        product.surface(a[2])
        trial = product.compare(rpc, paths[0], extra=extra)
        for key, step in trial["cases"].items():
            group = "call" if step["target"] == trial["measurements"][0]["client"] else "probe"
            cases[key] = dict(group=group, ok=step["ok"], method=step["method"])
        refs = dict(sources=trial["references"], probe_runtime=trial["mock_runtime_sha256"])
    else:
        trial = fixed_profile.compare(rpc, name, a, "fixed", extra=extra, policies=("guarded",))
        methods = {tag: sig.split("(")[0] for sig, tag in trial["selectors"].items()}
        for key, step in trial["cases"].items():
            cases[key] = dict(group="call", ok=step["status"], method=methods.get(step["input"][2:10]))
        refs = dict(sources=trial["source_sha256"]["guarded"])
    rows = {}
    for row in trial["measurements"]:
        assert row.get("kind") in (None, "guarded", "fixed")
        if name == "Buckets":
            row["gas"]["deploy_value"] = row["deploy_value"]
        for label in row["labels"]:
            rows[label] = row
    for key in rows["fixed"]["gas"].keys() - cases.keys():
        assert key.startswith("deploy")
        cases[key] = dict(group="create_control", ok=False)
    for field in ("transient", "static_exceptions", "accepts_extra_constructor_byte", "accepts_extra_init_byte"):
        assert rows["fixed"].get(field) == rows[ARM].get(field)
    return cases, rows, refs


def tabulate(name, cases, rows, report, summary, calls):
    success = [key for key, c in cases.items() if c["group"] == "call" and c["ok"]]
    revert = [key for key, c in cases.items() if c["group"] == "call" and not c["ok"]]
    scores = {}
    for label, row in rows.items():
        assert cases.keys() == row["gas"].keys()
        good, bad = (sum(row["gas"][key] for key in group) for group in (success, revert))
        scores[label] = (good, bad, good + bad, row["deploy"] + good + bad)

    # Pick a single guarded reference per compiler for the whole history.
    chosen = ["fixed", ARM]
    if name != "Treasury":
        for compiler in REFERENCES:
            chosen.append(min((k for k in rows if k.startswith(compiler + "/")),
                              key=lambda k: (scores[k][-1], rows[k]["runtime_bytes"], k)))
    report["selected_images"] = {}
    for label in chosen:
        row = rows[label]
        summary.append([name, label, row["runtime_bytes"], row["deploy"], len(success), len(revert),
                        *scores[label], scores[label][-1] - scores["fixed"][-1]])
        report["selected_images"][label] = {k: row[k] for k in
            ("init_bytes", "init_sha256", "runtime_bytes", "runtime_sha256", "static_exceptions",
             "accepts_extra_constructor_byte", "accepts_extra_init_byte") if k in row}

    def add(key, group, ok, prices):
        default, compact, *others = prices
        calls.append([name, key, group, "success" if ok else "revert", default, compact, compact-default,
                      *(others or ["n/a"] * len(REFERENCES))])

    add("deploy", "deploy", True, [rows[k]["deploy"] for k in chosen])
    for key, price in rows["fixed"]["gas"].items():
        case = cases[key]
        add(key, case["group"], case["ok"], [price] + [rows[k]["gas"][key] for k in chosen[1:]])

    per_method = {}
    for key in success:
        method = cases[key]["method"]
        delta = rows[ARM]["gas"][key] - rows["fixed"]["gas"][key]
        assert per_method.setdefault(method, delta) == delta
    report["success_delta_gas"] = per_method


def run(name, base, summary, calls):
    paths = [base / name / mode for mode in ("default", str(VOLUME))]
    packages = [fixed_profile.package(name, p, False, "fixed", expected_calls=n)
                for p, n in zip(paths, (None, VOLUME))]
    a, b = packages
    assert a[0] == b[0] and a[2] == b[2] and a[4] != b[4]
    trust = {label: file_json(p / "trust.json") for label, p in zip(("fixed", ARM), paths)}
    report = dict(source_sha256=a[0], abi_sha256=digest((paths[0] / "abi.json").read_bytes()), trust=trust)
    if name != "Buckets":
        assumptions = file_json(paths[0] / "assumptions.json")
        assert assumptions == file_json(paths[1] / "assumptions.json")
        assert assumptions["profile"] == "abi-only" and assumptions["acknowledgement"] == "true-only"
        report["assumptions"] = assumptions
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        cases, rows, refs = replay(rpc, name, paths, packages)
    for label, package in zip(("fixed", ARM), packages):
        assert image(*package[3:]).items() <= rows[label].items()
    report["guarded_references"] = refs
    tabulate(name, cases, rows, report, summary, calls)
    assert set(report["success_delta_gas"]) == {e["name"] for e in a[2] if e["type"] == "function"}
    return report


def table(rows):
    return "".join("\t".join(map(str, row)) + "\n" for row in rows)


def measure(base):
    summary = [["contract", "setting", "runtime_B", "deploy", "ok_count", "revert_count", "success_gas",
                "revert_gas", "calls_gas", "total_gas", "total_minus_default"]]
    calls = [["contract", "transaction", "group", "outcome", "default", ARM, "delta", *REFERENCES]]
    report = dict(tools=toolchain.activate(), hardfork="Cancun", engine="fixed", trust_policy="native",
                  expected_calls={"fixed": None, ARM: VOLUME},
                  token_sha256={k: digest(hexfile(ROOT / f"backend/token.{k}.hex")) for k in ("creation", "runtime")})
    report["contracts"] = {name: run(name, base, summary, calls) for name in ("Product", "Buckets", "Treasury")}
    return {"summary.tsv": table(summary), "calls.tsv": table(calls),
            "measurements.json": json.dumps(report, indent=2) + "\n"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    with TemporaryDirectory() as tmp:
        files = measure(Path(tmp))
    print(files["summary.tsv"], end="")
    for name, data in files.items():
        dest = RESULTS / "dispatch_volume" / name
        if args.write:
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(data)
        elif dest.read_text() != data:
            raise SystemExit(f"measurement differs from {dest}")


if __name__ == "__main__":
    main()
