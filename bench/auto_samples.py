"""Compile new fixed-point and index workloads through the public auto CLI, then replay all variants."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from auto_compare import ROOT, digest, measure, scalar_abi
from inventory import raw
from run import MAX, chain, check_gas_schedule, hexfile, isolated, toolchain, word

SOURCES = toolchain.HERE / "auto_samples"
REPORT = toolchain.HERE / "results/auto_samples"
METHODS = {
    "FractionalMeter": {"credit": 1, "units": 0},
    "ParcelIndex": {"district": 1, "batch": 1, "page": 1},
    "SpotValue": {"value": 2},
}
CAP = 2**128 - 1
UNIT = 2**64


def initial(name):
    return {"accrued": 0} if name == "FractionalMeter" else {}


def package(name, path, verify):
    """Both routes check evidence for the supplied source and exact code before Anvil."""
    subprocess.run([sys.executable, ROOT / "scripts/hence_alpha.py", "verify" if verify else "build",
                    SOURCES / (name + ".hence"), path, "--engine", "auto"], check=True, cwd=ROOT)
    methods = METHODS[name]
    check = scalar_abi({m: (n, 1) for m, n in methods.items()}, methods.keys() - {"credit"})
    check(json.loads((path / "abi.json").read_bytes()))
    plan = json.loads((path / "plan.json").read_bytes())
    slots = {k: 0 for k in initial(name)}
    assert plan["slots"] == slots and not plan["derived"] and not plan.get("packing")
    return check, slots, (hexfile(path / "creation.hex"), hexfile(path / "runtime.hex"))


def scenarios(name, tags):
    # The expectations depend only on the input history, never on compiler output.
    state = initial(name)
    cases = {}

    def add(key, data, result=None, *, value=0, write=False):
        ok = result is not None
        mode = "staticViolation" if write else "return"
        assert key not in cases
        cases[key] = dict(input="0x"+data.hex(), value=value, status=ok, output=raw(result) if ok else "0x",
                          static=None if value else mode if ok else "revert", state=state.copy())

    def call(method, key, *args, suffix=b""):
        assert len(args) == METHODS[name][method]
        result = None
        if method == "credit":
            next_value = state["accrued"] + args[0]
            if next_value <= CAP:
                state["accrued"] = next_value
                result = next_value // UNIT
        elif method == "units":
            result = state["accrued"] // UNIT
        elif method == "value":
            if max(args) <= CAP:
                result = args[0] * args[1] // 2**96
        else:
            result = args[0] // {"district": 2**160, "batch": 256, "page": 100}[method]
        add(method+"."+key, tags[method]+b"".join(map(word, args))+suffix, result, write=method == "credit")

    if name == "FractionalMeter":
        call("units", "empty")
        call("credit", "fraction", UNIT-1)
        call("credit", "carry", 1)
        call("credit", "noop", 0, suffix=b"\x01")
        call("credit", "over", CAP-UNIT+1)
        call("credit", "maximum", CAP-UNIT)
        call("credit", "overAtCap", 1)
        call("credit", "fullWord", MAX)
        call("units", "atCap", suffix=b"\x00\xff")
    elif name == "SpotValue":
        for key, x, y in [("zero", 0, CAP), ("fraction", 2**96-1, 1), ("carry", 2**96, 1),
                          ("max", CAP, CAP), ("priceOver", CAP+1, 0), ("quantityOver", 0, CAP+1),
                          ("bothOver", MAX, MAX)]:
            call("value", key, x, y)
        call("value", "tail", 2**96+1, 17, suffix=b"\xff")
    else:
        for method, step in [("district", 2**160), ("batch", 256), ("page", 100)]:
            call(method, "zero", 0)
            call(method, "below", step-1)
            call(method, "exact", step)
            call(method, "maxTail", MAX, suffix=b"\x00\xff")
    for method, tag in tags.items():
        valid = tag + word(0)*METHODS[name][method]
        add(method+".short", valid[:-1])
        add(method+".value", valid, value=1)
    assert b"\xff"*4 not in tags.values()
    add("unknown", b"\xff"*4 + word(MAX)*2)
    add("empty", b"")
    return cases


def compare(rpc, name, package):
    check, slots, auto = package
    ids = {}
    for method, n in METHODS[name].items():
        sig = method + "(" + ",".join(["uint256"]*n) + ")"
        ids[sig] = rpc.keccak(sig.encode())[2:10]
    tags = {k.split("(")[0]: bytes.fromhex(v) for k, v in ids.items()}
    cases = scenarios(name, tags)
    images = {auto: ["auto"]}
    for label, (creation, runtime, signatures) in toolchain.builds(name, SOURCES, check_abi=check):
        assert ids == signatures, (name, label, signatures)
        images.setdefault((bytes.fromhex(creation), bytes.fromhex(runtime)), []).append(label)
    assert len({s for labels in images.values() for s in labels}) == 18
    rows = []
    for (creation, runtime), labels in images.items():
        with isolated(rpc):
            def views(state):
                return {"units": state["accrued"] // UNIT} if state else {}
            result = measure(rpc, creation, runtime, slots, {}, initial(name), tags, cases, views=views)
        rows.append(dict(labels=labels, **result))
    hashes = {ext: digest((SOURCES / (name + "." + ext)).read_bytes()) for ext in ("hence", "sol", "lithe")}
    return dict(source_sha256=hashes, cases=cases, measurements=rows)


def summary(contracts):
    """Choose one configuration per family, including deployment and all reverts."""
    lines = ["contract\tsetting\truntime_B\tdeploy\tok_calls\treverted_calls\tall_gas"]
    for name, test in contracts.items():
        best = {}
        for row in test["measurements"]:
            ok = sum(g for k, g in row["gas"].items() if test["cases"][k]["status"])
            bad = sum(row["gas"].values()) - ok
            total = row["deploy"] + ok + bad
            for label in row["labels"]:
                family = label.split("/")[0]
                rank = total, row["runtime_bytes"], label
                if family not in best or rank < best[family][0]:
                    best[family] = rank, [name, label, row["runtime_bytes"], row["deploy"], ok, bad, total]
        for _, row in best.values():
            lines.append("\t".join(map(str, row)))
    return "\n".join(lines)+"\n"


def calls(contracts):
    """Show independent minima to expose regressions hidden in the totals."""
    rows = ["contract\ttransaction\toutcome\tauto\tsolc_min\tsolar_min\tlithe_min\tauto_minus_best"]
    for name, table in contracts.items():
        cases = table["cases"]
        for key in ("deploy", "deploy_value", *cases):
            best = {}
            for row in table["measurements"]:
                gas = row["gas"][key] if key in cases else row[key]
                for label in row["labels"]:
                    family = label.split("/")[0]
                    best[family] = min(gas, best.get(family, gas))
            ok = key == "deploy" or key in cases and cases[key]["status"]
            ref = [best[k] for k in ("solc", "solar", "lithe")]
            fields = [name, key, "success" if ok else "revert", best["auto"], *ref, best["auto"] - min(ref)]
            rows.append("\t".join(map(str, fields)))
    return "\n".join(rows)+"\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    flags = parser.add_mutually_exclusive_group(required=True)
    flags.add_argument("--write", action="store_true")
    flags.add_argument("--check", action="store_true")
    parser.add_argument("--packages", type=Path, help="verify existing packages here instead of rebuilding")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    versions = toolchain.activate()
    with TemporaryDirectory() as tmp:
        folder = args.packages.resolve() if args.packages else Path(tmp)
        packages = {n: package(n, folder/n, args.packages is not None) for n in METHODS}
        with chain.anvil() as rpc:
            check_gas_schedule(rpc)
            contracts = {n: compare(rpc, n, p) for n, p in packages.items()}
    report = dict(tools=versions, hardfork="Cancun", contracts=contracts)
    table = summary(contracts)
    print(table, end="")
    for file, text in [("measurements.json", json.dumps(report, indent=2)+"\n"), ("summary.tsv", table),
                       ("calls.tsv", calls(contracts))]:
        path = REPORT / file
        if args.write:
            REPORT.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        elif path.read_text() != text:
            raise SystemExit(f"measurement differs from {path}")


if __name__ == "__main__":
    main()
