"""Replay bounded scalar histories on verified auto images and pinned external compilers."""
import argparse
import json
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_compare as bench
sys.path.insert(0, str(bench.ROOT / "scripts"))
import auto_tune
import verify_auto
from run import MAX, chain, check_gas_schedule, hexfile, isolated, toolchain, word

ROOT = toolchain.ROOT
OUT = toolchain.HERE / "results" / "auto_affine"
RATE = "Rate"
CAP = (1 << 112) - 1
# (write entry, visible views, storage cap, fixed divisor)
MODELS = {
    "Batches": ("deliver", ("packed", "remaining"), 10000, 7),
    "Tranches": ("issue", ("complete", "progress"), 5000, 11),
    "Sharing": ("distribute", ("proceeds", "accrued"), 10000, 3),
    RATE: ("add", ("price",), CAP, None),
}


def source(name):
    return ROOT / "examples/auto" / ("curves" if name == RATE else "affine") / (name + ".hence")


def values(name, total, units):
    """Independent integer model of all logical slots, including private ones."""
    if name == RATE:
        return dict(budget=total, units=units, rate=total // units)
    whole, rest = divmod(total, MODELS[name][3])
    if name == "Batches":
        return dict(received=total, boxes=whole, loose=rest)
    if name == "Tranches":
        return dict(issued=total, tranches=whole)
    assert name == "Sharing" and rest == 0
    return dict(received=total, net=total - whole, fee=whole)


def views(state):
    if "units" in state:
        return {"price": state["rate"]}
    if "net" in state:
        return {"proceeds": state["net"], "accrued": state["fee"]}
    if "issued" in state:
        return {"complete": state["tranches"], "progress": state["issued"] % 11}
    return {"packed": state["boxes"], "remaining": state["loose"]}


def interface(rpc, name):
    write, reads, _, _ = MODELS[name]
    methods = {write: (2 if name == RATE else 1, False)} | {m: (0, True) for m in reads}
    signatures = {m: m + "(" + ",".join(["uint256"]*n) + ")" for m, (n, _) in methods.items()}
    tags = {m: bytes.fromhex(rpc.keccak(sig.encode())[2:10]) for m, sig in signatures.items()}
    return tags, {sig: tags[m].hex() for m, sig in signatures.items()}, bench.scalar_abi(methods, reads)


def scenario(name, tags):
    write, reads, limit, step = MODELS[name]
    total, units = 0, 1
    cases = {}

    def record(label, data, output=None, *, view=False, value=0):
        mode = "revert" if output is None else "return" if view else "staticViolation"
        assert label not in cases
        cases[label] = dict(input="0x"+data.hex(), value=value, status=output is not None,
                            output=output or "0x", static=None if value else mode,
                            state=values(name, total, units))

    def probe(label, suffix=b""):
        for method, n in views(values(name, total, units)).items():
            record(label+"."+method, tags[method]+suffix, bench.raw(n), view=True)

    def move(label, amount, count=0, *, suffix=b""):
        nonlocal total, units
        data = tags[write] + word(amount) + (word(count) if name == RATE else b"") + suffix
        ok = total + amount <= limit and units + count <= limit
        if name == "Sharing":
            ok = ok and amount % step == 0
        if ok:
            total += amount
            units += count
        record(label, data, "0x" if ok else None)

    probe("initial")
    move("zero", 0)
    if name == RATE:
        move("first", 137, 2)
        move("again", 345, 0, suffix=b"\xab\x00")
        move("incrementUnits", 0, 1)
        move("unitsOverflow", 1, MAX)
        move("bothOverflow", MAX, MAX)
    else:
        move("first", step*7)
        move("again", 3 if name == "Sharing" else 1, suffix=b"\xab\x00")
        move("fraction", step - 1)
        move("carry", step)
    probe("middle")
    move("overflow", MAX)
    move("overCap", limit - total + 1)
    if name == RATE:
        move("nearCap", CAP - total, CAP - units - 1)
        move("last", 0, 1)
        move("excessUnits", 0, 1)
    else:
        move("last", limit - total - int(name == "Sharing"))
    move("excess", 3 if name == "Sharing" else 1)
    probe("final", b"\x00\xff")
    for method, selector in tags.items():
        data = selector if method in reads else selector + word(0) * (2 if name == RATE else 1)
        record(method+".short", data[:-1])
        record(method+".value", data, value=1)
        unknown = data[:3] + bytes([data[3] ^ 1]) + data[4:]
        assert unknown[:4] not in tags.values()
        record(method+".unknown", unknown)
    record("empty", b"")
    return cases


def references(name, layout):
    """Hand-optimised references. The compiler may eliminate all computed fields."""
    write, reads, limit, width = MODELS[name]
    sol = ["// SPDX-License-Identifier: MIT", "pragma solidity >=0.8.34 <0.10.0;", f"contract {name} {{"]
    lithe = ['import "std/uint";']
    abort = "then { const err : bytes := 0x; forward err; }"
    if name != RATE:
        assert layout == "derived"
        sol += ["    uint256 private n;",
                f"    function {write}(uint256 x) external {{ unchecked {{",
                "        uint256 old = n;", f"        require(x <= {limit} - old);"]
        lithe += ["storage is record { n : uint; }", "deploy() is {}",
                  f"external function {write}(const x : uint) raises forwarded is {{",
                  "  const old : uint := storage.n;",
                  f"  if x > Uint.wrappingSub({limit}, old) {abort}"]
        outputs = (f"n / {width}", f"n % {width}")
        lithe_outputs = tuple("storage." + x for x in outputs)
        if name == "Sharing":
            sol.append("        require(x % 3 == 0);")
            lithe.append("  if x % 3 > 0 " + abort)
            outputs = ("n - n / 3", "n / 3")
            lithe_outputs = ("Uint.wrappingSub(storage.n, storage.n / 3)", "storage.n / 3")
        sol += ["        n = old + x;", "    } }"]
        lithe += ["  storage.n := Uint.wrappingAdd(old, x);", "}"]
    else:
        # Two words, one packed word, or one packed word with a zero initial value.
        bias = int(layout == "biased")
        if layout in ("derived", "stored"):
            sol += ["    uint256 private budget;", "    uint256 private units = 1;"]
            lithe += ["storage is record { budget : uint; units : uint; }",
                      "deploy() is { storage.units := 1; }"]
            if layout == "stored":
                sol.append("    uint256 private rate;")
                lithe[1] = "storage is record { budget : uint; units : uint; rate : uint; }"
            b, u, bl, ul = "budget", "units", "storage.budget", "storage.units"
        else:
            sol.append(f"    uint256 private packed = {(1-bias) << 112};")
            lithe += ["storage is record { packed : uint; }",
                      "deploy() is {}" if bias else f"deploy() is {{ storage.packed := {1 << 112}; }}"]
            b, bl = f"(packed & {CAP})", f"(storage.packed & {CAP})"
            u = "((packed >> 112) + 1)" if bias else "(packed >> 112)"
            ul = "Uint.wrappingAdd(storage.packed >> 112, 1)" if bias else "(storage.packed >> 112)"
        sol += ["    function add(uint256 x, uint256 y) external { unchecked {",
                f"        uint256 a = {b};", f"        require(x <= {CAP} - a);",
                f"        uint256 c = {u};", f"        require(y <= {CAP} - c);"]
        lithe += ["external function add(const x : uint; const y : uint) raises forwarded is {",
                  f"  const a : uint := {bl};", f"  if x > Uint.wrappingSub({CAP}, a) {abort}",
                  f"  const c : uint := {ul};", f"  if y > Uint.wrappingSub({CAP}, c) {abort}"]
        if layout in ("derived", "stored"):
            if layout == "stored":
                sol.append("        rate = (a + x) / (c + y);")
                lithe += ["  const divisor : uint := Uint.wrappingAdd(c, y);",
                          "  storage.rate := if divisor > 0 then Uint.wrappingAdd(a, x) / divisor else 0;"]
            sol += ["        budget = a + x;", "        units = c + y;"]
            lithe += ["  storage.budget := Uint.wrappingAdd(a, x);", "  storage.units := Uint.wrappingAdd(c, y);"]
        else:
            sol.append("        packed += x | (y << 112);")
            lithe.append("  storage.packed := Uint.wrappingAdd(storage.packed, x | (y << 112));")
        sol += ["    } }"]
        lithe += ["}"]
        outputs, lithe_outputs = (f"{b} / {u}",), (f"if {ul} > 0 then {bl} / {ul} else 0",)
        if layout == "stored":
            outputs, lithe_outputs = ("rate",), ("storage.rate",)
    for view, s, l in zip(reads, outputs, lithe_outputs, strict=True):
        sol.append(f"    function {view}() external view returns (uint256) {{ unchecked {{ return {s}; }} }}")
        lithe.append(f"external view function {view}() : uint is {l}")
    return {"sol": "\n".join(sol + ["}", ""]), "lithe": "\n".join(lithe + [""])}


def reference_storage(name, layout):
    if name != RATE:
        return {"n": 0}, lambda row: values(name, row["n"], 1)
    if layout == "stored":
        return {"budget": 0, "units": 1, "rate": 2}, None
    if layout == "derived":
        return {"budget": 0, "units": 1}, lambda row: values(name, row["budget"], row["units"])

    def unpack(row):
        high, low = divmod(row["packed"], 1 << 112)
        return values(name, low, high + int(layout == "biased"))
    return {"packed": 0}, unpack


def layouts(name):
    return ("stored", "derived", "packed", "biased") if name == RATE else ("derived",)


def external(name, layout, signatures, check):
    """Group identical byte strings only after validating every build."""
    images = {}
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        for ext, content in references(name, layout).items():
            (folder / f"{name}.{ext}").write_text(content)
        for label, (init, rt, actual) in toolchain.builds(name, folder, check_abi=check):
            assert signatures == actual, (name, label, signatures, actual)
            images.setdefault((bytes.fromhex(init), bytes.fromhex(rt)), []).append(label)
    return images


def fingerprints(name):
    hashes = {source(name).name: bench.digest(source(name).read_bytes())}
    for layout in layouts(name):
        for ext, content in references(name, layout).items():
            hashes[f"{layout}/{name}.{ext}"] = bench.digest(content.encode())
    return hashes


def workload(raw, cases):
    calls = [dict(name=k, sender=i % 2, input=tx["input"], value=tx["value"],
                  expect="success" if tx["status"] else "revert", output=tx["output"])
             for i, (k, tx) in enumerate(cases.items())]
    return verify_auto.obj(dict(version=1, source_sha256=bench.digest(raw), calls=calls))


def compare(rpc, name):
    raw = source(name).read_bytes()
    tags, signatures, check_abi = interface(rpc, name)
    cases = scenario(name, tags)
    profile = workload(raw, cases)
    start = values(name, 0, 1)
    rows = []

    def replay(labels, layout, init, rt, slots, derived, unpack=None):
        with isolated(rpc):
            row = bench.measure(rpc, init, rt, slots, derived, start, tags, cases, views=views, unpack=unpack)
        rows.append(dict(labels=labels, layout=layout, slots=slots, derived=derived, **row))
        return row

    parsed = verify_auto.parse(raw)
    auto_rows = []
    for pack in ((False, True) if name == RATE else (False,)):
        with TemporaryDirectory(dir=verify_auto.WORK) as tmp:
            winner, report = auto_tune.select(Path(tmp), raw, parsed, profile, pack=pack)
            prefix = "auto/pack/" if pack else "auto/"
            print(name, "winner", prefix + winner.name, flush=True)
            for selected in dict.fromkeys(("default", winner.name)):
                path = Path(tmp) / selected
                verify_auto.audit(path, raw, parsed, create=True)
                check_abi(json.loads((path / "abi.json").read_bytes()))
                plan = json.loads((path / "plan.json").read_bytes())
                init, rt = hexfile(path / "creation.hex"), hexfile(path / "runtime.hex")
                unpack = None
                if pack:
                    assert plan["packing"] == [dict(low="budget", high="units", bits=112, bias=1)]
                    assert plan["slots"] == {"budget": 0}
                    def unpack(physical):
                        hi, lo = divmod(physical["budget"], 1 << 112)
                        return dict(budget=lo, units=hi+1)
                row = replay([prefix+selected], "generated", init, rt, plan["slots"], plan["derived"], unpack)
                if pack:
                    rows[-1]["packing"] = plan["packing"]
                auto_rows.append(rows[-1])
                predicted = report["candidates"][selected]
                assert row["runtime_sha256"] == predicted["runtimeSHA256"]
                assert row["init_sha256"] == predicted["creationSHA256"]
                assert list(row["gas"].items()) == list(predicted["gas"].items())
                assert row["deploy"] == predicted["deploy"]

    elected = min(auto_rows, key=lambda row: (score(cases, row)["total"], row["runtime_bytes"]))
    for layout in layouts(name):
        slots, unpack = reference_storage(name, layout)
        images = external(name, layout, signatures, check_abi)
        print(name, layout, len(images), "distinct reference images", flush=True)
        for (init, rt), labels in images.items():
            replay(labels, layout, init, rt, slots, {}, unpack=unpack)
    return dict(sources=fingerprints(name), selectors=signatures, initial=start, cases=cases,
                winner=elected["labels"][0], measurements=rows)


def collect():
    tools = toolchain.activate()
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        return dict(tools=tools, hardfork="Cancun", contracts={name: compare(rpc, name) for name in MODELS})


def family(row):
    # One emitted image can result from more than one optimizer setting.
    return {label.split("/")[0] for label in row["labels"]}


def score(cases, row):
    costs = {name: 0 for name in ("read", "write", "revert")}
    assert list(row["gas"]) == list(cases)
    for key, tx in cases.items():
        mode = "revert" if not tx["status"] else "read" if tx["static"] == "return" else "write"
        costs[mode] += row["gas"][key]
    return dict(runtime=row["runtime_bytes"], deploy=row["deploy"], **costs,
                total=row["deploy"] + sum(costs.values()))


def tables(report):
    assert report["tools"] == {k: v[0] for k, v in toolchain.TOOLS.items()}
    assert report["hardfork"] == "Cancun" and list(report["contracts"]) == list(MODELS)
    compilers = ("solc", "solar", "lithe")
    labels = {"lithe/prague"}
    for runs in (1, 200, 10_000, 1_000_000):
        labels.update(f"{key}/{runs}" for key in ("solc/viaIR", "solc/legacy", "solar/gas", "solar/size"))
    summary = ["contract\tcompiler\tlayout\tsetting\truntime_B\tdeploy\treads\twrites\treverts\ttotal\tauto_minus_total"]
    calls = ["contract\ttransaction\toutcome\tauto\tsolc_min\tsolar_min\tlithe_min\tauto_minus_best\tbest_layout\tbest_setting"]
    for name, table in report["contracts"].items():
        assert fingerprints(name) == table["sources"] and values(name, 0, 1) == table["initial"]
        tags = {sig.split("(")[0]: bytes.fromhex(v) for sig, v in table["selectors"].items()}
        cases, rows = table["cases"], table["measurements"]
        assert list(scenario(name, tags).items()) == list(cases.items())
        assert set(r["layout"] for r in rows) == set(layouts(name)) | {"generated"}
        for layout in layouts(name):
            settings = [k for r in rows if r["layout"] == layout for k in r["labels"]]
            assert sorted(settings) == sorted(labels), (name, layout)
        auto, = [r for r in rows if table["winner"] in r["labels"]]
        default, = [r for r in rows if "auto/default" in r["labels"]]
        for row in rows:
            assert all(type(n) == int and n > 0 for n in (*row["gas"].values(), row["deploy"], row["deploy_value"]))
            score(cases, row)
        best = score(cases, auto)
        assert best["total"] <= score(cases, default)["total"]

        def setting(row, compiler):
            return next(key for key in row["labels"] if key.split("/")[0] == compiler)

        def show(compiler, row):
            s = score(cases, row)
            columns = [name, compiler, row["layout"], setting(row, compiler), *s.values(), best["total"] - s["total"]]
            summary.append("\t".join(map(str, columns)))

        def rank(row):
            s = score(cases, row)
            return s["total"], s["runtime"]

        generated = [row for row in rows if row["layout"] == "generated"]
        assert min(generated, key=rank) is auto
        show("auto", auto)
        for row in generated:
            assert family(row) == {"auto"} and len(row["labels"]) == 1
            if row["labels"][0].startswith("auto/pack/"):
                assert name == RATE and row["slots"] == {"budget": 0}
                assert row["packing"] == [dict(low="budget", high="units", bits=112, bias=1)]
            else:
                assert "packing" not in row
            if row is not auto:
                show("auto", row)
        if name == RATE:
            assert sum("auto/pack/default" in r["labels"] for r in generated) == 1
        choices = {f: [row for row in rows if f in family(row)] for f in compilers}
        for compiler, candidates in choices.items():
            for layout in layouts(name):
                show(compiler, min((r for r in candidates if r["layout"] == layout), key=rank))

        for key in ("deploy", "deploy_value", *cases):
            def gas(row):
                return row["gas"][key] if key in cases else row[key]
            winners = {c: min(candidates, key=gas) for c, candidates in choices.items()}
            compiler = min(compilers, key=lambda c: gas(winners[c]))
            lowest = winners[compiler]
            ok = key == "deploy" or key in cases and cases[key]["status"]
            columns = [name, key, "success" if ok else "revert", gas(auto), *map(gas, winners.values()),
                       gas(auto) - gas(lowest), lowest["layout"], setting(lowest, compiler)]
            calls.append("\t".join(map(str, columns)))
    return {"summary": "\n".join(summary)+"\n", "calls": "\n".join(calls)+"\n"}


def save(report, write):
    files = tables(report)
    files = {OUT / (k+".tsv"): v for k, v in files.items()}
    files[OUT / "receipts.json"] = json.dumps(report, indent=2)+"\n"
    for path, content in files.items():
        if write:
            OUT.mkdir(exist_ok=True)
            path.write_text(content)
        elif path.read_text() != content:
            raise SystemExit(f"mismatch in {path}")
    print(files[OUT / "summary.tsv"], end="")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    action = cli.add_mutually_exclusive_group(required=True)
    action.add_argument("--write", action="store_true", help="rebuild, verify and record results")
    action.add_argument("--check", action="store_true", help="rebuild, verify and compare with records")
    action.add_argument("--offline", action="store_true", help="check sources and recompute tables from records")
    args = cli.parse_args()
    if not __debug__:
        cli.error("assertions must be enabled")
    save(json.loads((OUT / "receipts.json").read_bytes()) if args.offline else collect(), args.write)
