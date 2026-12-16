"""Replay whole scalar histories on fresh bytecode, comparing size gates, filters and write tails."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

# auto_denials loads the scalar compiler and the same pinned toolchain.
import auto_denials
import auto_compare
import auto_tune
import auto_workload
import verify_auto
from run import chain, check_gas_schedule, hexfile, isolated, toolchain

OUT = toolchain.HERE / "results/grouped.json"
INPUTS = {"Allocation": auto_compare.OUTPUT, "Reserve": auto_compare.OUTPUT,
          "Redemption": auto_denials.OUTPUT}


def summary(cases, labels, row):
    assert list(row["gas"]) == list(cases)
    price = {"deploy": row["deploy"], "success": 0, "revert": 0}
    for k, c in cases.items():
        price["success" if c["status"] else "revert"] += row["gas"][k]
    return dict(labels=labels, **price, total=sum(price.values()), runtime_bytes=row["runtime_bytes"],
                init_sha256=row["init_sha256"], runtime_sha256=row["runtime_sha256"], gas=row["gas"])


def external(name, recorded):
    """Regenerate each external image and require the original per-transaction receipts."""
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        if name == "Redemption":
            tags, variants = auto_compare.images(
                rpc, name, methods=auto_denials.METHODS, initial=auto_denials.INITIAL)
            cases = auto_denials.scenario(rpc)
            baseline = recorded["references"]
        else:
            tags, variants = auto_compare.images(rpc, name)
            cases = auto_compare.scenario(name, tags)
            baseline = [r for r in recorded["measurements"] if r["labels"] != ["auto"]]
        assert cases == recorded["cases"] and list(cases) == list(recorded["cases"])
        families = {}
        for (slots, derived, (init, rt), labels), record in zip(variants, baseline, strict=True):
            with isolated(rpc):
                row = auto_compare.measure(rpc, init, rt, slots, derived, recorded["initial"], tags, cases)
            assert labels == record["labels"] and all(record[k] == v for k, v in row.items())
            family, = {key.removeprefix("derived/").split("/")[0] for key in labels}
            families.setdefault(family, []).append(summary(cases, labels, row))
        assert families.keys() == {"solar", "solc", "lithe"}
        best = {family: min(options, key=lambda r: (r["total"], r["runtime_bytes"]))
                for family, options in families.items()}
        return tags, best


def compare(name, path):
    archive = path.read_bytes()
    recorded = json.loads(archive)[name]
    for rel, digest in recorded["source_sha256"].items():
        assert auto_compare.digest((toolchain.ROOT / rel).read_bytes()) == digest
    profile = auto_workload.imported(archive, name)
    raw = auto_compare.source(name).read_bytes()
    parsed = verify_auto.parse(raw)
    tags, best = external(name, recorded)
    with TemporaryDirectory(dir=verify_auto.WORK) as tmp:
        winner, report = auto_tune.select(Path(tmp), raw, parsed, profile)
        measurements = report["candidates"]
        # The same proposals and sequence as before this search extension.
        def score(k):
            return measurements[k]["total"], measurements[k]["runtimeBytes"]

        early_value = [k for k in measurements if not k.endswith("-value")]
        before_value = min(early_value, key=score)
        unfiltered = [k for k in early_value if not k.endswith("-filtered")]
        before_filter = min(unfiltered, key=score)
        ordinary = [k for k in unfiltered if not k.endswith("-tail")]
        previous = min((k for k in ordinary if measurements[k]["router"] != "grouped"), key=score)
        before_tail = min(ordinary, key=score)
        print(name, previous, "->", before_tail, "->", before_filter, "->", before_value, "->", winner.name, flush=True)
        cases = recorded["cases"]
        rows = {}
        for selected in dict.fromkeys((previous, before_tail, before_filter, before_value, winner.name)):
            package = Path(tmp) / selected
            verify_auto.audit(package, raw, parsed, create=True, gas=True)
            plan = json.loads((package / "plan.json").read_bytes())
            init = hexfile(package / "creation.hex")
            rt = hexfile(package / "runtime.hex")
            with chain.anvil() as rpc:
                check_gas_schedule(rpc)
                row = auto_compare.measure(rpc, init, rt, plan["slots"], plan["derived"],
                                           recorded["initial"], tags, cases)
            receipt = measurements[selected]
            assert receipt["deploy"] == row["deploy"] and receipt["gas"] == row["gas"]
            assert receipt["runtimeSHA256"] == row["runtime_sha256"]
            rows[selected] = summary(cases, [selected], row)
            assert receipt["total"] == rows[selected]["total"]
        old, new = rows[previous], rows[winner.name]
        change = {k: new[k] - old[k] for k in ("runtime_bytes", "deploy", "success", "revert", "total")}
        assert change["total"] <= 0
        print(name, change, flush=True)
        return dict(input=str(path.relative_to(toolchain.ROOT)), archive_sha256=auto_compare.digest(archive),
                    source_sha256=recorded["source_sha256"], workload=json.loads(profile),
                    before=old, **({"before_tail": rows[before_tail]} if before_tail != before_filter else {}),
                    **({"before_filter": rows[before_filter]} if before_filter != before_value else {}),
                    **({"before_value": rows[before_value]} if before_value != winner.name else {}),
                    after=new, delta=change, external_best=best)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    flags = parser.add_mutually_exclusive_group(required=True)
    flags.add_argument("--write", action="store_true")
    flags.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    report = dict(tools=toolchain.activate(), hardfork="Cancun")
    for name, path in INPUTS.items():
        report[name] = compare(name, path)
    encoded = json.dumps(report, indent=2) + "\n"
    if args.write:
        OUT.write_text(encoded)
    elif OUT.read_text() != encoded:
        raise SystemExit(f"measurement differs from {OUT}")


if __name__ == "__main__":
    main()
