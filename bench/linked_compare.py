"""Compare linked pool bytecode with the same history on 17 pinned builds."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import linked_pair
import linked_stable
from liquidity import Liquidity
from linked_deploy import Package
from run import chain, check_gas_schedule, toolchain
from v1 import Profile as V1, digest

COMPILERS = ("candidate", "solc", "solar", "lithe")


def sources(package, folder):
    """Keep the benchmark sources and compiler settings, matching the asset and pricing constants."""
    hashes = {}
    for suffix in ("sol", "lithe"):
        filename = package.name + "." + suffix
        program = (toolchain.HERE / filename).read_text()
        for index, key in enumerate(package.order[:-1]):
            value = package.addresses[key]
            old = 30 + 10*index
            if suffix == "sol":
                # Decimal constants avoid address literal checksum rules.
                before, after = f"address({old})", f"address({int(value, 16)})"
            else:
                before, after = f"0x{old:040x}", value
            assert program.count(before) == 1, (filename, before)
            program = program.replace(before, after)
        if package.name in ("V1", "Liquidity") and package.net_permille != 997:
            # Use only the two pricing factors. Leave unrelated constants untouched.
            formulas = (("997 * (y - dy)", "997 * (dx >> 161") if suffix == "sol" else
                        ("Uint.wrappingMul(997, capped)", "Uint.wrappingMul(997, Uint.wrappingSub(y, dy))"))
            for formula in formulas:
                assert program.count(formula) == 1
                program = program.replace(formula, formula.replace("997", str(package.net_permille)))
        (folder / filename).write_text(program)
        hashes[filename] = digest(program.encode())
    return hashes


def flatten(measurements):
    rows = {}
    for name, value in measurements.items():
        if isinstance(value, dict):
            rows.update({name + "." + key: gas for key, gas in value.items()})
        else:
            rows[name] = value
    return rows


def run(folder):
    versions = toolchain.activate()
    package = Package(folder)
    variants = {package.candidate: ["candidate"]}
    with TemporaryDirectory() as scratch:
        hashes = sources(package, Path(scratch))
        identifiers = None
        for label, (creation, runtime, selectors) in toolchain.builds(package.name, Path(scratch)):
            if identifiers is None:
                identifiers = selectors
            assert identifiers == selectors, label
            variants.setdefault((bytes.fromhex(creation), bytes.fromhex(runtime)), []).append(label)
    assert sum(map(len, variants.values())) == 18
    results = []
    for images, settings in variants.items():
        print(package.name, ", ".join(settings), flush=True)
        with chain.anvil() as rpc:
            check_gas_schedule(rpc)
            profile = {"Stable": linked_stable.Profile, "Liquidity": Liquidity, "V1": V1}
            h = profile[package.name](rpc)
            assert h.selectors == identifiers
            gas = package.deploy(h, images)
            if package.name == "Stable":
                calls, failures = linked_stable.history(h, package.addresses, extended=True)
            else:
                calls, failures = linked_pair.history(h, package.addresses, lp=package.name == "Liquidity",
                                                       net_permille=package.net_permille)
        creation, runtime = images
        results.append(dict(settings=settings, creation_sha256=digest(creation), runtime_sha256=digest(runtime),
                            init_bytes=len(creation), runtime_bytes=len(runtime), deploy=gas,
                            calls=flatten(calls), reverts=failures))
    pricing = {"netPermille": package.net_permille} if package.net_permille != 997 else {}
    return dict(profile=package.name, **pricing, fork="cancun", tools=versions, addresses=package.addresses,
                linked_sha256=package.hashes, source_sha256=hashes, results=results)


def table(report):
    """Minimum per row and compiler, including all ties and refunds."""
    columns = {}
    for result in report["results"]:
        metrics = {k: result[k] for k in ("init_bytes", "runtime_bytes")}
        metrics.update(flatten({k: result[k] for k in ("deploy", "calls", "reverts")}))
        for setting in result["settings"]:
            columns[setting] = metrics
    candidate = columns["candidate"]
    assert all(row.keys() == candidate.keys() for row in columns.values())
    lines = [["metric", *COMPILERS, "candidate_minus_best_other"]]
    for metric in candidate:
        values = [min(row[metric] for setting, row in columns.items() if setting.split("/")[0] == compiler)
                  for compiler in COMPILERS]
        lines.append([metric, *values, values[0]-min(values[1:])])
    return "".join("\t".join(map(str, line)) + "\n" for line in lines)


def main():
    if not __debug__:
        raise SystemExit("Run this benchmark with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path, help="linked CREATE package")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", type=Path, help="output directory for JSON and TSV reports")
    mode.add_argument("--check", type=Path, help="reproduce both reports and compare to this directory")
    args = parser.parse_args()
    report = run(args.folder)
    tsv = table(report)
    print(tsv, end="")
    for suffix, data in (("json", json.dumps(report, indent=2) + "\n"), ("tsv", tsv)):
        name = report["profile"].lower() + "." + suffix
        if args.write:
            args.write.mkdir(parents=True, exist_ok=True)
            (args.write / name).write_text(data)
        if args.check and (args.check / name).read_text() != data:
            raise ValueError(f"measurement changed from {args.check / name}")


if __name__ == "__main__":
    main()
