"""Render compact, reproducible Cancun benchmark tables from the full local JSON reports."""
import argparse
import json
import re
from pathlib import Path

from audit import BINARY, FORMULAS, OPERATIONS, STATEFUL, check_bytes, check_release, sources
from toolchain import HERE, ROOT, TOOLS

WORK = ROOT / ".work"
OUT = HERE / "results"
PROFILES = (*BINARY, *STATEFUL)
SNAPSHOT = OUT / "measurements.json"
TOOLS_EXPECTED = {name: fields[0] for name, fields in TOOLS.items()}
FAMILIES = ("solc", "solar", "lithe")
SETTINGS = {f"{mode}/{runs}" for mode in ("solc/legacy", "solc/viaIR", "solar/gas", "solar/size")
            for runs in (1, 200, 10_000, 1_000_000)} | {"lithe/prague"}


def load(name):
    return json.loads((WORK / (name + ".json")).read_text())


def check_report(report):
    assert report["tools"] == TOOLS_EXPECTED and report["fork"] == "cancun"
    labels = [s for row in report["results"] for s in row["settings"]
              if s not in {"candidate", "experimental"}]
    assert sorted(labels) == sorted(SETTINGS)
    assert report["results"][0]["settings"] == ["candidate"]


def metrics(name, row):
    for key in ("creation_bytes", "runtime_bytes", "deploy", "deploy_with_value"):
        if key in row:
            yield key, {"": row[key]}
    if name in BINARY:
        for label, calls in row["calls"].items():
            yield label, {str(k): gas for k, gas in enumerate(calls["gas"])}
    else:
        for label, total in row["totals"].items():
            calls = row.get("calls", row)[label]
            assert calls and sum(calls.values()) == total
            yield label, calls


def measurements():
    arithmetic, formulas, pools = load("arithmetic"), load("formula"), load("variants")
    pools["liquidity"] = load("liquidity.gas")
    original = load("token.original")
    assert set(arithmetic) == set(OPERATIONS) and set(formulas) == set(FORMULAS) and set(pools) == set(STATEFUL)
    check_report(original)
    assert original["matches_fixed_digests"]
    assert original["results"][1:] == pools["token"]["results"][2:]
    reports = {**arithmetic, **formulas, **pools}
    for name in BINARY:
        for row in reports[name]["results"]:
            for calls in row["calls"].values():
                del calls["execution"]  # redundant with receipt gas and calldata
    return dict(sources=sources(), reports=reports, experiment=original["results"][0])


def snapshot(data):
    # Retain every individual receipt. Use one line per array of scalar values.
    text = json.dumps(data, indent=2)
    return re.sub(r'\[(?:\s*(?:"[^"\\]*"|\d+),?)+\s*\]', lambda m: json.dumps(json.loads(m[0])), text) + "\n"


def tables(data, artifacts=None):
    assert data["sources"] == sources(), "benchmark source changed"
    reports, original = data["reports"], data["experiment"]
    assert set(reports) == set(PROFILES)
    for pool in ("v1", "stable", "liquidity"):
        assert reports[pool]["token_sha256"] == reports["token"]["results"][0]["runtime_sha256"]
    check_bytes(original, ROOT / "experiment/token/creation.hex", ROOT / "experiment/dispatch/erc20.runtime.hex")
    versions = [["tool", "version", "binary_sha256"]]
    for tool, (version, digest, *_) in TOOLS.items():
        versions.append([tool, version, digest])
    images = [["profile", "creation_sha256", "runtime_sha256"]]
    summary = [["profile", "metric", "n", "wins", "ties", "candidate", *FAMILIES, "previous", "experiment"]]
    details = [["profile", "metric", "case", "candidate", *FAMILIES, "candidate_minus_best"]]
    for name in PROFILES:
        report = reports[name]
        check_report(report)
        rows = report["results"]
        check_release(name, report, artifacts)
        images.append([name, rows[0]["creation_sha256"], rows[0]["runtime_sha256"]])
        actual = dict(metrics(name, rows[0]))
        others = {label: dict(metrics(name, r)) for r in rows[1:] for label in r["settings"]}
        if name not in BINARY and name != "liquidity":
            assert rows[1]["settings"] == ["experimental"]
        previous = others.pop("experimental", None)
        legacy = dict(metrics(name, original)) if name == "token" else None
        for key, cases in actual.items():
            per_family = [[groups[key] for label, groups in others.items() if label.startswith(f + "/")]
                          for f in FAMILIES]
            assert all(row.keys() == cases.keys() for family in per_family for row in family)
            wins = ties = 0
            for case, value in cases.items():
                best = [min(row[case] for row in family) for family in per_family]
                delta = value - min(best)
                wins += delta < 0
                ties += delta == 0
                if case and (name not in BINARY or case == "0" or
                             (name in FORMULAS and key in {FORMULAS[name][1], "overflow"})):
                    details.append([name, key, case, value, *best, delta])
            # Minimize the whole group for one compiler setting, preserving
            # the distinction from a sum of independently chosen call minima.
            totals = [min(sum(row.values()) for row in family) for family in per_family]
            controls = [sum(row[key].values()) if row else "-" for row in (previous, legacy)]
            summary.append([name, key, len(cases), wins, ties, sum(cases.values()), *totals, *controls])
    eth = reports["v1"]["historical_eth_context"]
    check_bytes(eth, ROOT / "experiment/uniswap/upstream/exchange.txt", ROOT / "experiment/uniswap/original.hex")
    context = [["profile", "runtime_bytes", "deploy", "setup_via_registry", *eth["writes"]],
               ["eth_erc20", eth["runtime_bytes"], eth["deploy"], eth["setup_via_registry"], *eth["writes"].values()]]
    images.append(["eth_erc20", eth["creation_sha256"], eth["runtime_sha256"]])
    return dict(tools=versions, images=images, summary=summary, calls=details, historical=context)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O, the input checks require assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--offline", action="store_true", help="read tracked receipts instead of local benchmark output")
    mode.add_argument("--write", action="store_true", help="replace tracked results instead of comparing")
    parser.add_argument("--artifacts", type=Path, help="read hex files and certificate outputs from a release directory")
    args = parser.parse_args()
    data = json.loads(SNAPSHOT.read_text()) if args.offline else measurements()
    rendered_tables = tables(data, args.artifacts)
    if args.write:
        OUT.mkdir(exist_ok=True)
        SNAPSHOT.write_text(snapshot(data))
    elif not args.offline and json.loads(SNAPSHOT.read_text()) != data:
        raise ValueError("changed measurements or benchmark sources")
    for name, rows in rendered_tables.items():
        path = OUT / (name + ".tsv")
        rendered = "".join("\t".join(map(str, row)) + "\n" for row in rows)
        if args.write:
            path.write_text(rendered)
        elif path.read_text() != rendered:
            raise ValueError(f"changed measurements in {path}")
        print(f"{path.relative_to(ROOT)} ({len(rows)-1} rows)")


if __name__ == "__main__":
    main()
