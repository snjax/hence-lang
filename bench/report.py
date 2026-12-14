"""Render compact, reproducible Cancun benchmark tables from the full local JSON reports."""
import argparse
import hashlib
import json

from toolchain import HERE, ROOT, TOOLS

WORK = ROOT / ".work"
OUT = HERE / "results"
OPS = ("add", "sub", "mul", "div")
PROFILES = (*OPS, "token", "v1", "stable")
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


def check_image(name, row):
    folder = WORK if name in OPS else ROOT / "backend"
    for kind in ("creation", "runtime"):
        raw = bytes.fromhex((folder / f"{name}.{kind}.hex").read_text().strip().removeprefix("0x"))
        assert len(raw) == row[kind + "_bytes"]
        assert hashlib.sha256(raw).hexdigest() == row[kind + "_sha256"], (name, kind)


def metrics(name, row):
    for key in ("creation_bytes", "runtime_bytes", "deploy", "deploy_with_value"):
        if key in row:
            yield key, {"": row[key]}
    if name in OPS:
        for label, calls in row["calls"].items():
            yield label, {str(k): gas for k, gas in enumerate(calls["gas"])}
    else:
        for label, total in row["totals"].items():
            calls = row.get("calls", row)[label]
            assert calls and sum(calls.values()) == total
            yield label, calls


def reports():
    arithmetic, pools, original = load("arithmetic"), load("variants"), load("token.original")
    assert set(arithmetic) == set(OPS) and set(pools) == {"v1", "token", "stable"}
    check_report(original)
    assert original["matches_fixed_digests"]
    assert original["results"][1:] == pools["token"]["results"][2:]
    for pool in ("v1", "stable"):
        assert pools[pool]["token_sha256"] == pools["token"]["results"][0]["runtime_sha256"]
    return {**arithmetic, **pools}, original["results"][0]


def tables():
    data, original = reports()
    versions = [["tool", "version", "binary_sha256"]]
    for tool, (version, digest, *_) in TOOLS.items():
        versions.append([tool, version, digest])
    images = [["profile", "creation_sha256", "runtime_sha256"]]
    summary = [["profile", "metric", "n", "wins", "ties", "candidate", *FAMILIES, "previous", "experiment"]]
    details = [["profile", "metric", "case", "candidate", *FAMILIES, "candidate_minus_best"]]
    for name in PROFILES:
        report = data[name]
        check_report(report)
        rows = report["results"]
        check_image(name, rows[0])
        images.append([name, rows[0]["creation_sha256"], rows[0]["runtime_sha256"]])
        actual = dict(metrics(name, rows[0]))
        others = {label: dict(metrics(name, r)) for r in rows[1:] for label in r["settings"]}
        if name not in OPS:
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
                if case and (name not in OPS or case == "0"):
                    details.append([name, key, case, value, *best, delta])
            # Minimize the whole group for one compiler setting, preserving
            # the distinction from a sum of independently chosen call minima.
            totals = [min(sum(row.values()) for row in family) for family in per_family]
            controls = [sum(row[key].values()) if row else "-" for row in (previous, legacy)]
            summary.append([name, key, len(cases), wins, ties, sum(cases.values()), *totals, *controls])
    eth = data["v1"]["historical_eth_context"]
    context = [["profile", "runtime_bytes", "deploy", "setup_via_registry", *eth["writes"]],
               ["eth_erc20", eth["runtime_bytes"], eth["deploy"], eth["setup_via_registry"], *eth["writes"].values()]]
    images.append(["eth_erc20", eth["creation_sha256"], eth["runtime_sha256"]])
    return dict(tools=versions, images=images, summary=summary, calls=details, historical=context)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O, the input checks require assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace tracked results instead of comparing")
    args = parser.parse_args()
    if args.write:
        OUT.mkdir(exist_ok=True)
    for name, rows in tables().items():
        path = OUT / (name + ".tsv")
        rendered = "".join("\t".join(map(str, row)) + "\n" for row in rows)
        if args.write:
            path.write_text(rendered)
        elif path.read_text() != rendered:
            raise ValueError(f"changed measurements in {path}")
        print(f"{path.relative_to(ROOT)} ({len(rows)-1} rows)")


if __name__ == "__main__":
    main()
