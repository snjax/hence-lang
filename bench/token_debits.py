"""Compare certified debit, guard and indexed exit layouts under two Anvil histories."""
import argparse
import csv
import json
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

import token_mixed as mixed

bench = mixed.bench
profiles = mixed.profiles
OUT = bench.OUT / "debits"
WIDTHS = bench.OUT / "widths"
INDEXED = bench.OUT / "indexed"
HOT = bench.OUT / "hot"


def measure(root, *, fuse_widths=False, compact_indexed=False, hot=False):
    fuse_widths = fuse_widths or compact_indexed or hot
    baseline = json.loads((mixed.OUT / "inputs.json").read_bytes())
    inputs = (profiles.STRICT / "inputs.json").read_bytes()
    assert bench.digest(inputs) == baseline["strict_inputs_sha256"]
    strict = json.loads(inputs)
    assert strict["hardfork"] == "Cancun" and strict["strict_static"]
    assert bench.toolchain.activate() == strict["tools"]
    _, weights = profiles.training()
    assert weights == baseline["weights"]
    requests = root / "scope.json"
    requests.write_text(mixed.combined_scope({
        "strict": dict(requests=profiles.REQUESTS.read_text()),
        "positive": dict(requests=(mixed.OUT / "positive.json").read_text())}))
    assert bench.digest(requests.read_bytes()) == baseline["scope_requests_sha256"]
    report = dict(images={}, scope_requests_sha256=baseline["scope_requests_sha256"],
                  mixed_inputs_sha256=bench.digest((mixed.OUT / "inputs.json").read_bytes()))
    if hot:
        before_dir, previous, forms = INDEXED, "indexed", [("hot", True), ("shift", False)]
        report["expected_calls"] = 100_000
    elif compact_indexed:
        before_dir, previous, forms = WIDTHS, "fused", [("indexed", True)]
    elif fuse_widths:
        before_dir, previous, forms = OUT, "compact", [("fused", False)]
    else:
        before_dir, previous, forms = mixed.OUT, "mixed", [("compact", False)]
    earlier = json.loads((before_dir / "inputs.json").read_bytes())
    if fuse_widths:
        assert earlier["mixed_inputs_sha256"] == report["mixed_inputs_sha256"]
        report["debits_inputs_sha256"] = bench.digest((OUT / "inputs.json").read_bytes())
    if compact_indexed or hot:
        assert earlier["debits_inputs_sha256"] == report["debits_inputs_sha256"]
        report["widths_inputs_sha256"] = bench.digest((WIDTHS / "inputs.json").read_bytes())
    if hot:
        assert earlier["widths_inputs_sha256"] == report["widths_inputs_sha256"]
        report["indexed_inputs_sha256"] = bench.digest((INDEXED / "inputs.json").read_bytes())
    output = {}
    for (kind, indexed), z in product(forms, (0, 20)):
        label = kind + str(z)
        folder = root / label
        profiles.certify(folder, (report.get("expected_calls", 100), z, "self1"), weights, direct=True, mixed_jumps=True,
                         compact_debits=True, fuse_widths=fuse_widths, compact_indexed=indexed,
                         requests=requests)
        init, rt, info = bench.fixed_image(folder / "package", True)
        assert all(info[k] == strict[k] for k in ("source_sha256", "abi", "assumptions_sha256"))
        key = previous + str(z)
        assert mixed.direct(rt)
        if hot:
            assert rt.count(bytes.fromhex("207402" + "00"*20 + "17")) == (3 if indexed else 0)
        else:
            assert len(rt) < earlier["images"][key]["runtime_B"]
        facts = profiles.check_package(folder, init, rt, strict)
        report["images"][label] = dict(facts, init_B=len(init), runtime_B=len(rt), zero_transfer_percent=z)
        for series, trial in mixed.receipts(init, rt, strict).items():
            assert trial["history"] == baseline["histories"][series]
            with (before_dir / (series + ".tsv")).open() as f:
                old = list(csv.DictReader(f, delimiter="\t"))
            gas = output.setdefault(series, [["case", "method", "status"], *trial["rows"]])
            if kind == "shift":
                gas[0].extend([label, f"hotMinusShift{z}"])
            else:
                gas[0].extend([key, label, f"delta{z}"])
            for row, source, cost in zip(gas[1:], old, trial["costs"], strict=True):
                assert row[:3] == [source[k] for k in ("case", "method", "status")]
                before = int(source[key])
                if kind == "shift":
                    fast = row[gas[0].index("hot"+str(z))]
                    if row[0] != "create" and row[1] != "deploy+calls":
                        assert fast <= cost
                    row.extend([cost, fast - cost])
                    continue
                if hot:
                    if row[1:3] == ["calls", "all"]:
                        assert cost < before
                elif not compact_indexed or row[0] == "create" or row[1] == "deploy+calls":
                    assert cost <= before
                row.extend([before, cost, cost - before])
    return {k+".tsv": bench.tsv(rows) for k, rows in output.items()} | {
        "inputs.json": json.dumps(report, indent=2, sort_keys=True)+"\n"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    compare = parser.add_mutually_exclusive_group()
    compare.add_argument("--fuse-widths", action="store_true",
                         help="compare fused address checks against the published compact debit layouts")
    compare.add_argument("--compact-indexed", action="store_true",
                         help="compare shared exits and unlimited allowance masks against the fused layouts")
    compare.add_argument("--hot-indexed", action="store_true",
                         help="compare 100,000-call fused and indexed forecasts against 100-call layouts")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    if not __debug__:
        parser.error("enable assertions")
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        output = measure(Path(folder), fuse_widths=args.fuse_widths, compact_indexed=args.compact_indexed,
                         hot=args.hot_indexed)
    destination = HOT if args.hot_indexed else INDEXED if args.compact_indexed else WIDTHS if args.fuse_widths else OUT
    for name, contents in output.items():
        if args.write:
            destination.mkdir(exist_ok=True)
            (destination / name).write_text(contents)
        else:
            assert (destination / name).read_text() == contents, name
        if name.endswith(".tsv"):
            print(name, contents.splitlines()[-1])


if __name__ == "__main__":
    main()
