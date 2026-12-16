"""Compare certified compact debit or fused ABI guard layouts under two Anvil histories."""
import argparse
import csv
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import token_mixed as mixed

bench = mixed.bench
profiles = mixed.profiles
OUT = bench.OUT / "debits"


def measure(root, *, fuse_widths=False):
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
    before_dir = OUT if fuse_widths else mixed.OUT
    earlier = json.loads((before_dir / "inputs.json").read_bytes())
    if fuse_widths:
        assert earlier["mixed_inputs_sha256"] == report["mixed_inputs_sha256"]
        report["debits_inputs_sha256"] = bench.digest((OUT / "inputs.json").read_bytes())
    output = {}
    for z in (0, 20):
        label = ("fused" if fuse_widths else "compact") + str(z)
        folder = root / label
        profiles.certify(folder, (100, z, "self1"), weights, direct=True, mixed_jumps=True,
                         compact_debits=True, fuse_widths=fuse_widths, requests=requests)
        init, rt, info = bench.fixed_image(folder / "package", True)
        assert all(info[k] == strict[k] for k in ("source_sha256", "abi", "assumptions_sha256"))
        key = ("compact" if fuse_widths else "mixed") + str(z)
        assert len(rt) < earlier["images"][key]["runtime_B"] and mixed.direct(rt)
        facts = profiles.check_package(folder, init, rt, strict)
        report["images"][label] = dict(facts, init_B=len(init), runtime_B=len(rt), zero_transfer_percent=z)
        for series, trial in mixed.receipts(init, rt, strict).items():
            assert trial["history"] == baseline["histories"][series]
            with (before_dir / (series + ".tsv")).open() as f:
                old = list(csv.DictReader(f, delimiter="\t"))
            gas = output.setdefault(series, [["case", "method", "status"], *trial["rows"]])
            gas[0].extend([key, label, f"delta{z}"])
            for row, source, cost in zip(gas[1:], old, trial["costs"], strict=True):
                assert row[:3] == [source[k] for k in ("case", "method", "status")]
                before = int(source[key])
                assert cost <= before
                row.extend([before, cost, cost - before])
    return {k+".tsv": bench.tsv(rows) for k, rows in output.items()} | {
        "inputs.json": json.dumps(report, indent=2, sort_keys=True)+"\n"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fuse-widths", action="store_true",
                        help="compare fused address checks against the published compact debit layouts")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    if not __debug__:
        parser.error("enable assertions")
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        output = measure(Path(folder), fuse_widths=args.fuse_widths)
    destination = bench.OUT / "widths" if args.fuse_widths else OUT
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
