"""Certify Fixed Token with and without shared pair reads, then reprice two Cancun histories."""
import argparse
import json
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

import token_mixed as mixed

bench, profiles = mixed.bench, mixed.profiles
OUT = bench.OUT / "pairs"


def measure(root):
    inputs = (profiles.STRICT / "inputs.json").read_bytes()
    strict = json.loads(inputs)
    source = (mixed.OUT / "inputs.json").read_bytes()
    baseline = json.loads(source)
    assert bench.digest(inputs) == baseline["strict_inputs_sha256"]
    assert strict["hardfork"] == "Cancun" and strict["strict_static"]
    assert bench.toolchain.activate() == strict["tools"]
    requests = root / "scope.json"
    requests.write_text(mixed.combined_scope({
        "strict": dict(requests=profiles.REQUESTS.read_text()),
        "positive": dict(requests=(mixed.OUT / "positive.json").read_text())}))
    assert bench.digest(requests.read_bytes()) == baseline["scope_requests_sha256"]
    report = dict(mixed_inputs_sha256=bench.digest(source), scope_requests_sha256=baseline["scope_requests_sha256"],
                  expected_calls=50, weights="uniform", images={})
    output = {}
    for zero, pair in product((0, 20), (False, True)):
        label = ("pairs" if pair else "base") + str(zero)
        folder = root / label
        profiles.certify(folder, (50, zero, "uniform"), {"uniform": None}, direct=True, mixed_jumps=True,
                         compact_debits=True, fuse_widths=True, compact_indexed=True, compact_pairs=pair,
                         requests=requests)
        init, rt, info = bench.fixed_image(folder / "package", True)
        assert all(info[k] == strict[k] for k in ("source_sha256", "abi", "assumptions_sha256"))
        assert mixed.direct(rt)
        facts = profiles.check_package(folder, init, rt, strict)
        report["images"][label] = dict(facts, init_B=len(init), runtime_B=len(rt),
                                       compact_pairs=pair, zero_transfer_percent=zero)
        for name, trial in mixed.receipts(init, rt, strict).items():
            assert trial["history"] == baseline["histories"][name]
            rows = output.setdefault(name, [["case", "method", "status"], *trial["rows"]])
            rows[0].append(label)
            if pair:
                rows[0].append(f"delta{zero}")
            for row, current, gas in zip(rows[1:], trial["rows"], trial["costs"], strict=True):
                assert row[:3] == current[:3]
                if pair:
                    delta = gas - row[-1]
                    if row[0] == "create" or row[1] == "deploy+calls":
                        assert delta < 0
                    elif row[1] in ("approve", "transfer", "transferFrom"):
                        assert delta == 0
                    row.extend([gas, delta])
                else:
                    row.append(gas)
    return {k + ".tsv": bench.tsv(rows) for k, rows in output.items()} | {
        "inputs.json": json.dumps(report, indent=2, sort_keys=True) + "\n"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    if not __debug__:
        parser.error("enable assertions")
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        output = measure(Path(folder))
    for name, contents in output.items():
        if args.write:
            OUT.mkdir(exist_ok=True)
            (OUT / name).write_text(contents)
        else:
            assert (OUT / name).read_text() == contents, name
        if name.endswith(".tsv"):
            print(name, contents.splitlines()[-1])


if __name__ == "__main__":
    main()
