"""Certify SharePool with --skip-unlimited and compare it to the pinned uniform profiles."""
import argparse
import csv
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import share_pool_profiles as profiles

bench = profiles.bench
OUT = profiles.BASE.parent / "unlimited"
FORECASTS = (100, 100000)


def read(path):
    with path.open() as file:
        return list(csv.DictReader(file, delimiter="\t"))


def delegated(rows, requests):
    """Classify by allowance on entry, including reverted transfers and aliasing."""
    limits = {}
    modes = []
    for (method, a, b, amount, status), tx in zip(rows, requests, strict=True):
        caller = int(tx["from"], 16)
        mode = "-"
        if method == "approve" and status == "ok":
            limits[caller, a] = b  # approve(spender, value)
        if method == "transferFrom":
            key = a, caller  # transferFrom(owner, recipient, amount)
            available = limits.get(key, 0)
            mode = "max" if available == bench.MAX else "finite"
            if status == "ok" and mode == "finite":
                assert amount <= available
                limits[key] = available - amount
        modes.append(mode)
    return modes


def tables(root):
    baseline = json.loads((profiles.BASE / "inputs.json").read_bytes())
    pinned = json.loads((profiles.OUT / "inputs.json").read_bytes())
    assert bench.toolchain.activate() == baseline["tools"]
    assert bench.digest(profiles.SOURCE.read_bytes()) == baseline["source_sha256"]
    for part, digest in baseline["token"].items():
        assert bench.digest(bench.hexfile(bench.ROOT / f"backend/token.{part}.hex")) == digest
    info = {k: pinned[k] for k in ("tools", "source_sha256", "token", "hardfork", "history_sha256",
                                   "assumptions_sha256", "native_obligations")}
    assert info.items() <= baseline.items()
    raw = profiles.REQUESTS.read_bytes()
    info["requests_sha256"] = bench.digest(raw)
    assert info["requests_sha256"] == pinned["requests_sha256"]
    requests = json.loads(raw)
    count = len(requests)
    assert count == 57
    info.update(images={}, allow_constructor_suffix=True, weights="uniform")
    prior = read(profiles.OUT / "gas.tsv")
    summary = {r["profile"]: r for r in read(profiles.OUT / "settings.tsv")}
    labels = list(prior[0])[:5]
    gas = [[r[k] for k in labels] for r in prior]
    totals = [["profile", "init_B", "runtime_B", "deploy", "success", "revert", "calls", "total"]]
    tradeoffs = [["expected", "extra_deploy", "saved_calls", "extra_total",
                  "first_cheaper_call_count", "first_cheaper_whole_series"]]
    modes = None
    for n in FORECASTS:
        before, after = f"uniform{n}", f"unlimited{n}"
        image, measured, rows, costs = profiles.replay(root / after, baseline)
        assert [[str(x) for x in r] for r in rows] == [r[:5] for r in gas]
        if modes is None:
            modes = delegated(rows[1:1+count], requests)
            assert modes.count("max") == 2 and modes.count("finite") == 7
        assert image["runtime_sha256"] != pinned["images"][before]["runtime_sha256"]
        info["images"].update({before: pinned["images"][before], after: image})
        ref = [int(r[before]) for r in prior]
        assert [ref[0], *ref[-4:]] == [int(summary[before][k]) for k in totals[0][3:]]
        assert sum(ref[1:1+count]) == ref[-2] and ref[0] + ref[-2] == ref[-1]
        totals.extend([[before, *(summary[before][k] for k in totals[0][1:])], [after, *measured]])
        labels.extend([before, after])
        for line, old, new in zip(gas, ref, costs, strict=True):
            line.extend([old, new])
        for i, mode in enumerate(modes, 1):
            if mode == "max":
                assert costs[i] < ref[i]
            if mode == "-":
                assert costs[i] == ref[i]
        extra, saved = costs[0] - ref[0], ref[-2] - costs[-2]
        assert extra > 0 and saved > 0
        tradeoffs.append([n, extra, saved, extra-saved, extra*count//saved+1, extra//saved+1])
    refs = [r["image"] for r in read(profiles.OUT / "competitors.tsv")
            if r["series"] == "strict" and r["objective"] == "calls"]
    labels.extend([*refs, "allowance"])
    info["references"] = {name: baseline["images"][name] for name in refs}
    for i, (line, strict) in enumerate(zip(gas, read(profiles.BASE / "gas.tsv"), strict=True)):
        assert line[:5] == [strict[k] for k in labels[:5]] and line[5] == int(strict["v00"])
        line.extend(strict[k] for k in refs)
        line.append(modes[i-1] if 1 <= i <= count else "-")
    return {"settings.tsv": bench.tsv(totals), "gas.tsv": bench.tsv([labels, *gas]),
            "payback.tsv": bench.tsv(tradeoffs),
            "inputs.json": json.dumps(info, sort_keys=True, indent=2) + "\n"}


def publish(outputs, write):
    for name in ("settings.tsv", "payback.tsv"):
        print(outputs[name], end="")
    for name, data in outputs.items():
        if write:
            OUT.mkdir(exist_ok=True)
            (OUT / name).write_text(data)
        else:
            assert (OUT / name).read_text() == data, name


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    if not __debug__:
        parser.error("enable assertions")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        for n in FORECASTS:
            profiles.certify(root / f"unlimited{n}", n, {}, skip_unlimited=True)
        publish(tables(root), args.write)


if __name__ == "__main__":
    main()
