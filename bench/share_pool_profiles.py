"""Certify and replay four Fixed dispatch profiles on the exact SharePool comparison history."""
import argparse
import csv
import json
import subprocess
import sys
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

import liquidity_compilers as bench

BASE = bench.SHARE.out
REQUESTS = BASE / "requests.json"
SOURCE = bench.ROOT / "examples/fixed/SharePool.lean"
OUT = BASE.parent / "profiles"


def frequencies():
    with bench.chain.anvil() as rpc:
        methods = {rpc.keccak(sig.encode())[:10]: name for name, sig in bench.share.PUBLIC.items()}
    counts = Counter(methods[tx["data"][:10]] for tx in json.loads(REQUESTS.read_bytes()))
    assert sum(counts.values()) == 57 and counts.keys() == bench.share.PUBLIC.keys()
    return dict(sorted(counts.items()))


def certify(folder, expected, weights, *, skip_unlimited=False):
    args = [sys.executable, "-B", bench.ROOT / "scripts/hence_alpha.py", "certify", SOURCE, folder,
            "--engine", "fixed", "--trust", "native", "--allow-constructor-suffix", "--optimize",
            "--expected-calls", str(expected), "--pair-scope", REQUESTS]
    if skip_unlimited:
        args.append("--skip-unlimited")
    for method, count in weights.items():
        args.extend(["--call-weight", f"{method}={count}"])
    subprocess.run(args, check=True, cwd=bench.ROOT)


def replay(folder, baseline):
    package = folder / "package"
    assert json.loads((package / "abi.json").read_bytes()) == baseline["abi"]
    assert bench.digest((package / "assumptions.json").read_bytes()) == baseline["assumptions_sha256"]
    trust, scope = (json.loads(path.read_bytes()) for path in
                    (package / "trust.json", folder / "PairScope.lean.trust.json"))
    for report in (trust, scope):
        assert report["policy"] == "native" and report["theorem"] == "Hence.Request.delivered"
        assert all(item["provider"] == "native_decide" for item in report["additional"])
    assert len(trust["additional"]) == baseline["native_obligations"]
    assert len(scope["additional"]) == len(trust["additional"]) + 1
    assert scope["sourceProofSHA256"] == bench.digest((folder / "PairScope.lean").read_bytes())
    init, rt = (bench.hexfile(package / f"{part}.hex") for part in ("creation", "runtime"))
    with bench.chain.anvil() as rpc:
        bench.check_gas_schedule(rpc)
        assert rpc.call("eth_blockNumber") == "0x0"
        record = bench.History(rpc, init, bench.SHARE, strict=True)
        bench.share.exercise(record, package, history_only=True)
        assert bench.share.requests(record.history) == REQUESTS.read_text()
        assert bench.digest(json.dumps(record.history, sort_keys=True).encode()) == baseline["history_sha256"]
        assert bench.controls(record, init, rt) == {"constructor_suffix": True}
    image = dict(creation_sha256=bench.digest(init), runtime_sha256=bench.digest(rt),
                 trust_sha256=bench.digest((package / "trust.json").read_bytes()),
                 scope_sha256=scope["sourceProofSHA256"],
                 scope_native_obligations=len(scope["additional"]))
    rows, costs = bench.tally(record)
    return image, [len(init), len(rt), costs[0], *costs[-4:]], rows, costs


def competitors(baseline):
    # Compare whole builds for each objective, without choosing a winner per transaction.
    table = [["series", "compiler", "objective", "image", "setting", "deploy", "calls", "total"]]
    for path in (BASE, bench.CALL.out):
        ref = json.loads((path / "inputs.json").read_bytes())
        for key in ("history_sha256", "tools", "abi", "source_sha256", "token", "hardfork"):
            assert ref[key] == baseline[key]
        with (path / "settings.tsv").open() as file:
            settings = list(csv.DictReader(file, delimiter="\t"))
        with (path / "gas.tsv").open() as file:
            receipts = list(csv.DictReader(file, delimiter="\t"))
        assert receipts[0]["method"] == "create"
        assert [r["method"] for r in receipts[-2:]] == ["calls", "deploy+calls"]
        for tool in bench.TOOLS:
            if tool == "fixed":
                continue
            builds = [s for s in settings if s["setting"].startswith(tool + "/")]
            for objective in ("calls", "total"):
                best = min(builds, key=lambda s: int(s[objective]))
                image = best["image"]
                assert image in ref["images"]
                assert best["deploy"] == receipts[0][image]
                assert best["calls"] == receipts[-2][image] and best["total"] == receipts[-1][image]
                assert int(best["calls"]) == sum(int(r[image]) for r in receipts[1:] if r["method"] in bench.share.PUBLIC)
                assert int(best["total"]) == int(best["deploy"]) + int(best["calls"])
                table.append([path.name, tool, objective,
                              *(best[k] for k in ("image", "setting", "deploy", "calls", "total"))])
    return bench.tsv(table)


def measure(root):
    baseline = json.loads((BASE / "inputs.json").read_bytes())
    assert bench.toolchain.activate() == baseline["tools"]
    assert bench.digest(SOURCE.read_bytes()) == baseline["source_sha256"]
    for part, digest in baseline["token"].items():
        assert bench.digest(bench.hexfile(bench.ROOT / f"backend/token.{part}.hex")) == digest
    with (BASE / "gas.tsv").open() as file:
        original = list(csv.reader(file, delimiter="\t"))
    assert original[0][5] == "v00"
    gas = [row[:5] for row in original]
    counts = frequencies()
    report = {k: baseline[k] for k in ("history_sha256", "tools", "source_sha256", "token", "hardfork",
                                       "assumptions_sha256", "native_obligations")}
    report.update(requests_sha256=bench.digest(REQUESTS.read_bytes()), counts=counts, images={})
    settings = [["profile", "expected", "weights", "init_B", "runtime_B", "deploy",
                 "success", "revert", "calls", "total"]]
    for n in (100, 100000):
        for label, weights in (("uniform", {}), ("observed", counts)):
            name = f"{label}{n}"
            folder = root / name
            certify(folder, n, weights)
            image, summary, rows, costs = replay(folder, baseline)
            assert [[str(x) for x in row] for row in rows] == [r[:5] for r in original[1:]]
            if name == "uniform100":
                assert costs == [int(r[5]) for r in original[1:]]
                for key in ("creation_sha256", "runtime_sha256"):
                    assert image[key] == baseline["images"]["v00"][key]
            report["images"][name] = image
            settings.append([name, n, label, *summary])
            gas[0].append(name)
            for row, cost in zip(gas[1:], costs, strict=True):
                row.append(cost)
    return {"settings.tsv": bench.tsv(settings), "gas.tsv": bench.tsv(gas),
            "inputs.json": json.dumps(report, sort_keys=True, indent=2) + "\n",
            "competitors.tsv": competitors(baseline)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("enable assertions")
    with TemporaryDirectory() as tmp:
        outputs = measure(Path(tmp))
    print(outputs["settings.tsv"], end="")
    for filename, data in outputs.items():
        if args.write:
            OUT.mkdir(exist_ok=True)
            (OUT / filename).write_text(data)
        else:
            assert (OUT / filename).read_text() == data, filename


if __name__ == "__main__":
    main()
