"""A/B replay of two certified Fixed images on the same observed-reserve history."""
import argparse
import json
import os
from pathlib import Path
import sys

from auto_compare import ROOT, digest
from fixed_profile import RESULTS, package
from run import chain, check_gas_schedule, hexfile, toolchain

sys.path.insert(0, str(ROOT / "scripts"))
from test_fixed_measured_market import exercise

OUT = RESULTS / "measured_market"


class Receipts:
    """Record mined transactions without changing the common test driver."""
    def __init__(self, rpc, init):
        self.rpc = rpc
        self.prefix = "0x" + init.hex()
        self.market = None
        self.history = []
        self.cost = []
        self.names = {rpc.keccak((m + "(uint256,uint256)").encode())[:10]: m for m in ("sellX", "sellY")}

    def __getattr__(self, key):
        return getattr(self.rpc, key)

    def send(self, tx):
        receipt = self.rpc.send(tx)
        ok = int(receipt["status"], 16)
        data = tx["data"]
        if "to" not in tx and data.startswith(self.prefix):
            assert not self.market and ok and len(data) == len(self.prefix) + 128
            self.market = receipt["contractAddress"]
            # Compare constructor arguments, excluding only the variable code.
            data = "0x" + data[len(self.prefix):]
            label = "create"
        elif self.market and tx.get("to") == self.market:
            label = self.names.get(data[:10], "internal-selector")
        else:
            label = "fixture"
        self.history.append((label, ok, dict(tx, data=data), receipt["contractAddress"], chain.logs(receipt)))
        self.cost.append(int(receipt["gasUsed"], 16))
        return receipt


def trial(path, report):
    source, native, abi, init, rt = package("MeasuredMarket", path, True, "fixed")
    assumptions = json.loads((path / "assumptions.json").read_bytes())
    assert assumptions["profile"] == "abi-only" and assumptions["acknowledgement"] == "true-only"
    assert assumptions["requires"] == "Coverage.SupportedSeries"
    for key, value in dict(source_sha256=source, abi=abi, assumptions=assumptions).items():
        assert report.setdefault(key, value) == value
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        record = Receipts(rpc, init)
        exercise(record, path)
    report.setdefault("images", []).append(dict(
        init_bytes=len(init), runtime_bytes=len(rt), init_sha256=digest(init), runtime_sha256=digest(rt),
        native_obligations=native, trust_sha256=digest((path / "trust.json").read_bytes())))
    return record


def measure(before, after):
    version, sha, *_ = toolchain.TOOLS["anvil"]
    toolchain.verify(toolchain.BIN / "anvil", sha)
    os.environ["PATH"] = str(toolchain.BIN) + os.pathsep + os.environ["PATH"]
    report = dict(anvil=version, hardfork="Cancun", engine="fixed", trust="native")
    for part in ("creation", "runtime"):
        report["token_" + part + "_sha256"] = digest(hexfile(ROOT / "backend" / f"token.{part}.hex"))
    old, new = (trial(p, report) for p in (before, after))
    assert old.history == new.history
    assert report["images"][0]["runtime_sha256"] != report["images"][1]["runtime_sha256"]
    report["history_sha256"] = digest(json.dumps(old.history, sort_keys=True).encode())
    rows = [["method", "amount", "minimum", "status", "separate", "shared", "shared_minus_separate"]]
    for (label, ok, tx, _, _), a, b in zip(old.history, old.cost, new.cost, strict=True):
        if label == "fixture":
            assert a == b
            continue
        n = minimum = "-"
        if label in ("sellX", "sellY"):
            args = tx["data"][10:]
            assert len(args) == 128
            n, minimum = int(args[:64], 16), int(args[64:], 16)
        rows.append([label, n, minimum, "ok" if ok else "revert", a, b, b - a])
    assert len(rows) == 12 and rows[1][0] == "create"
    calls = rows[2:]
    for label in ("ok", "revert", "all"):
        subset = [r for r in calls if label == "all" or r[3] == label]
        rows.append(["calls", "-", "-", label, *(sum(r[k] for r in subset) for k in range(4, 7))])
    rows.append(["deploy+calls", "-", "-", "all", *(rows[1][k] + rows[-1][k] for k in range(4, 7))])
    return {"gas.tsv": "".join("\t".join(map(str, row)) + "\n" for row in rows),
            "inputs.json": json.dumps(report, indent=2, sort_keys=True) + "\n"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("separate", type=Path)
    parser.add_argument("shared", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("enable assertions")
    results = measure(args.separate.resolve(), args.shared.resolve())
    print(results["gas.tsv"], end="")
    for name, text in results.items():
        if args.write:
            OUT.mkdir(parents=True, exist_ok=True)
            (OUT / name).write_text(text)
        else:
            assert (OUT / name).read_text() == text, name


if __name__ == "__main__":
    main()
