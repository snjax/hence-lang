"""Replay the V1 network prefix with RPC access lists on CREATE and CALL."""
from hashlib import sha256
import json
from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory

import service_receipts
import verify_market
import verify_market_history as market


# Per-transaction gas cross-checked on Cancun Anvil for these access lists.
GAS = [234113, 234113, 747008, 748908, 91811, 34353]


def fixture(directory):
    """Derive six receipts, retaining the recorded gas prices and contract images."""
    source = service_receipts.ROOT / "bench/results/v1-market/replay"
    for name in ("registry.creation.hex", "registry.runtime.hex"):
        copyfile(source / name, directory / name)
    meta = json.loads((source / "inputs.json").read_bytes())
    rows = [json.loads(line) for line in (source / "history.jsonl").read_bytes().splitlines()[:6]]
    header, *lines = (source / "gas.tsv").read_text().splitlines()[:7]
    assert [r["type"] for r in rows] == ["CREATE"] * 5 + ["CALL"]
    assert (rows[-1]["role"], rows[-1]["input"]) == ("poolA", "0x06fdde03")

    def entry(role, *keys):
        return dict(address=meta["addresses"][role], storageKeys=[f"0x{k:064x}" for k in keys])

    access = [
        [entry("tokenB")],
        [entry("tokenA")],
        [entry("poolA", 0)],
        [entry("poolB", 0, 0)],
        [entry("registry")],
        [entry("poolA", 1), entry("tokenA"), entry("poolA", 0, 0)],
    ]
    balances = meta["initialBalances"].copy()
    gas = [header]
    for row, line, items, expected in zip(rows, lines, access, GAS, strict=True):
        assert row["ok"] and not row["children"] and row["value"] == 0 and "accessList" not in row
        row["accessList"] = items
        prefix, previous = line.rsplit("\t", 1)
        # Every duplicate incurs intrinsic gas. Only name() reads a listed
        # slot (poolA[0]), reducing its single SLOAD from 2100 to 100.
        used = int(previous) + sum(2400 + 1900 * len(item["storageKeys"]) for item in items)
        if row["type"] == "CALL":
            used -= 2000
        assert used == expected
        gas.append(f"{prefix}\t{used}")
        balances[row["from"]] -= used * row["effectiveGasPrice"]
        row["balances"] = balances.copy()

    history = "".join(json.dumps(row) + "\n" for row in rows).encode()
    prices = ("\n".join(gas) + "\n").encode()
    meta.pop("anvil", None)
    meta.update(transactions=len(rows), nested=0, gasUsed=sum(GAS), closingBalances=balances,
                sha256=sha256(history).hexdigest(), gasSha256=sha256(prices).hexdigest())
    (directory / "history.jsonl").write_bytes(history)
    (directory / "gas.tsv").write_bytes(prices)
    (directory / "inputs.json").write_text(json.dumps(meta))


def main():
    files = verify_market.emit(service_receipts.ROOT / "examples/historical")
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        fixture(directory)
        _, report, trust = market.certify(files, directory, directory / "History.lean")
        assert report["transactions"] == 6 and report["nested"] == 0 and report["gasUsed"] == sum(GAS)
        assert report["serviceNetwork"]["deployments"] == 5
        assert any(".networkDelivery." in f["name"] for f in trust["additional"])
        assert {f["provider"] for f in trust["additional"]} == {"native_decide"}
    print("Verified RPC access lists on five CREATE receipts and a warm Market read")


if __name__ == "__main__":
    main()
