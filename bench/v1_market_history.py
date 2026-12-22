"""Export timed ETH receipts for both runs of the pinned Uniswap V1 workload."""
import argparse
from collections import defaultdict
import csv
from hashlib import sha256
import json
import os
from pathlib import Path

from anvil_history import balances, descendants, record, serialize
import v1_market as v1

ROOT = v1.toolchain.ROOT
OUT = v1.OUT / "replay"
INDICES = {"tokenA": 1, "tokenB": 1, "poolA": 0, "poolB": 0, "registry": 2}
CLIENTS = ("poolA", "poolB")
PARTS = ("creation", "runtime")
START = 2_100_000_000


class Timed:
    """Choose the next timestamp by height, including after snapshot restores."""
    def __init__(self, rpc):
        self.rpc = rpc

    def __getattr__(self, name):
        return getattr(self.rpc, name)

    def send(self, tx):
        number = int(self.call("eth_blockNumber"), 16)
        self.call("evm_setNextBlockTimestamp", START + 10 * number)
        return self.rpc.send(tx)


def manifest(paths, images):
    return [{part: dict(path=str(path.relative_to(ROOT) if path.is_relative_to(ROOT) else path.name),
                        bytes=len(code), sha256=sha256(code).hexdigest())
             for part, path, code in zip(PARTS, pair, image, strict=True)}
            for pair, image in zip(paths, images, strict=True)]


def replay(historical, *, package=None, minimum_initial=10**9, fee=(997, 1000)):
    name = "V1" if historical else "Market"
    paths = [[ROOT / f"backend/{label}.{part}.hex" for part in PARTS] for label in ("market", "token")]
    paths.append([OUT / f"registry.{part}.hex" for part in PARTS])
    if historical:
        paths[0] = [v1.EXCHANGE / "upstream/exchange.txt", v1.EXCHANGE / "original.hex"]
    elif package is not None:
        paths[0] = [package / f"{part}.hex" for part in PARTS]
    if package is None or historical:
        assert minimum_initial == 10**9 and fee == (997, 1000)
    pinned = json.loads((v1.OUT / "record.json").read_bytes())
    with v1.chain.anvil() as base:
        v1.check_gas_schedule(base)
        rpc = Timed(base)
        assert rpc.call("eth_blockNumber") == "0x0"
        orig, token, info = v1.images(rpc)
        exchange = orig if historical else tuple(map(v1.hexfile, paths[0]))
        info["users"] = rpc.call("eth_accounts")[:3]
        trial = v1.Market(rpc, info, token, exchange, minimum_initial=minimum_initial, fee=fee)
        trial.run(historical)
        expected = pinned["deployed"][name.lower()]
        if package is None or historical:
            assert info["deployed"] == expected
            assert v1.digest([trial.evidence, trial.probes]) == pinned["evidenceSHA256"][name.lower()]
        else:
            for role, image in INDICES.items():
                actual = info["deployed"][role]
                assert actual["address"] == expected[role]["address"]
                if image != 0:
                    assert actual == expected[role]
        registry = v1.factory(trial.s, trial.t, trial.p)
        images = [exchange, token, registry]
        roles = tuple(INDICES)
        codes = {role: images[i] for role, i in INDICES.items()}
        addresses = {role: data["address"] for role, data in info["deployed"].items()}
        accounts = info["users"] + list(addresses.values())
        initial = balances(rpc.call, accounts, "0x0")
        methods = {selector: label for label, selector in trial.s.items() if len(selector) <= 10}
        rows, gas = record(rpc.call, roles, codes, methods, accounts=accounts, clients=CLIENTS,
                           check_failures=True)
        # Three malformed buy probes use throwaway snapshots.
        assert len(rows) == len(INDICES) + len(trial.rows) - 3 == 173
        assert all(r["timestamp"] == START + 10*i for i, r in enumerate(rows))
        assert {r["method"] for r in rows if r["type"] == "CALL" and r["ok"]} == {
            *info["methods"], "receive"}
    files = serialize(rows, gas, name)
    for part, code in zip(PARTS, registry, strict=True):
        files[f"registry.{part}.hex"] = "0x" + code.hex() + "\n"
    metadata = dict(indices=INDICES, addresses=addresses, initialBalances=initial,
                    closingBalances=rows[-1]["balances"], transactions=len(rows),
                    nested=sum(1 for r in rows for _ in descendants(r)), gasUsed=sum(gas),
                    deployOrder=roles, hardfork="Cancun", anvil=v1.toolchain.TOOLS["anvil"][0],
                    images=manifest(paths, images), column=name,
                    sha256=sha256(files["history.jsonl"].encode()).hexdigest(),
                    gasSha256=sha256(files["gas.tsv"].encode()).hexdigest())
    files["inputs.json"] = json.dumps(metadata, indent=2, sort_keys=True)+"\n"
    return files, rows, gas


def normalize(row):
    # Forwarded gas depends on the parent implementation. Keep complete call
    # shape, values, logs and response bytes, even under a reverting parent.
    exclude = {"gas", "gasUsed", "balances", "effectiveGasPrice", "children"}
    return {k: v for k, v in row.items() if k not in exclude} | {
        "children": [normalize(c) for c in row["children"]]}


def attach_original(files, original):
    assert json.loads(files["inputs.json"])["initialBalances"] == json.loads(original["inputs.json"])["initialBalances"]
    for name, content in original.items():
        if name.startswith("registry."):
            assert content == files[name]
        else:
            files[f"v1/{name}"] = content


def compare():
    files, new, costs = replay(False)
    original, old, baseline = replay(True)
    attach_original(files, original)
    # Undo only the fees before comparing ETH, including after failed transactions.
    paid = [defaultdict(int), defaultdict(int)]
    with (v1.OUT / "gas.tsv").open() as f:
        pinned = list(csv.DictReader(f, delimiter="\t"))
    assert len(pinned) == len(new)-1
    groups = defaultdict(list)
    for a, b, x, y in zip(new, old, costs, baseline, strict=True):
        for fees, row, used in zip(paid, (a, b), (x, y), strict=True):
            fees[row["from"]] += used * row["effectiveGasPrice"]
        assert {k: v+paid[0][k] for k, v in a["balances"].items()} == {
            k: v+paid[1][k] for k, v in b["balances"].items()}
        i = a["index"]
        if i == len(new):
            # Missing account word: Market reverts, V1 reads address zero.
            assert a["method"] == "balanceOf" and len(a["input"]) == 10
            assert not a["ok"] and b["ok"] and int(b["output"], 16) == 1
            assert normalize(a) == normalize(dict(b, output="0x", error="execution reverted", ok=False))
            continue
        assert normalize(a) == normalize(b), i
        observed = pinned[i-1]
        expected = a["role"] if a["type"] == "CREATE" else a["method"]
        assert observed["method"] == expected and (observed["result"] != "revert") == a["ok"]
        assert (x, y) == (int(observed["market"]), int(observed["v1"])), i
        groups[observed["phase"], expected, a["ok"]].append((x, y))
    table = ["phase\tmethod\tok\tcount\tMarket\tV1\tdelta\tminDelta\tmaxDelta"]
    for key, prices in groups.items():
        x, y = map(sum, zip(*prices))
        diffs = [p-q for p, q in prices]
        table.append("\t".join(map(str, (*key, len(prices), x, y, x-y, min(diffs), max(diffs)))))
    files["operations.tsv"] = "\n".join(table) + "\n"
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--package", type=Path, help="record fresh receipts for a recompiled Market")
    parser.add_argument("--minimum-initial", type=int, help="expected minimum ETH for the first issue, in wei")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    v1.toolchain.verify(v1.toolchain.BIN / "anvil", v1.toolchain.TOOLS["anvil"][1])
    os.environ["PATH"] = str(v1.toolchain.BIN) + os.pathsep + os.environ["PATH"]
    if args.package is not None:
        # The first two successful pool creations must stay at their original
        # positions. The last restart is free to succeed or revert.
        if args.output is None or args.minimum_initial is None or not 1 <= args.minimum_initial <= 5*v1.ETH:
            parser.error("--package requires --output and --minimum-initial in [1 wei, 5 ETH]")
        files, rows, gas = replay(False, package=args.package.resolve(), minimum_initial=args.minimum_initial)
        original, _, _ = replay(True)
        attach_original(files, original)
        args.output.mkdir(parents=True)
        for name, content in files.items():
            path = args.output / name
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(content.encode())
        print(f"Recorded {len(rows)} receipts, {sum(gas)} gas including CREATE")
        return
    if args.output is not None or args.minimum_initial is not None:
        parser.error("--output and --minimum-initial require --package")
    files = compare()
    for name, content in files.items():
        path = OUT / name
        if args.write:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(content.encode())
        if args.check:
            assert path.read_bytes() == content.encode(), f"{name} differs"
    print(files["operations.tsv"], end="")


if __name__ == "__main__":
    main()
