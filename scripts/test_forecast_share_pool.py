"""Check one 13-method SharePool forecast and optionally replay each receipt on Cancun.

    python3 -B scripts/test_forecast_share_pool.py --anvil [--package .work/SharePool/package]
"""
import argparse
from contextlib import nullcontext
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from allowance_fixture import chain, create, encode, hexfile, word
from backend.generate import SUPPLY
from fixed_prediction_inputs import parse
from fixed_token_fixture import TRUE, check_call
from test_fixed_funding import bound_transaction
from test_fixed_predictions import (BALANCE, CLIENT, CREATOR, FIXED, PULL, ROOT, SEND, TRADER, X, Y,
                                    deploy_assets, fem, receipt_details, touched)
from test_share_pool_evm import ALLOWANCE, APPROVE, PUBLIC, check_abi

SOURCE = ROOT / "examples/fixed/SharePool.lean"
EXAMPLE = SOURCE.with_suffix(".lifecycle.json")
READS = [BALANCE, BALANCE]
SWAP = READS + [PULL, BALANCE, SEND]
EXPECTED = [
    (PUBLIC["seed"], [], [PULL, PULL]),
    (SEND, [1], []), (APPROVE, [1], []), (PULL, [1], []), (ALLOWANCE, [25], []),
    (PUBLIC["addLiquidity"], [], READS + [PULL, PULL]), (BALANCE, [401], []),
    (PUBLIC["quoteX"], [184], READS), (PUBLIC["sellX"], [], SWAP),
    (PUBLIC["quoteY"], [55], READS), (PUBLIC["sellY"], [], SWAP),
    (PUBLIC["removeLiquidity"], [], READS + [SEND, SEND]), (PUBLIC["totalShares"], [850], []),
]


def lifecycle(addresses=(CLIENT, CREATOR, TRADER, X, Y), timestamp=5):
    """Relocate address fields only. Several uint256 arguments also equal CREATOR."""
    batch = json.loads(EXAMPLE.read_bytes())
    remap = dict(zip((CLIENT, CREATOR, TRADER, X, Y), addresses, strict=True))
    batch.update(client=remap[CLIENT], creator=remap[CREATOR], args=[remap[X], remap[Y]], timestamp=timestamp)
    for token in batch["certifiedTokens"]:
        for obj in [token, *token["transfers"], *token["approvals"]]:
            for k in ("address", "creator", "to", "owner", "spender"):
                if k in obj:
                    obj[k] = remap[obj[k]]
    for row, (signature, _, _) in zip(batch["requests"], EXPECTED, strict=True):
        row["sender"] = remap[row["sender"]]
        row["timestamp"] += timestamp - 5
        types = signature.split("(")[1][:-1].split(",")
        for i, kind in enumerate(types):
            if kind == "address":
                p = 10 + 64*i
                data = row["data"]
                row["data"] = data[:p] + word(remap[int(data[p:p+64], 16)]) + data[p+64:]
    return batch


def exercise(rpc, package, batch, result):
    pool, owner = batch["client"], batch["creator"]
    x, y = batch["args"]
    trader = batch["certifiedTokens"][0]["transfers"][0]["to"]

    def addr(n):
        return f"0x{n:040x}"

    def selector(sig):
        return rpc.keccak(sig.encode())[:10]

    def key(a, b):
        return int(rpc.keccak(bytes.fromhex(encode([a, b]))), 16)

    rpc.call("evm_setNextBlockTimestamp", batch["timestamp"])
    init = hexfile(package / "creation.hex") + bytes.fromhex(encode([x, y]))
    client = create(rpc, addr(owner), hexfile(package / "runtime.hex"), init, expected=result["deployment"])
    assert client == addr(pool)
    assert int(rpc.call("eth_getBlockByNumber", "latest", False)["timestamp"], 16) == batch["timestamp"]
    for token in batch["certifiedTokens"]:
        for sig, rows in ((SEND, token["transfers"]), (APPROVE, token["approvals"])):
            for row in rows:
                data = selector(sig) + encode([row.get("to", row.get("spender")), row["amount"]])
                tx = dict(to=addr(token["address"]), data=data, gas=hex(200_000))
                tx["from"] = addr(row.get("owner", owner))
                assert rpc.query(tx) == (True, TRUE) and rpc.send(tx)["status"] == "0x1"

    # LP balances, LP allowance, reserves, remaining trader allowances to the pool.
    state = (0, 0, 0, (0, 0), (351, 603))
    seeded = ((1000, 2001), (351, 603))
    changes = {
        PUBLIC["seed"]: (1000, 0, 0, *seeded), SEND: (900, 100, 0, *seeded),
        APPROVE: (900, 100, 75, *seeded), PULL: (850, 150, 25, *seeded),
        PUBLIC["addLiquidity"]: (850, 401, 25, (1251, 2504), (100, 100)),
        PUBLIC["sellX"]: (850, 401, 25, (1351, 2320), (0, 100)),
        PUBLIC["sellY"]: (850, 401, 25, (1296, 2420), (0, 0)),
        PUBLIC["removeLiquidity"]: (850, 0, 25, (881, 1645), (0, 0)),
    }

    def slots(label):
        left, right, limit, reserves, allowances = state
        balances = {0: x, 1: y, 2: left + right, 3+owner: left, 3+trader: right,
                    (1 << 161) | key(owner, trader): limit}
        checks = [(pool, slot, value) for slot, value in balances.items()]
        for token, seed, sent, reserve, allowance in zip((x, y), *seeded, reserves, allowances, strict=True):
            paid = seed if left + right else 0
            checks.extend([(token, key(pool, 0), reserve), (token, key(owner, 0), SUPPLY - sent - paid),
                           (token, key(trader, 0), sent + paid - reserve),
                           (token, key(pool, key(owner, 1)), seed - paid),
                           (token, key(pool, key(trader, 1)), allowance)])
        rpc.check([("eth_getStorageAt", [addr(target), "0x"+word(slot), "latest"], "0x"+word(value))
                   for target, slot, value in checks], label)

    slots("initial")
    for row, call, (sig, returns, schedule) in zip(batch["requests"], result["calls"], EXPECTED, strict=True):
        assert row["data"][:10] == selector(sig)
        tx = bound_transaction(addr(row["sender"]), client, row["data"], call["frame"])
        steps = rpc.call("debug_traceCall", tx, "latest", {"disableStorage": True})["structLogs"]
        rpc.call("evm_setNextBlockTimestamp", row["timestamp"])
        receipt = rpc.send(tx)
        assert receipt["status"] == "0x1", sig
        block = rpc.call("eth_getBlockByHash", receipt["blockHash"], False)
        assert int(block["timestamp"], 16) == row["timestamp"]
        frame = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        children = check_call(frame, "CALL", tx["from"], client, row["data"], "0x"+encode(returns))
        assert [c["input"][:10] for c in children] == list(map(selector, schedule)), sig
        state = changes.get(sig, state)
        slots(sig)
        yield sig, receipt_details(tx, steps, receipt, children), touched(steps, children)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anvil", action="store_true")
    parser.add_argument("--package", type=Path, help="Verify an existing package instead of building one")
    if not __debug__:
        parser.error("assertions are required")
    args = parser.parse_args()
    assert lifecycle() == json.loads(EXAMPLE.read_bytes()) and parse(EXAMPLE.read_bytes())[1]
    with TemporaryDirectory() as tmp, (chain.anvil() if args.anvil else nullcontext()) as rpc:
        package = args.package.resolve() if args.package else Path(tmp) / "SharePool"
        path = EXAMPLE
        if rpc:
            path = Path(tmp) / EXAMPLE.name
            path.write_text(json.dumps(lifecycle(deploy_assets(rpc, 2), 4_000_000_000)))

        def run(action):
            text = fem(action, SOURCE, package, *FIXED, "--trust", "native", "--gas", "--requests", path)
            return json.loads(text.splitlines()[-1])["gas"]

        built = None if args.package else run("build")
        report = run("verify")
        assert args.package or report == built
        check_abi(package)
        result = report["token"]["requests"]
        assert result["sequential"] is True and result["sha256"] == sha256(path.read_bytes()).hexdigest()
        assert result["trust"]["policy"] == "native"
        assert result["trust"]["theorem"] == "FormalEVM.FixedGas.verifiedForecast"
        assert len({sig for sig, _, _ in EXPECTED}) == 13
        for call, (sig, returns, schedule) in zip(result["calls"], EXPECTED, strict=True):
            assert (call["signature"], call["returns"], call["requests"]) == (sig, returns, schedule)
            assert call["frame"] > 0
        if rpc:
            actual = exercise(rpc, package, json.loads(path.read_bytes()), result)
            for call, (sig, details, cells) in zip(result["calls"], actual, strict=True):
                for k, value in details.items():
                    assert json.dumps(call[k], sort_keys=True) == json.dumps(value, sort_keys=True), (sig, k)
                assert cells == {(c["token"], c["slot"]) for c in call["cells"]}, sig
        print("SharePool: 13 sequential calls verified" + (" and replayed on Cancun" if rpc else ""))


if __name__ == "__main__":
    main()
