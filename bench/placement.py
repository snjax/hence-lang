"""Exercise an inlined and a linked client of the same PoolMath method on Cancun."""
import argparse
import hashlib
import json
from pathlib import Path

from audit import check_source
from pool_math import METHODS
from run import (cases, chain, check_gas_schedule, execute, hexfile, intrinsic, isolated,
                 oracle, toolchain, word)

ADDRESSES = {
    "library": "0x5fbdb2315678afecb367f032d93f642f64180aa3",
    "inline": "0xe7f1725e7734ce288f8367e1bb143e90bb3f0512",
    "static": "0x9fe46736679d2d9a65f0992f2272de9f3c7fa6e0",
}
NAME = "ratio"


def load(rpc, folder):
    meter = json.loads((folder / "meter.json").read_text())
    library = json.loads((folder / "library-meter.json").read_text())
    arg = {"type": "uint256", "name": ""}
    assert json.loads((folder / "abi.json").read_text()) == [
        dict(type="function", name=NAME, inputs=[arg, arg], outputs=[arg], stateMutability="pure")]
    ids = {k: bytes.fromhex(rpc.keccak(f"{k}(uint256,uint256)".encode())[2:10]) for k in METHODS}
    assert len(set(ids.values())) == 4 and library["methods"].keys() == ids.keys()
    assert meter["target"].lower() == ADDRESSES["library"] and meter["method"] == NAME
    assert meter["selector"] == int.from_bytes(ids[NAME], "big")
    for name, selector in ids.items():
        assert library["methods"][name]["selector"] == int.from_bytes(selector, "big")
    for key, end in [("successFrame", 19), ("revertFrame", 18)]:
        assert meter["static"][key] == 89 + 2600 + library["methods"][NAME][key] + end
    return ids, {**meter, "library": library}


def deploy(rpc, folder, sender, meter, *, addresses=ADDRESSES, client=None):
    records = []
    cert = (folder / "Certificate.lean").read_text()
    check_source("PoolMath", cert, (toolchain.ROOT / "examples/libraries/PoolMath.hence").read_bytes())
    for nonce, (kind, addr) in enumerate(addresses.items()):
        prefix = "" if kind == client else kind + "-"
        init, rt = (hexfile(folder / f"{prefix}{suffix}.hex") for suffix in ("creation", "runtime"))
        for key, raw in (("init", init), ("rt", rt)):
            assert f"def {key} : Bytes := {list(raw)}\n" in cert
        fees = meter[kind]
        base = intrinsic(init) + 32_000 + 2*((len(init)+31)//32)
        assert fees["creationIntrinsic"] == base
        assert int(rpc.call("eth_getTransactionCount", sender, "latest"), 16) == nonce
        tx = {"from": sender, "data": "0x" + init.hex(), "gas": hex(fees["deployment"])}
        # Neither the value check nor the gas boundary consumes a CREATE nonce
        # on the measured history.
        with isolated(rpc):
            execute(rpc, dict(tx, value="0x1"), (False, "0x"))
        with isolated(rpc):
            low = rpc.send(dict(tx, gas=hex(fees["deployment"] - 1)))
            assert low["status"] == "0x0" and not low["logs"]
            assert int(low["gasUsed"], 16) == fees["deployment"] - 1
            assert rpc.call("eth_getCode", addr, "latest") == "0x"
        created = execute(rpc, tx, (True, "0x" + rt.hex()))
        assert created["contractAddress"].lower() == addr
        assert rpc.call("eth_getCode", addr, "latest") == "0x" + rt.hex()
        total = int(created["gasUsed"], 16)
        assert total == fees["deployment"]
        records.append((kind, "none", "deploy", 1, 0, "-", total, total, len(init), len(rt),
                        addr, hashlib.sha256(init).hexdigest(), hashlib.sha256(rt).hexdigest()))
    return records


def vectors(ids):
    yield from cases(ids[NAME], METHODS[NAME])
    yield "division_by_zeroTail", ids[NAME] + word(7) + word(0) + b"\xaa\xbb", 0
    for name, selector in ids.items():
        if name != NAME:
            yield f"other.{name}", selector + word(7) + word(3), 0


def trace(rpc, receipt):
    assert not receipt["logs"]
    return rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})


def check_exit(out, expected):
    assert out.get("output", "0x") == expected[1], out
    assert out.get("error") == (None if expected[0] else "execution reverted"), out


def check_state(rpc, receipt):
    """A pure call may change only the transaction nonce and fee balances."""
    changes = rpc.call("debug_traceTransaction", receipt["transactionHash"],
                       {"tracer": "prestateTracer", "tracerConfig": {"diffMode": True}})
    block = rpc.call("eth_getBlockByHash", receipt["blockHash"], False)
    sender, miner = receipt["from"], block["miner"]
    assert sender != miner
    before, after = changes["pre"], changes["post"]
    for accounts in (before, after):
        assert accounts.keys() <= {sender, miner}, changes
        assert accounts[sender].keys() <= {"balance", "nonce"}, changes
        assert accounts.get(miner, {}).keys() <= {"balance"}, changes
    assert before[sender]["nonce"] + 1 == after[sender]["nonce"], changes

    def delta(address):
        def balance(accounts):
            return int(accounts.get(address, {}).get("balance", "0x0"), 16)
        return balance(after) - balance(before)

    price, gas = int(receipt["effectiveGasPrice"], 16), int(receipt["gasUsed"], 16)
    assert delta(sender) == -gas * price, changes
    assert delta(miner) == gas * (price - int(block["baseFeePerGas"], 16)), changes


def measure(rpc, sender, meter, ids, kind, warm=False, *, addresses=ADDRESSES):
    base = {"from": sender, "to": addresses[kind]}
    if warm:
        base["accessList"] = [dict(address=addresses["library"], storageKeys=[])]
    groups = {}
    for label, data, value in vectors(ids):
        expected = oracle(ids[NAME], data, value, METHODS[NAME])
        assert expected[0] == (label in {"ok", "trailing"})
        accepted = value == 0 and len(data) >= 68 and data[:4] == ids[NAME]
        linked = kind == "static" and accepted
        field = "successFrame" if expected[0] else "revertFrame"
        frame = meter[kind][field] - (2500 if warm and linked else 0)
        if kind == "static" and not accepted:
            frame = 51  # LibraryClient.invalid
        total = intrinsic(data) + (2400 if warm else 0) + frame
        tx = dict(base, data="0x" + data.hex(), value=hex(value), gas=hex(total))
        assert rpc.query(tx) == expected, (tx, expected)
        receipt = rpc.send(tx)
        assert receipt["status"] == hex(int(expected[0]))
        assert int(receipt["gasUsed"], 16) == total, (label, total, receipt)
        parent = trace(rpc, receipt)
        check_state(rpc, receipt)
        check_exit(parent, expected)
        calls = parent.get("calls", [])
        assert len(calls) == int(linked), (label, parent)
        if linked:
            child, = calls
            assert child["type"] == "STATICCALL" and not child.get("calls")
            assert child["from"].lower() == base["to"] and child["to"].lower() == addresses["library"]
            assert child["input"] == "0x" + data[:68].hex()
            assert int(child.get("value", "0x0"), 16) == 0
            check_exit(child, expected)
            assert int(child["gasUsed"], 16) == meter["library"]["methods"][NAME][field]
            available = frame - 89 - (100 if warm else 2600)
            assert int(child["gas"], 16) == available - available//64
        # Check the lower edge even for intended REVERT. OOG and REVERT
        # have the same receipt status and different call traces.
        low = rpc.send(dict(tx, gas=hex(total-1)))
        assert low["status"] == "0x0" and int(low["gasUsed"], 16) == total-1
        assert trace(rpc, low)["error"] == "out of gas"
        check_state(rpc, low)
        groups.setdefault(label, []).append((frame, total, int(linked)))
    for label, series in groups.items():
        frames, totals, children = zip(*series, strict=True)
        assert len(set(frames)) == 1
        yield (kind, "list" if warm else "none", label, len(series), sum(children),
               frames[0], min(totals), max(totals), "-", "-", "-", "-", "-")


def benchmark(folder):
    version = toolchain.activate(("anvil",))["anvil"]
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        sender = rpc.call("eth_accounts")[0]
        ids, meter = load(rpc, folder)
        rows = deploy(rpc, folder, sender, meter)
        # The three non-projected selectors must really exist at the target.
        for name, selector in ids.items():
            data = selector + word(7) + word(3)
            assert rpc.query(dict(to=ADDRESSES["library"], data="0x" + data.hex())) == \
                oracle(selector, data, 0, METHODS[name])
        for kind, warm in (("inline", False), ("static", False), ("static", True)):
            rows.extend(measure(rpc, sender, meter, ids, kind, warm))
    header = ("image", "access", "group", "count", "children", "frame", "min_tx", "max_tx",
              "init_B", "runtime_B", "address", "init_sha256", "runtime_sha256", "anvil", "fork")
    return "\t".join(header) + "\n" + "".join(
        "\t".join(map(str, (*row, version, "cancun"))) + "\n" for row in rows)


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("folder", type=Path)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--write", type=Path)
    mode.add_argument("--check", type=Path)
    args = cli.parse_args()
    table = benchmark(args.folder)
    print(table, end="")
    if args.write:
        args.write.write_text(table)
    if args.check and args.check.read_text() != table:
        raise ValueError(f"Changed measurements from {args.check}")


if __name__ == "__main__":
    main()
