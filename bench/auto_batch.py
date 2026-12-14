"""Reconcile Treasury constructor receipts, storage and authorization with Anvil."""
import argparse
import json
from pathlib import Path

from inventory import raw
from run import chain, check_gas_schedule, hexfile, toolchain, word


def cost(data, rt, args, slots, values, warm, value):
    # Evaluate the price from the ABI and fields, without tracing the emitted code.
    base = 53000 + 2*((len(data)+31)//32) + sum(4 if x == 0 else 16 for x in data)
    fee = base + 29 + (2400 + 1900*len(warm) if warm else 0)
    if value or len(args) != 96:
        return False, fee + 5
    words = (len(rt) + len(args) + 31)//32
    fee += 12 + 6*words + words**2//512
    for n in ("admin", "vault"):
        fee += 25
        if values[n] >= 2**160:
            return False, fee + 5
    fee += 3*6 + 2 + 3  # three MLOADs with offsets, CALLER and one literal
    for n, k in slots.items():
        fee += 2 if k == 0 else 3
        fee += (100 if values[n] == 0 else 20000) + 2100*(k not in warm)
    return True, fee + 5 + 200*len(rt)


def check(rpc, path):
    init, rt = [hexfile(path/name) for name in ("creation.hex", "runtime.hex")]
    abi = json.loads((path/"abi.json").read_bytes())
    assert abi[0]["type"] == "constructor"
    assert [x["type"] for x in abi[0]["inputs"]] == ["address", "uint256", "address"]
    slots = json.loads((path/"plan.json").read_bytes())["slots"]
    alice, bob, vault = rpc.call("eth_accounts")[:3]
    runs = 0

    def deploy(arg, value=0, warm=(), short=False, caller=alice):
        nonlocal runs
        vals = dict(admin=int.from_bytes(arg[:32], "big"), funds=int.from_bytes(arg[32:64], "big"),
                    vault=int.from_bytes(arg[64:], "big"), founder=int(caller, 16), rate=25)
        data = init + arg
        ok, price = cost(data, rt, arg, slots, vals, warm, value)
        tx = {"from": caller, "gas": hex(price-int(short)), "value": hex(value),
              "data": "0x"+data.hex()}
        if warm:
            nonce = int(rpc.call("eth_getTransactionCount", caller, "latest"), 16)
            assert nonce < 128
            nxt = bytes.fromhex("d694" + caller[2:]) + bytes([nonce or 128])
            predicted = "0x" + rpc.keccak(nxt)[-40:]
            tx["accessList"] = [{"address": predicted, "storageKeys": list(map(raw, warm))}]
        result = rpc.send(tx)
        runs += 1
        assert int(result["gasUsed"], 16) == price-int(short), (price, tx, result)
        assert result["status"] == ("0x1" if ok and not short else "0x0"), result
        if ok and not short:
            addr = result["contractAddress"]
            if warm:
                assert addr == predicted
            assert rpc.call("eth_getCode", addr, "latest") == "0x"+rt.hex()
            for name, k in slots.items():
                assert int(rpc.call("eth_getStorageAt", addr, hex(k), "latest"), 16) == vals[name]
            for fn, name in ((b"balance()", "funds"), (b"treasury()", "vault")):
                assert rpc.query({"from": bob, "to": addr, "data": rpc.keccak(fn)[:10]}) == (
                    True, raw(vals[name]))
            return addr

    for warm in ((), (0, 2), tuple(slots.values())):
        for args in (bytes(96), word(2**160-1)+word(2**256-1)+word(2**160-1)):
            deploy(args, warm=warm)
            deploy(args, warm=warm, short=True)
    for malformed in (b"", bytes(95), bytes(97), bytes(128), word(2**160)+bytes(64),
                      bytes(64)+word(2**160), bytes([255])*96):
        deploy(malformed)
    deploy(bytes(96), value=1)
    args = word(int(bob, 16)) + word(93) + word(int(vault, 16))
    for caller in (alice, vault):
        addr = deploy(args, caller=caller)
        call = {"to": addr, "data": rpc.keccak(b"redirect(address)")[:10] + raw(int(alice, 16))[2:]}
        assert rpc.query(dict(call, **{"from": caller})) == (False, "0x")
        assert rpc.query(dict(call, **{"from": bob})) == (True, "0x")
    print(f"Treasury verified {runs} deployment receipts, storage and call authorization")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("treasury", type=Path)
    args = parser.parse_args()
    toolchain.activate()
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        check(rpc, args.treasury)
