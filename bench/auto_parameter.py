"""Check constructor argument, storage, exact receipt prices and rejection boundaries on Anvil."""
import argparse
import json
from pathlib import Path

from inventory import raw
from run import chain, check_gas_schedule, hexfile, toolchain, word


def cost(data, rt, arg, bits, warm, value):
    # Independently evaluate the closed-form prices in Parameter.receipt.
    base = 53_000 + 2*((len(data)+31)//32) + sum(4 if x == 0 else 16 for x in data)
    fee = base + 26 + 4300*warm
    if value or len(arg) != 32:
        return False, fee + 5
    words = (len(rt) + 32 + 31)//32
    fee += 20 + 6*words + words**2//512 + 22*(bits == 160)
    n = int.from_bytes(arg, "big")
    if n >= 2**bits:
        return False, fee + 5
    store = (100 if n == 0 else 20_000) + 2100*(not warm)
    return True, fee + 3 + store + 2 + 200*len(rt)


def check(rpc, path, bits, getter):
    init, rt = [hexfile(path/name) for name in ("creation.hex", "runtime.hex")]
    abi = json.loads((path/"abi.json").read_bytes())
    assert abi[0]["type"] == "constructor"
    assert abi[0]["inputs"] == [{"name": "", "type": "address" if bits == 160 else "uint256"}]
    alice, bob = rpc.call("eth_accounts")[:2]
    runs = 0

    def deploy(arg, value=0, warm=False, short=False):
        nonlocal runs
        data = init + arg
        ok, price = cost(data, rt, arg, bits, warm, value)
        tx = {"from": alice, "gas": hex(price-int(short)), "value": hex(value),
              "data": "0x" + data.hex()}
        if warm:
            nonce = int(rpc.call("eth_getTransactionCount", alice, "latest"), 16)
            assert nonce < 128
            nxt = bytes.fromhex("d694" + alice[2:]) + bytes([nonce or 128])
            predicted = "0x" + rpc.keccak(nxt)[-40:]
            tx["accessList"] = [{"address": predicted, "storageKeys": [raw(0)]}]
        result = rpc.send(tx)
        runs += 1
        assert int(result["gasUsed"], 16) == price-int(short), (price, tx, result)
        assert result["status"] == ("0x1" if ok and not short else "0x0"), result
        if ok and not short:
            addr = result["contractAddress"]
            if warm:
                assert addr == predicted
            assert rpc.call("eth_getCode", addr, "latest") == "0x"+rt.hex()
            assert rpc.query({"from": bob, "to": addr, "data": rpc.keccak(getter)[:10]}) == (
                True, "0x" + arg.hex())
            assert int(rpc.call("eth_getStorageAt", addr, "0x0", "latest"), 16) == int.from_bytes(arg, "big")
            return addr
        return None

    for n in (0, 1, 2**bits-1):
        for warm in (False, True):
            deploy(word(n), warm=warm)
            deploy(word(n), warm=warm, short=True)
    for malformed in (b"", bytes(31), bytes(33), bytes(64)):
        deploy(malformed)
    deploy(word(1), value=1)
    if bits == 160:
        deploy(word(2**160))
        deploy(word(2**256 - 1))
        addr = deploy(word(int(bob, 16)))
        call = {"to": addr, "data": rpc.keccak(b"nominate(address)")[:10] + raw(int(alice, 16))[2:]}
        assert rpc.query(dict(call, **{"from": alice})) == (
            False, rpc.keccak(b"Unauthorized(address)")[:10] + raw(int(alice, 16))[2:])
        assert rpc.query(dict(call, **{"from": bob})) == (True, "0x")
    print(f"{path.name} verified {runs} deployment receipts including warm slots and exact budgets")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("initial", type=Path)
    parser.add_argument("guardian", type=Path)
    args = parser.parse_args()
    toolchain.activate()
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        check(rpc, args.initial, 256, b"heldNow()")
        check(rpc, args.guardian, 160, b"owner()")
