"""Exercise CreditLines' two address columns on Cancun Anvil."""
import argparse
import os
from pathlib import Path

from inventory import raw
from run import chain, check_gas_schedule, hexfile, toolchain, word


def check(rpc, root):
    init, rt = [hexfile(root / name) for name in ("creation.hex", "runtime.hex")]
    owner, prime, reserve, other = rpc.call("eth_accounts")[:4]
    receipt = rpc.send({"from": owner, "gas": hex(1_000_000), "data": "0x" + init.hex()})
    assert receipt["status"] == "0x1", receipt
    addr = receipt["contractAddress"]
    assert rpc.call("eth_getCode", addr, "latest") == "0x" + rt.hex()
    selectors = {name: rpc.keccak((name + ("(address)" if name.endswith("Limit")
                                          else "(address,uint256)")).encode())[:10]
                 for name in ("primeLimit", "reserveLimit", "authorize", "draw")}
    rights = {}
    checks = 0

    def call(sender, name, who, amount=None):
        data = selectors[name] + word(int(who, 16)).hex()
        if amount is not None:
            data += word(amount).hex()
        return {"to": addr, "from": sender, "data": data, "gas": hex(200_000)}

    def audit():
        for who in (owner, prime, reserve, other, "0x0", "0x" + "ff"*20):
            for lender, view in ((prime, "primeLimit"), (reserve, "reserveLimit")):
                expected = rights.get((who, lender), 0)
                assert rpc.query(call(other, view, who)) == (True, raw(expected)), (who, lender, expected)

    def update(sender, name, arg, n):
        nonlocal checks
        tx = call(sender, name, arg, n)
        pair = (sender, arg) if name == "authorize" else (arg, sender)
        value = n if name == "authorize" else rights.get(pair, 0) - n
        valid = pair[1] in (prime, reserve) and value >= 0
        assert rpc.query(tx) == (valid, "0x"), tx
        rec = rpc.send(tx)
        assert rec["status"] == ("0x1" if valid else "0x0"), rec
        if valid:
            rights[pair] = value
        checks += 1
        audit()

    audit()
    update(owner, "authorize", prime, 19)
    update(owner, "authorize", reserve, 7)
    update(other, "authorize", prime, 91)
    update(prime, "draw", owner, 13)
    for n in (0, 1):
        update(owner, "authorize", other, n)
        update(owner, "authorize", "0x0", n)
        update(other, "draw", owner, n)
    update(reserve, "draw", owner, 8)
    update(reserve, "draw", owner, 7)
    update(owner, "authorize", prime, 5)
    update(prime, "draw", owner, 6)
    update(owner, "authorize", prime, 0)
    update(prime, "authorize", prime, 2**256 - 1)
    update(prime, "draw", prime, 2**256 - 1)
    print(f"CreditLines checked {checks} receipts and all 12 observed limits after every call")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    args = parser.parse_args()
    toolchain.verify(toolchain.BIN / "anvil", toolchain.TOOLS["anvil"][1])
    os.environ["PATH"] = str(toolchain.BIN) + os.pathsep + os.environ["PATH"]
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        check(rpc, args.package)
