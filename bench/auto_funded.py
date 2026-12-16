"""Check Funded deployment fees, address aliases and view results in Anvil."""
import argparse
from pathlib import Path

from inventory import raw
from run import chain, check_gas_schedule, hexfile, toolchain, word


def expected(data, rt, owner, amount):
    base = 53000 + 2*((len(data)+31)//32) + sum(4 if x == 0 else 16 for x in data)
    words = (len(rt)+64+31)//32
    # ABI guard, copy and memory, clean address, RETURN or REVERT.
    fee = base + 29 + 12 + 6*words + words**2//512 + 25 + 5
    if owner >= 2**160:
        return False, fee
    fee += 3 + 9 + 6 + 3  # literal value, bank, owner argument, ADD
    fee += 6 + 9 + 2 + 3  # amount, bank, CALLER, ADD
    fee += 6 + 2 + 6 + 3  # two scalar assignments, slots 0 and 1
    fee += sum(2100 + (20000 if val else 100) for val in (47, amount, owner, amount))
    return True, fee + 200*len(rt)


def check(rpc, root):
    init, rt = [hexfile(root/name) for name in ("creation.hex", "runtime.hex")]
    alice, bob, eve = rpc.call("eth_accounts")[:3]
    caller = int(alice, 16)
    checks = 0
    for owner in (caller, int(bob, 16), 0, 2**160-1, 2**160):
        for amount in (0, 1, 2**256-1):
            data = init + word(amount) + word(owner)
            valid, fee = expected(data, rt, owner, amount)
            for short in ((0, 1) if valid else (0,)):
                tx = {"from": alice, "gas": hex(fee-short), "data": "0x"+data.hex()}
                receipt = rpc.send(tx)
                checks += 1
                assert int(receipt["gasUsed"], 16) == fee-short, (fee, receipt)
                assert receipt["status"] == ("0x1" if valid and not short else "0x0"), receipt
                if not valid or short:
                    continue
                addr = receipt["contractAddress"]
                assert rpc.call("eth_getCode", addr, "latest") == "0x"+rt.hex()
                for who in (caller, int(bob, 16), int(eve, 16), owner):
                    for fn, val in ((b"pointsOf(address)", amount if who == caller else 0),
                                    (b"lockedOf(address)", 47 if who == owner else 0)):
                        call = {"to": addr, "from": eve, "data": rpc.keccak(fn)[:10]+word(who).hex()}
                        assert rpc.query(call) == (True, raw(val)), call
    print(f"Funded verified {checks} receipts, exact fees, status, runtime and view results")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    args = parser.parse_args()
    toolchain.activate()
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        check(rpc, args.package)
