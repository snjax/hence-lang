"""Replay both constructor outcomes and exact gas for a shared entity field."""
import argparse
from pathlib import Path

from inventory import raw
from run import chain, check_gas_schedule, hexfile, toolchain, word


def expected(data, rt, first, second):
    base = 53000 + 2*((len(data)+31)//32) + sum(4 if x == 0 else 16 for x in data)
    words = (len(rt)+64+31)//32
    # Length and payment check, CODECOPY, then address widths and equality.
    fee = base + 29 + 12 + 6*words + words**2//512 + 5
    for who in (first, second):
        fee += 25
        if who >= 2**160:
            return False, fee
    fee += 28
    if first == second:
        return False, fee
    # Two nonzero grants, each charged a cold store and key computation.
    return True, fee + 2*(3+9+6+3+22100) + 200*len(rt)


def check(rpc, root):
    init, rt = [hexfile(root/name) for name in ("creation.hex", "runtime.hex")]
    alice, bob, eve = rpc.call("eth_accounts")[:3]
    owners = (0, int(alice, 16), int(bob, 16), 2**160-1, 2**160)
    selector = rpc.keccak(b"pointsOf(address)")[:10]
    checks = 0
    for first in owners:
        for second in owners:
            data = init + word(first) + word(second)
            valid, fee = expected(data, rt, first, second)
            for short in ((0, 1) if valid else (0,)):
                tx = {"from": alice, "gas": hex(fee-short), "data": "0x"+data.hex()}
                if not valid:
                    assert rpc.query(tx) == (False, "0x")
                receipt = rpc.send(tx)
                checks += 1
                assert int(receipt["gasUsed"], 16) == fee-short, (fee, receipt)
                assert receipt["status"] == ("0x1" if valid and not short else "0x0"), receipt
                if not valid or short:
                    continue
                addr = receipt["contractAddress"]
                assert rpc.call("eth_getCode", addr, "latest") == "0x"+rt.hex()
                for who, val in ((first, 40), (second, 60), (int(eve, 16), 0)):
                    call = {"to": addr, "from": eve, "data": selector+word(who).hex()}
                    assert rpc.query(call) == (True, raw(val)), call
    print(f"Grant verified {checks} receipts, exact fees, rejection, runtime and view results")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    args = parser.parse_args()
    toolchain.activate()
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        check(rpc, args.package)
