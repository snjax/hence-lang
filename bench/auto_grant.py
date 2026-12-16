"""Replay both constructor outcomes and exact gas for a shared entity field."""
import argparse
import json
import os
from pathlib import Path

from inventory import raw
from run import chain, check_gas_schedule, hexfile, toolchain, word


def expected(data, rt, first, second, creator, credits):
    base = 53000 + 2*((len(data)+31)//32) + sum(4 if x == 0 else 16 for x in data)
    args = (second,) if creator else (first, second)
    words = (len(rt)+32*len(args)+31)//32
    # Length and payment check, CODECOPY, then address widths and equality.
    fee = base + 29 + 12 + 6*words + words**2//512 + 5
    for who in args:
        fee += 25
        if who >= 2**160:
            return False, fee
    # MLOAD with the argument offset costs six gas. CALLER costs two.
    loads = 2 + 6 if creator else 6 + 6
    if credits:
        # EQ, PUSH1, MUL, ADD. A second update to a dirty slot costs 100.
        fee += loads + 3 + 3 + 5 + 3
    else:
        fee += loads + 16
        if first == second:
            return False, fee
    writes = 22100 + (100 if first == second else 22100)
    return True, fee + loads + 2*(3+9+3) + writes + 200*len(rt)


def check(rpc, root, credits=False):
    init, rt = [hexfile(root/name) for name in ("creation.hex", "runtime.hex")]
    alice, bob, eve = rpc.call("eth_accounts")[:3]
    inputs = json.loads((root / "abi.json").read_text())[0]["inputs"]
    assert len(inputs) in (1, 2) and all(x["type"] == "address" for x in inputs)
    creator = len(inputs) == 1
    owners = (0, int(alice, 16), int(bob, 16), 2**160-1, 2**160)
    selector = rpc.keccak(b"pointsOf(address)")[:10]
    checks = 0
    senders = ((alice, int(alice, 16)), (bob, int(bob, 16))) if creator else [(alice, x) for x in owners]
    for caller, first in senders:
        for second in owners:
            data = init + (b"" if creator else word(first)) + word(second)
            valid, fee = expected(data, rt, first, second, creator, credits)
            for short in ((0, 1) if valid else (0,)):
                tx = {"from": caller, "gas": hex(fee-short), "data": "0x"+data.hex()}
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
                grants = ((first, 100),) if first == second else ((first, 40), (second, 60))
                for who, val in (*grants, (int(eve, 16), 0)):
                    call = {"to": addr, "from": eve, "data": selector+word(who).hex()}
                    assert rpc.query(call) == (True, raw(val)), call
    print(f"Grant verified {checks} receipts, exact fees, rejection, runtime and view results")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    parser.add_argument("--credits", action="store_true", help="sum grants for a shared owner")
    args = parser.parse_args()
    # The default release stages only Anvil, not the comparison compilers.
    toolchain.verify(toolchain.BIN / "anvil", toolchain.TOOLS["anvil"][1])
    os.environ["PATH"] = str(toolchain.BIN) + os.pathsep + os.environ["PATH"]
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        check(rpc, args.package, args.credits)
