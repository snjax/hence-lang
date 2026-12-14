"""Deploy PoolMath and its Pricing adapter from nonce zero on Cancun."""
import argparse
import json
from pathlib import Path

from placement import ADDRESSES, METHODS, NAME, deploy, measure
from run import MAX, chain, check_gas_schedule, execute, intrinsic, oracle, toolchain, word

SENDER = "0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266"
# Nonce 1 deploys the view client here and the inline client in placement.py.
PAIR = {"library": ADDRESSES["library"], "static": ADDRESSES["inline"]}


def exercise(rpc, folder):
    assert rpc.call("eth_accounts")[0].lower() == SENDER
    plan = json.loads((folder / "plan.json").read_text())
    assert type(plan["nonce"]) is int and plan == {
        "sender": SENDER, "nonce": 0, "library": PAIR["library"], "client": PAIR["static"]}
    ids = {k: bytes.fromhex(rpc.keccak(f"{k}(uint256,uint256)".encode())[2:10]) for k in METHODS}
    arg = {"type": "uint256", "name": ""}
    for prefix, names, mode in [("library-", METHODS, "pure"), ("", [NAME], "view")]:
        assert json.loads((folder / f"{prefix}abi.json").read_text()) == [
            dict(type="function", name=k, inputs=[arg, arg], outputs=[arg], stateMutability=mode)
            for k in names]
    library = json.loads((folder / "library-meter.json").read_text())
    client = json.loads((folder / "meter.json").read_text())
    assert client["target"].lower() == PAIR["library"] and client["assumed"] is False
    assert client["selector"] == "0x" + ids[NAME].hex()
    for name, selector in ids.items():
        assert library["methods"][name]["selector"] == int.from_bytes(selector, "big")
    # The view adapter also checks RETURNDATASIZE after STATICCALL.
    for key, end in [("successFrame", 30), ("revertFrame", 29)]:
        client[key] = 89 + 2600 + library["methods"][NAME][key] + end
    meter = {"library": library, "static": client}
    rows = deploy(rpc, folder, SENDER, meter, addresses=PAIR, client="static")
    for row in rows:
        print(row[0], row[10], "deploy", row[6], "gas")

    # Interleave direct calls with client calls. A failed method must leave
    # the next invocation usable even when the next target is different.
    for warm, order in [(False, list(ids)), (True, reversed(ids))]:
        for name in order:
            for x, y in ((7, 3), (0, 1), (MAX, 1) if name == "total" else (7, 0)):
                data = ids[name] + word(x) + word(y)
                expected = oracle(ids[name], data, 0, METHODS[name])
                field = "successFrame" if expected[0] else "revertFrame"
                total = intrinsic(data) + library["methods"][name][field]
                tx = {"from": SENDER, "to": PAIR["library"], "data": "0x" + data.hex(), "gas": hex(total)}
                receipt = execute(rpc, tx, expected)
                assert int(receipt["gasUsed"], 16) == total
        for row in measure(rpc, SENDER, meter, ids, "static", warm, addresses=PAIR):
            print(row[1], row[2], row[3], "tx", row[4], "STATICCALL", row[5], "frame gas")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("folder", type=Path)
    args = cli.parse_args()
    print("Anvil", toolchain.activate()["anvil"], "Cancun")
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        exercise(rpc, args.folder)
