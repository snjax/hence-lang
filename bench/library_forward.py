"""Exercise the selected public subset of a certified library on a private Cancun Anvil."""
import argparse
import json
from pathlib import Path

from run import chain, check_gas_schedule, intrinsic, toolchain, word
from static_forward import FIRST, deploy


def check(rpc, folder):
    client = json.loads((folder / "meter.json").read_text())
    peer = json.loads((folder / "peer-meter.json").read_text())
    names = [item["name"] for item in json.loads((folder / "abi.json").read_text())]
    assert client["target"] == FIRST
    assert [peer["order"][k] for k in client["indices"]] == names
    sender = rpc.call("eth_accounts")[0]
    assert deploy(rpc, sender, folder, "peer-") == FIRST
    address = deploy(rpc, sender, folder)

    def invoke(data, value=0, *, method=None, local_cost=None, warm=False):
        forward = method is not None
        tx = {"from": sender, "to": address, "gas": hex(500_000),
              "data": "0x" + data.hex(), "value": hex(value)}
        if warm:
            tx["accessList"] = [dict(address=FIRST, storageKeys=[])]
        head = "0x" + data[:68].hex()
        expected = rpc.query(dict(tx, to=FIRST, data=head)) if forward else (False, "0x")
        assert rpc.query(tx) == expected, (data, value, expected)
        receipt = rpc.send(tx)
        assert receipt["status"] == hex(int(expected[0])) and not receipt["logs"], receipt
        trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        assert trace.get("output", "0x") == expected[1]
        children = trace.get("calls", [])
        assert len(children) == int(forward), (data, trace)
        if forward:
            child, = children
            assert child["type"] == "STATICCALL" and not child.get("calls")
            assert child["input"] == head and child["to"].lower() == FIRST
            assert child["from"].lower() == address and int(child.get("value", "0x0"), 16) == 0
            spent = peer["methods"][method]["successFrame" if expected[0] else "revertFrame"]
            assert int(child["gasUsed"], 16) == spent
            before = (intrinsic(data) + 2400*int(warm) + 11 + 22*(names.index(method)+1)
                      + 27 + 45 + (100 if warm else 2600))
            available = int(tx["gas"], 16) - before
            assert int(child["gas"], 16) == available - available//64
            total = before + spent + 21
            assert int(receipt["gasUsed"], 16) == total
            if expected[0]:
                assert rpc.send(dict(tx, gas=hex(total-1)))["status"] == "0x0"
        else:
            assert int(receipt["gasUsed"], 16) == intrinsic(data) + local_cost
        return expected[0]

    misses = sent = ok = 0
    for name in peer["order"]:
        tag = bytes.fromhex(rpc.keccak(f"{name}(uint256,uint256)".encode())[2:10])
        data = tag + word(9) + word(3)
        if name not in names:
            assert rpc.query({"to": FIRST, "data": "0x" + data.hex()})[0]
            invoke(data, local_cost=11 + 22 * len(names) + 5)
            misses += 1
            continue
        k = names.index(name)
        assert int.from_bytes(tag, "big") == client["selectors"][k]
        invoke(data[:-1], local_cost=11 + 22 * (k + 1) + 27 + 5)
        invoke(data, 1, local_cost=11 + 22 * (k + 1) + 27 + 5)
        for payload in (data, data + b"tail", tag + word(9) + word(0)):
            ok += invoke(payload, method=name, warm=len(payload) > 68)
            sent += 1
    print(f"{sent} static calls, {ok} successes, {misses} hidden methods rejected before STATICCALL")
    return misses, sent, ok


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("package", type=Path)
    args = cli.parse_args()
    if not __debug__:
        cli.error("assertions must be enabled")
    toolchain.activate()
    with chain.anvil() as node:
        check_gas_schedule(node)
        check(node, args.package)
