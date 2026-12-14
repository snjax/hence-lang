"""Check a certified LimitsView package against a changing peer on private Cancun Anvil."""
import argparse
from pathlib import Path

from run import chain, check_gas_schedule, execute, hexfile, toolchain, word
from static_forward import FIRST, create, deploy


def check(rpc, package):
    sender = rpc.call("eth_accounts")[0]
    peer = create(rpc, sender, hexfile(package / "peer-runtime.hex"),
                  hexfile(package / "peer-creation.hex"))
    assert peer == FIRST
    client = deploy(rpc, sender, package)
    tx = {"from": sender, "to": client, "gas": hex(500_000)}

    def tag(signature):
        return bytes.fromhex(rpc.keccak(signature.encode())[2:10])

    def invoke(data, value=None, *, expected=None, forward=True, tail=b""):
        req = dict(tx, data="0x" + (data + tail).hex())
        if value is not None:
            req["value"] = hex(value)
        returns = expected is not None
        result = "0x" + (word(expected).hex() if returns else "")
        assert rpc.query(req) == (returns, result)
        receipt = rpc.send(req)
        assert receipt["status"] == hex(int(returns)) and not receipt["logs"]
        trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        assert trace.get("output", "0x") == result
        assert len(trace.get("calls", [])) == int(forward)
        if forward:
            child, = trace["calls"]
            assert child["type"] == "STATICCALL" and not child.get("calls")
            assert child["input"] == "0x" + data.hex() and child["to"].lower() == peer
            assert child["from"].lower() == client and int(child.get("value", "0x0"), 16) == 0
            assert child.get("output", "0x") == result
            assert ("error" not in child) == returns
        if returns:
            short = dict(req, gas=hex(int(receipt["gasUsed"], 16) - 1))
            assert rpc.send(short)["status"] == "0x0"

    available = tag("available()")
    remaining = tag("remaining(uint256)")
    book = tag("book(uint256)") + word(70)
    invoke(available, expected=10000, tail=b"tail")
    invoke(remaining + word(10), expected=9990)
    invoke(remaining + word(10001))  # peer rejects a negative result
    invoke(remaining + word(10)[:-1], forward=False)
    invoke(available, 1, forward=False)
    invoke(book, forward=False)  # existing selector is intentionally hidden
    invoke(available, expected=10000)
    execute(rpc, dict(tx, to=peer, data="0x" + book.hex()), (True, "0x" + word(70).hex()))
    invoke(available, expected=9930)
    invoke(remaining + word(10), expected=9920, tail=b"tail")
    invoke(remaining + word(9930), expected=0)
    invoke(remaining + word(9931))
    print("8 STATICCALLs including 2 peer reverts, 3 local rejections, 6 short-gas rejections")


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
