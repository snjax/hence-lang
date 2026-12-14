"""Exercise certified scalar clients with actual constructor arguments on private Cancun Anvil."""
import argparse
from pathlib import Path

from run import chain, check_gas_schedule, execute, hexfile, isolated, toolchain, word
from static_forward import FIRST, create, deploy


def check(rpc, package, amount, *, batch):
    sender, recipient = rpc.call("eth_accounts")[:2]
    raw = hexfile(package / "peer-creation.hex")
    args = word(int(sender, 16)) + word(amount) + word(int(recipient, 16)) if batch else word(amount)
    base = {"from": sender, "gas": hex(500_000)}
    invalid = [args[:-1], args + b"\x00"]
    if batch:
        invalid.append(b"\x01" + args[1:])  # high byte in an ABI address
    for data in invalid:
        with isolated(rpc):
            execute(rpc, dict(base, data="0x" + (raw + data).hex()), (False, "0x"))

    peer = create(rpc, sender, hexfile(package / "peer-runtime.hex"), raw + args)
    assert peer == FIRST
    client = deploy(rpc, sender, package)

    def data(signature, *xs):
        return rpc.keccak(signature.encode())[:10] + "".join(word(x).hex() for x in xs)

    def invoke(payload, expected):
        req = dict(base, to=client, data=payload)
        result = "0x" if expected is None else "0x" + word(expected).hex()
        assert rpc.query(req) == (expected is not None, result)
        receipt = rpc.send(req)
        assert receipt["status"] == hex(int(expected is not None))
        trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        child, = trace["calls"]
        assert child["type"] == "STATICCALL" and child["input"] == payload
        assert child["to"].lower() == peer and child["from"].lower() == client
        assert child.get("output", "0x") == result and trace.get("output", "0x") == result
        assert ("error" not in child) == (expected is not None)

    if batch:
        invoke(data("balance()"), amount)
        invoke(data("remainder(uint256,uint256)", 2, 3), amount - 5)
        invoke(data("remainder(uint256,uint256)", amount, 1), None)
    else:
        invoke(data("heldNow()"), amount)
        execute(rpc, dict(base, to=peer, data=data("take(uint256)", 3)), (True, "0x"))
        invoke(data("heldNow()"), amount - 3)
        execute(rpc, dict(base, to=peer, data=data("take(uint256)", amount)), (False, "0x"))
        invoke(data("heldNow()"), amount - 3)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("single", type=Path)
    cli.add_argument("batch", type=Path)
    opts = cli.parse_args()
    if not __debug__:
        cli.error("assertions must be enabled")
    toolchain.activate()
    with chain.anvil() as node:
        check_gas_schedule(node)
        for value in (5, 2**256 - 1):
            with isolated(node):
                check(node, opts.single, value, batch=False)
            with isolated(node):
                check(node, opts.batch, value, batch=True)
    print("Confirmed 4 peer/client pairs, 10 invalid CREATEs and 12 nested STATICCALLs.")
