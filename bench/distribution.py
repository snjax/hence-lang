"""Compare two kernel-checked implementations of one implicit distribution."""
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from run import chain, check_gas_schedule, execute, hexfile, isolated, toolchain, word

ROOT = toolchain.ROOT
sys.path.insert(0, str(ROOT / "scripts"))
import auto
from verify_auto import verify


def measure(rpc, path, slots):
    users = rpc.call("eth_accounts")
    tx = {"from": users[0], "gas": hex(2_000_000)}
    init = hexfile(path / "creation.hex")
    rt = hexfile(path / "runtime.hex")
    receipt = execute(rpc, dict(tx, data="0x"+init.hex()), (True, "0x"+rt.hex()))
    tx["to"] = receipt["contractAddress"]
    assert rpc.call("eth_getCode", tx["to"], "latest") == "0x"+rt.hex()
    row = dict(slots=len(slots), runtime=len(rt), deploy=int(receipt["gasUsed"], 16))

    def invoke(label, signature, expected, args="", success=True):
        data = rpc.keccak(signature.encode())[:10] + args
        result = execute(rpc, dict(tx, data=data), (success, expected))
        row[label] = int(result["gasUsed"], 16)

    total = 0
    for label, n in (("first", 10), ("again", 24), ("limit", 9966), ("rejected", 1)):
        success = total + n <= 10000
        if success:
            total += n
        invoke(label, "accrue(uint256)", "0x", word(n).hex(), success)
        values = dict(units=total, earned=3*total, fees=total)
        for field, number in slots.items():
            assert int(rpc.call("eth_getStorageAt", tx["to"], hex(number), "latest"), 16) == values[field]
        invoke(label + "_proceeds", "proceeds()", "0x"+word(values["earned"]).hex())
        invoke(label + "_charges", "charges()", "0x"+word(total).hex())
    return row


def compare(first, second):
    compact, explicit = auto.previous(first), auto.previous(second)
    assert compact == {"units": 0} and explicit == {"units": 0, "earned": 1, "fees": 2}
    toolchain.activate()
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        for package, layout in ((first, compact), (second, explicit)):
            with isolated(rpc):
                print(json.dumps(measure(rpc, package, layout)), flush=True)


def main():
    src = ROOT / "examples/auto/Distribution.hence"
    if not __debug__:
        raise ValueError("assertions must be enabled")
    if len(sys.argv) == 3:
        first, second = map(Path, sys.argv[1:])
        for p in (first, second):
            verify(src, p)
        return compare(first, second)
    if len(sys.argv) != 1:
        raise ValueError("expected assertions and either zero or two package paths")
    with TemporaryDirectory() as folder:
        first = auto.build(src, Path(folder) / "compact")
        second = auto.build(src, Path(folder) / "explicit", pinned=dict(units=0, earned=1, fees=2))
        compare(first, second)


if __name__ == "__main__":
    main()
