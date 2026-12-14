"""Deploy the same verified constructor with different creators and transaction budgets."""
from pathlib import Path
import argparse

from inventory import raw
from run import chain, check_gas_schedule, toolchain, word


def check(folder):
    toolchain.activate()
    init = (folder / "creation.hex").read_text().strip()
    rt = (folder / "runtime.hex").read_text().strip()
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        alice, bob = rpc.call("eth_accounts")[:2]

        def deploy(who, gas, value=0):
            return rpc.send({"from": who, "gas": hex(gas), "data": init, "value": hex(value)})

        def encode(sig, *xs):
            return rpc.keccak(sig.encode())[:10] + "".join(word(int(x, 16)).hex() for x in xs)

        def owner(addr, who):
            assert rpc.query({"from": alice, "to": addr, "data": encode("owner()")}) == (
                True, raw(int(who, 16)))
            assert int(rpc.call("eth_getStorageAt", addr, "0x0", "latest"), 16) == int(who, 16)

        first = deploy(alice, 2_000_000)
        gas = int(first["gasUsed"], 16)
        short = deploy(bob, gas - 1)
        rejected = deploy(bob, gas, value=1)
        assert short["status"] == rejected["status"] == "0x0"
        assert int(short["gasUsed"], 16) == gas - 1
        assert int(rejected["gasUsed"], 16) < gas - 1
        second = deploy(bob, gas)
        assert first["status"] == second["status"] == "0x1"
        assert int(second["gasUsed"], 16) == gas
        a, b = (rc["contractAddress"] for rc in [first, second])
        assert a != b
        for addr, who in ((a, alice), (b, bob)):
            assert rpc.call("eth_getCode", addr, "latest") == rt
            owner(addr, who)

        request = {"to": a, "data": encode("nominate(address)", bob), "gas": hex(150_000)}
        assert rpc.query({**request, "from": bob}) == (False, encode("Unauthorized(address)", bob))
        changed = rpc.send({**request, "from": alice})
        assert changed["status"] == "0x1"
        assert [row["topics"] for row in changed["logs"]] == [
            [rpc.keccak(b"Reassigned(address,address)"), raw(int(alice, 16)), raw(int(bob, 16))]]
        owner(a, bob)
        owner(b, bob)
        print(f"Owner deploy {gas}, nominate {int(changed['gasUsed'], 16)} gas including transaction")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    check(parser.parse_args().folder)
