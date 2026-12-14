"""Check custom error selectors, argument order, priority and rollback on Cancun Anvil."""
import argparse
from pathlib import Path

from inventory import raw, static
from run import MAX, chain, check_gas_schedule, toolchain, word


def check(folder):
    toolchain.activate()
    init = (folder / "creation.hex").read_text().strip()
    rt = (folder / "runtime.hex").read_text().strip()
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        alice, bob, helper = rpc.call("eth_accounts")[:3]
        receipt = rpc.send({"from": alice, "gas": hex(2_000_000), "data": init})
        addr = receipt["contractAddress"]
        assert rpc.call("eth_getCode", addr, "latest") == rt
        gas = {"deploy": int(receipt["gasUsed"], 16)}

        def encode(sig, *xs):
            return rpc.keccak(sig.encode())[:10] + "".join(word(n).hex() for n in xs)

        def test(label, sender, method, argument, held, error=None):
            tx = {"from": sender, "to": addr, "gas": hex(200_000),
                  "data": encode(method + "(uint256)", argument)}
            expected = error or (raw(held) if method == "book" else "0x")
            assert rpc.query(tx) == (error is None, expected), label
            static(rpc, tx, helper, {"ok": error is None, "group": "write", "output": error or "0x"})
            rc = rpc.send(tx)
            assert rc["status"] == hex(int(error is None)) and not rc["logs"]
            gas[label] = int(rc["gasUsed"], 16)
            read = dict(tx, data=encode("available()"))
            assert rpc.query(read) == (True, raw(10_000 - held)), label

        test("zero", alice, "book", 0, 0, encode("ZeroAmount()"))
        test("book", alice, "book", 7, 7)
        test("full", bob, "book", MAX, 7, encode("NoRoom(address,uint256,uint256)",
                                                  int(bob, 16), MAX, 9993))
        test("short", alice, "cancel", 11, 7, encode("Shortfall(uint256)", 4))
        test("cancel", bob, "cancel", 7, 0)
        test("cancelZero", bob, "cancel", 0, 0, encode("ZeroAmount()"))
        print("Booking gas including transaction", gas)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    check(parser.parse_args().folder)
