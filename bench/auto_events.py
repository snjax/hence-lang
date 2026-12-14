"""Compare scalar event topic/data order and static, revert and success receipts."""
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

        def event(sig, indexed=(), fields=()):
            return (addr, [rpc.keccak(sig.encode()), *map(raw, indexed)],
                    "0x" + "".join(word(n).hex() for n in fields))

        def call(label, sender, data, held, *, out="0x", ok=True, early=False, events=()):
            tx = {"from": sender, "to": addr, "gas": hex(200_000), "data": data}
            assert rpc.query(tx) == (ok, out), label
            static(rpc, tx, helper, {"ok": not early, "group": "write", "output": out if early else "0x"})
            rc = rpc.send(tx)
            logs = [(r["address"], r["topics"], r["data"]) for r in rc["logs"]]
            assert rc["status"] == hex(int(ok)) and logs == list(events), (label, logs)
            assert int(rpc.call("eth_getStorageAt", addr, "0x0", "latest"), 16) == held
            gas[label] = int(rc["gasUsed"], 16)

        reserve, cancel = "reserve(uint256,uint256)", "cancel(uint256,uint256)"
        call("ping", alice, encode("ping()"), 0, events=[event("Checked()")])
        for who, i, x, y in [(alice, 4, 0, 7), (bob, MAX, 7, 15)]:
            caller = int(who, 16)
            logs = [event("Changed(uint256,address,uint256,uint256)", (caller, i), (x, y)),
                    event("Noted(address)", (caller,))]
            call(f"reserve{y}", who, encode(reserve, i, y-x), y, out=raw(y), events=logs)
        call("full", alice, encode(reserve, 12, MAX), 15,
             out=encode("Full(uint256)", 9985), ok=False, early=True)
        call("implicit", bob, encode(cancel, 9, 16), 15, ok=False)
        call("cancel", bob, encode(cancel, 9, 2), 13,
             events=[event("Cancelled(address,uint256,uint256)", (int(bob, 16), 9, 2))])
        print("Registration gas including transaction", gas)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    check(parser.parse_args().folder)
