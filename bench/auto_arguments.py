"""Strict ABI decoding, caller authorization and event ordering on an Anvil chain."""
from pathlib import Path
import argparse

from inventory import raw, static
from run import MAX, chain, check_gas_schedule, toolchain, word


def check(folder):
    toolchain.activate()
    init = (folder / "creation.hex").read_text().strip()
    rt = (folder / "runtime.hex").read_text().strip()
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        alice, bob, helper = rpc.call("eth_accounts")[:3]
        a, b = int(alice, 16), int(bob, 16)
        receipt = rpc.send({"from": alice, "gas": hex(2_000_000), "data": init})
        addr = receipt["contractAddress"]
        assert rpc.call("eth_getCode", addr, "latest") == rt
        gas = {"deploy": int(receipt["gasUsed"], 16)}

        def encode(sig, *xs):
            return rpc.keccak(sig.encode())[:10] + "".join(word(n).hex() for n in xs)

        def event(before, after):
            return (addr, [rpc.keccak(b"Changed(address,address,bool)"), raw(before), raw(after)], raw(1))

        def call(label, sender, data, held, *, out="0x", events=(), ok=False):
            tx = {"from": sender, "to": addr, "gas": hex(200_000), "data": data}
            assert rpc.query(tx) == (ok, out), label
            static(rpc, tx, helper, {"ok": ok, "group": "write", "output": "0x" if ok else out})
            rc = rpc.send(tx)
            logs = [(r["address"], r["topics"], r["data"]) for r in rc["logs"]]
            assert rc["status"] == hex(int(ok)) and logs == list(events), (label, logs)
            assert int(rpc.call("eth_getStorageAt", addr, "0x0", "latest"), 16) == held
            read = dict(tx, data=encode("owner()"))
            assert rpc.query(read) == (True, raw(held))
            static(rpc, read, helper, {"ok": True, "group": "read", "output": raw(held)})
            gas[label] = int(rc["gasUsed"], 16)

        rotate = "rotate(address,bool)"
        call("unclaimed", alice, encode(rotate, b, 1), 0)
        call("claim", alice, encode("claim()"), a, ok=True, events=[event(0, a)])
        call("claimed", bob, encode("claim()"), a)
        call("denied", bob, encode(rotate, b, 1), a, out=encode("Denied(address)", b))
        call("zero", alice, encode(rotate, 0, 1), a)
        call("cancel", alice, encode(rotate, b, 0), a)
        call("truncated", alice, encode(rotate, b, 1)[:-2], a)
        # A malformed word must never be masked, nor reach a user guard.
        for label, x, y in (("address", 2**160 + b, 1), ("bit", b, 2), ("word", b, MAX)):
            call("owner_" + label, alice, encode(rotate, x, y), a)
            call("stranger_" + label, bob, encode(rotate, x, y), a)
        call("handover", alice, encode(rotate, b, 1) + "deed", b, ok=True, out=raw(b), events=[event(a, b)])
        call("former", alice, encode(rotate, a, 1), b, out=encode("Denied(address)", a))
        top = 2**160 - 1
        call("last", bob, encode(rotate, top, 1), top, ok=True, out=raw(top), events=[event(b, top)])
        print("Authority gas including transaction", gas)
        return gas


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    check(parser.parse_args().folder)
