"""Exercise generated partial arithmetic on a local EVM, including STATICCALL."""
from pathlib import Path
import argparse

from inventory import raw, static
from run import MAX, chain, check_gas_schedule, toolchain, word


def check(folder):
    toolchain.activate()
    init = (folder / "creation.hex").read_text().strip()
    runtime = (folder / "runtime.hex").read_text().strip()
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        alice, helper = rpc.call("eth_accounts")[:2]
        created = rpc.send({"from": alice, "gas": hex(2_000_000), "data": init})
        address = created["contractAddress"]
        assert rpc.call("eth_getCode", address, "latest") == runtime
        print("deploy", int(created["gasUsed"], 16))

        def encode(name, n):
            return rpc.keccak(f"{name}(uint256)".encode())[:10] + word(n).hex()

        reserve = 10000
        for n in (0, MAX, 10001, 3, 0, 6668, 6667, 1, 1, 0):
            share = reserve // n if n else None
            for method in ("quote", "draw"):
                tx = {"from": alice, "to": address, "gas": hex(200_000), "data": encode(method, n)}
                write = method == "draw"
                ok = share is not None and (not write or share != 0)
                out = raw(share) if ok else ("0x" if n == 0 else encode("Dust", n))
                assert rpc.query(tx) == (ok, out), (method, n)
                static(rpc, tx, helper, {"ok": ok, "group": "write" if write else "read",
                                         "output": "0x" if ok and write else out})
                rc = rpc.send(tx)
                assert rc["status"] == hex(int(ok)) and rc["logs"] == []
                if ok and write:
                    reserve -= share
                assert int(rpc.call("eth_getStorageAt", address, "0x0", "latest"), 16) == reserve
                print(method, n, int(rc["gasUsed"], 16), "ok" if ok else "reverted", reserve)
        assert reserve == 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    check(parser.parse_args().package)
