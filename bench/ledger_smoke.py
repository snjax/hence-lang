"""Exercise a ledger bundle and its declared ABI against an ephemeral Cancun Anvil."""
import argparse
import json
from pathlib import Path

from inventory import static, raw
from run import MAX, chain, check_gas_schedule, toolchain, word


def smoke(folder):
    toolchain.activate()
    init = (folder / "creation.hex").read_text().strip()
    rt = (folder / "runtime.hex").read_text().strip()
    plan = json.loads((folder / "plan.json").read_bytes())
    if plan["name"] == "LiquidityToken":
        assert plan["grant"] is None
    else:
        assert plan["name"] in {"Credits", "Panel", "Rewards", "Split", "Rest",
                                "Restricted", "Windowed"} and plan["grant"] == 1_000_000
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        alice, bob, carol, helper = rpc.call("eth_accounts")[:4]
        a, b, c = [int(who, 16) for who in (alice, bob, carol)]
        launch = {"from": alice, "gas": hex(2_000_000), "data": init}
        assert rpc.query(launch) == (True, rt)
        assert rpc.query(dict(launch, value="0x1")) == (False, "0x")
        receipt = rpc.send(launch)
        assert receipt["status"] == "0x1" and not receipt["logs"]
        addr = receipt["contractAddress"]
        assert rpc.call("eth_getCode", addr, "latest") == rt
        methods = {m["name"]: m["signature"] for m in plan["methods"]}
        for m in plan["methods"]:
            assert int(rpc.keccak(m["signature"].encode())[:10], 16) == m["selector"]

        # Exercise the same event-only projection as LedgerBundle.observed.
        # No knowledge of the selected method or its fee is used here.
        projected = {a: plan["grant"] or 0, b: 0, c: 0, 0: 0}
        transfer = rpc.keccak(b"Transfer(address,address,uint256)")

        def audit(receipt):
            for log in receipt["logs"]:
                if log["address"] != addr or log["topics"][0] != transfer:
                    continue
                src, dst = (int(n, 16) for n in log["topics"][1:])
                amount = int(log["data"], 16)
                projected[src] = projected.get(src, 0) - amount
                projected[dst] = projected.get(dst, 0) + amount
            slots = {1: sum(projected.values()), **{2 + k: v for k, v in projected.items()}}
            for key, expected in slots.items():
                value = int(rpc.call("eth_getStorageAt", addr, hex(key), "latest"), 16)
                assert value == expected, (key, value, expected)

        audit(receipt)

        def call(sender, name, *args):
            data = rpc.keccak(methods.get(name, name).encode())[:10]
            return {"from": sender, "to": addr, "gas": hex(2_000_000),
                    "data": data + "".join(word(n).hex() for n in args)}

        def read(name, *args, expected):
            tx = call(carol, name, *args)
            assert rpc.query(tx) == (True, raw(expected)), name
            static(rpc, tx, helper, {"group": "read", "ok": True, "output": raw(expected)})

        def change(sender, name, args, event, *, funded=True):
            tx = call(sender, name, *args)
            success = event is not None
            assert rpc.query(tx) == ((True, raw(1)) if success else (False, "0x")), tx
            static(rpc, tx, helper, {"group": "write", "ok": funded, "output": "0x"})
            rc = rpc.send(tx)
            audit(rc)
            assert rc["status"] == hex(int(success))
            if event is None:
                assert not rc["logs"]
                return int(rc["gasUsed"], 16)
            (log,) = rc["logs"]
            topic = rpc.keccak(event.encode() + b"(address,address,uint256)")
            pair = args[:2] if name == "transferFrom" else [int(sender, 16), args[0]]
            assert log["address"] == addr and log["topics"] == [topic, *map(raw, pair)]
            assert log["data"] == raw(args[-1])
            return int(rc["gasUsed"], 16)

        if plan["name"] in {"Restricted", "Windowed"}:
            gas = {"deploy": int(receipt["gasUsed"], 16)}
            def rejected(sender, name, args, guard_gas):
                used = change(sender, name, args, None, funded=False)
                data = bytes.fromhex(call(sender, name, *args)["data"][2:])
                intrinsic = 21000 + sum(16 if b else 4 for b in data)
                # Table.refuse prices head, selector chain, size gate, guards and REVERT.
                head = 23 + 22 * (list(methods).index(name) + 1) + 27
                assert used == intrinsic + head + guard_gas + 5, (name, args, used)
                return used

            # Guard prices include operand reads and the short-circuit branch.
            gas["no recipient"] = rejected(alice, "transfer", [0, 0], 24)
            if plan["name"] == "Windowed":
                gas["below minimum"] = rejected(alice, "transfer", [b, 5], 24 + 28)
                gas["over cap"] = rejected(alice, "transfer", [b, 25001], 24 + 28 + 25)
                gas["transfer"] = change(alice, "transfer", [b, 6], "Transfer")
                rejected(alice, "approve", [b, 50000], 24 + 27)
                gas["approve"] = change(alice, "approve", [a, 50000], "Approval")
                rejected(alice, "transferFrom", [a, b, 5], 24 + 24 + 28)
                rejected(alice, "transferFrom", [a, b, 25001], 24 + 24 + 28 + 25)
                read("allowance", a, a, expected=50000)
                gas["transferFrom"] = change(alice, "transferFrom", [a, b, 25000], "Transfer")
                read("allowance", a, a, expected=25000)
                read("balanceOf", a, expected=974994)
                read("balanceOf", b, expected=25006)
                read("totalSupply", expected=1000000)
                print(plan["name"], "gas including transaction", gas)
                return
            gas["over cap"] = rejected(alice, "transfer", [b, 100001], 24 + 25)
            change(alice, "transfer", [1 << 160, 1], None, funded=False)
            change(alice, "transfer", [a, 100000], "Transfer")
            gas["transfer"] = change(alice, "transfer", [b, 100000], "Transfer")
            change(alice, "approve", [a, 1], None, funded=False)
            change(alice, "approve", [0, 1], None, funded=False)
            gas["approve"] = change(alice, "approve", [b, 200000], "Approval")
            rejected(bob, "transferFrom", [0, c, 0], 24)
            rejected(bob, "transferFrom", [a, 0, 0], 24 + 24)
            rejected(bob, "transferFrom", [a, c, 100001], 24 + 24 + 25)
            change(bob, "transferFrom", [a, 1 << 160, 1], None, funded=False)
            read("allowance", a, b, expected=200000)
            read("balanceOf", a, expected=900000)
            gas["transferFrom"] = change(bob, "transferFrom", [a, c, 100000], "Transfer")
            read("allowance", a, b, expected=100000)
            for account, expected in [(0, 0), (a, 800000), (b, 100000), (c, 100000)]:
                read("balanceOf", account, expected=expected)
            read("totalSupply", expected=1000000)
            print(plan["name"], "gas including transaction", gas)
            return

        if plan["name"] in {"Split", "Rest"}:
            balances = {a: 1_000_000, b: 0, c: 0, 0: 0}
            gas = {"deploy": int(receipt["gasUsed"], 16)}
            topic = rpc.keccak(b"Transfer(address,address,uint256)")
            for label, dst, collector, n in [
                ("distinct", b, c, 13789), ("to=self", a, b, 13789),
                ("collector=self", b, a, 13789), ("to=collector", c, c, 13789),
                ("all=self", a, a, balances[a] // 2), ("rounding", 0, c, 1),
                ("zero", b, c, 0), ("underfunded", a, a, MAX),
                ("dirty1", 1 << 160, c, 0), ("dirty2", b, 1 << 160, 0),
            ]:
                tx = call(alice, "distribute", dst, collector, n)
                ok = n <= balances[a] and dst in balances and collector in balances
                assert rpc.query(tx) == ((True, raw(1)) if ok else (False, "0x"))
                static(rpc, tx, helper, {"group": "write", "ok": ok, "output": "0x"})
                rc = rpc.send(tx)
                audit(rc)
                assert rc["status"] == hex(int(ok))
                gas[label] = int(rc["gasUsed"], 16)
                if ok:
                    cut = n * 37 // 10000 if plan["name"] == "Split" else n - n // 7
                    balances[a] -= n
                    assert len(rc["logs"]) == 2
                    for log, (dest, size) in zip(rc["logs"], [(dst, n-cut), (collector, cut)]):
                        balances[dest] += size
                        assert log["address"] == addr and log["topics"] == [topic, raw(a), raw(dest)]
                        assert log["data"] == raw(size)
                else:
                    assert not rc["logs"]
                for key, amount in balances.items():
                    read("balanceOf", key, expected=amount)
                read("totalSupply", expected=sum(balances.values()))
            print(plan["name"], "gas including transaction", gas)
            return

        if plan["name"] == "Rewards":
            change(alice, "pay", [a, 1_000_000], "Transfer")
            change(alice, "pay", [b, 37], "Transfer")
            change(bob, "pay", [c, 38], None, funded=False)
            for first, x in ((a, 999963), (b, 37), (c, 0)):
                for second, y in ((a, 999963), (b, 37), (c, 0)):
                    read("net", first, second, expected=3*x + y - 3*x//10)
                    read("carry", first, second, expected=y)
            print("Rewards passed aliased arithmetic, rounding, logs and rollback")
            return

        if plan["name"] == "LiquidityToken":
            read("name", expected=int.from_bytes(b"Uniswap V1".ljust(32, b"\0"), "big"))
            read("symbol", expected=int.from_bytes(b"UNI-V1".ljust(32, b"\0"), "big"))
            read("decimals", expected=18)
            read("totalSupply", expected=0)
            read("balanceOf", a, expected=0)
            change(alice, "transfer", [a, 0], "Transfer")
            change(alice, "transfer", [b, 1], None, funded=False)
            change(alice, "approve", [b, 23], "Approval")
            read("allowance", a, b, expected=23)
            change(bob, "transferFrom", [a, 0, 0], "Transfer")
            change(bob, "transferFrom", [a, c, 1], None, funded=False)
            read("allowance", a, b, expected=23)
            for sender, method, args in [(alice, "pay(address,uint256)", [b, 0]),
                                         (bob, "transferFrom", [a, b]),
                                         (alice, "transfer", [2**160, 0]),
                                         (alice, "allowance", [a, 2**160])]:
                assert rpc.query(call(sender, method, *args)) == (False, "0x")
            # This stand-alone ABI has no mint. Exercise the runtime theorem
            # on one valid funded state like those supplied by an exchange.
            rpc.call("anvil_setStorageAt", addr, raw(1), raw(1_000_000))
            rpc.call("anvil_setStorageAt", addr, raw(2+a), raw(1_000_000))
            projected[a] = 1_000_000
            read("totalSupply", expected=1_000_000)
            read("balanceOf", a, expected=1_000_000)
            change(alice, "transfer", [a, 1_000_000], "Transfer")
            change(alice, "transfer", [b, 999_950], "Transfer")
            change(bob, "transferFrom", [a, a, 10], "Transfer")
            read("balanceOf", a, expected=50)
            read("allowance", a, b, expected=13)
            change(bob, "transferFrom", [a, c, 14], None)
            read("allowance", a, b, expected=13)
            read("balanceOf", a, expected=50)
            change(bob, "transferFrom", [a, c, 13], "Transfer")
            read("balanceOf", c, expected=13)
            read("balanceOf", a, expected=37)
            read("allowance", a, b, expected=0)
            print("LiquidityToken passed all nine methods on initial and synthetic funded states")
            return

        read("name", expected=int.from_bytes(b"Studio Credits".ljust(32, b"\0"), "big"))
        read("symbol", expected=int.from_bytes(b"CREDIT".ljust(32, b"\0"), "big"))
        read("decimals", expected=0)
        read("creditsOf", a, expected=1_000_000)
        read("balanceOf", b, expected=0)
        read("allowance", a, b, expected=0)
        change(alice, "pay", [a, 1_000_000], "Transfer")
        read("balanceOf", a, expected=1_000_000)
        change(alice, "pay", [b, 19], "Transfer")
        change(alice, "approve", [b, 50], "Approval")
        change(bob, "transferFrom", [a, a, 10], "Transfer")
        read("allowance", a, b, expected=40)
        change(bob, "transferFrom", [a, c, 41], None)
        read("creditsOf", c, expected=0)
        read("allowance", a, b, expected=40)
        change(bob, "transferFrom", [a, c, 40], "Transfer")
        change(bob, "pay", [c, 20], None, funded=False)
        change(alice, "approve", [b, MAX], "Approval")
        change(bob, "transferFrom", [a, b, 1], "Transfer")
        read("allowance", a, b, expected=MAX-1)
        change(bob, "pay", [0, 1], "Transfer")
        read("balanceOf", 0, expected=1)
        read("balanceOf", a, expected=999940)
        read("creditsOf", b, expected=19)
        read("creditsOf", c, expected=40)
        read("totalSupply", expected=1_000_000)
        if plan["name"] == "Panel":
            read("outstanding", b, expected=1_000_000-19)
            read("weighted", a, b, expected=(3*999940+19)//4)
            read("weighted", b, a, expected=(3*19+999940)//4)
            read("weighted", a, a, expected=999940)
            for args in ((a,), (a+2**160, b), (a, b+2**160)):
                assert rpc.query(call(carol, "weighted", *args)) == (False, "0x")
        good = call(alice, "creditsOf", a)
        for bad in (call(alice, "transfer(address,uint256)", b, 1),
                    call(alice, "creditsOf", a + 2**160), dict(good, data=good["data"][:-2]),
                    dict(good, data="0x"), dict(good, data="0x1234"), dict(good, value="0x1")):
            assert rpc.query(bad) == (False, "0x"), bad
        assert rpc.query(dict(good, data=good["data"]+"0123")) == (True, raw(999940))
        print(plan["name"], "passed deployment, aliased reads, logs, static calls, rollback and malformed ABI checks")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path)
    smoke(parser.parse_args().bundle)
