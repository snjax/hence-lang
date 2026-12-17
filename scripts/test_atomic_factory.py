"""PATH="$PWD/.work/bench:$PATH" python3 -B scripts/test_atomic_factory.py [--compact]

Run on private Cancun Anvil. Print reproducible call inputs and gas for EVM replay.
The factory nonce advances with each successful creation, including access-list calls.
"""
import argparse
from functools import partial
import hashlib
import json
from pathlib import Path
import sys
from unittest import TestCase

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "bench")]

from backend.atomic_factory import build
from run import chain, check_gas_schedule, execute, hexfile, intrinsic, isolated, word
from scripts.inventory_boot import creation


def raw(data):
    return "0x" + data.hex()


def child_address(rpc, factory, nonce):
    # Single-byte positive nonce in RLP([factory, nonce]).
    assert 1 <= nonce < 128
    encoded = b"\xd6\x94" + bytes.fromhex(factory[2:]) + bytes([nonce])
    return "0x" + rpc.keccak(encoded)[-40:]


def access_fee(entries):
    # Intrinsic gas counts every occurrence, even if a slot is already warm.
    return sum(2_400 + 1_900 * len(item["storageKeys"]) for item in entries)


def check(rpc, *, compact=False):
    check_gas_schedule(rpc)
    sender, other = rpc.call("eth_accounts")[:2]
    base = {"from": sender, "gas": hex(1_000_000)}
    market = hexfile(ROOT / "backend/market.creation.hex")
    exchange = hexfile(ROOT / "backend/market.runtime.hex")
    link = partial(build, compact=compact)
    boot, runtime = link(market)
    # Pin the old default linker independently of changes to the Market template.
    assert hashlib.sha256(build(b"\0")[0]).hexdigest() == "dc7539a9f603d42afeecba6ea305bcfcb11d30da0aeba29d459f6dc0aa66a251"
    assert link(market, lookup="getExchange", create="createExchange", setup="setup") == (boot, runtime)
    assert runtime.endswith(market)
    with isolated(rpc):
        execute(rpc, dict(base, data=raw(boot), value="0x1"), (False, "0x"))
    deploy = execute(rpc, dict(base, data=raw(boot)), (True, raw(runtime)))
    factory = deploy["contractAddress"]
    assert rpc.call("eth_getCode", factory, "latest") == raw(runtime)
    rows = {}
    report = dict(sender=sender, factory=factory, creationBytes=len(boot), runtimeBytes=len(runtime),
                  deploy=int(deploy["gasUsed"], 16), calls=rows)

    def selector(signature):
        return bytes.fromhex(rpc.keccak(signature.encode())[2:10])

    get = selector("getExchange(address)")
    create = selector("createExchange(address)")
    setup = selector("setup(address)")
    token = 0xabcd

    def measured(name, tx, receipt, output, children=()):
        cost = intrinsic(bytes.fromhex(tx["data"][2:])) + access_fee(tx.get("accessList", ()))
        used = int(receipt["gasUsed"], 16)
        rows[name] = dict(tx=tx, output=output, success=receipt["status"] == "0x1", used=used,
                          frame=int(tx["gas"], 16) - cost, frameUsed=used - cost,
                          children=[dict(op=c["type"], gas=int(c["gas"], 16),
                                         used=int(c["gasUsed"], 16), error=c.get("error"))
                                    for c in children])

    def simple(name, data, result=None, **kwargs):
        tx = dict(base, to=factory, data=raw(data), **kwargs)
        expected = (False, "0x") if result is None else (True, raw(word(result)))
        measured(name, tx, execute(rpc, tx, expected), expected[1])

    # Nonzero high byte ensures the truncated token is nonzero even after ABI padding.
    for method in (get, create):
        full = method + word((1 << 160) - 1)
        for size in range(len(full)):
            assert rpc.query(dict(base, to=factory, data=raw(full[:size]))) == (False, "0x")
        simple("dirty-" + method.hex(), method + word((1 << 160) | token))
        simple("value-" + method.hex(), method + word(token), value="0x1")
    simple("short", (create + word(0xabcd))[:-1])
    simple("unknown", b"\xff" * 4 + word(token))
    simple("createZero", create + word(0))
    simple("lookupZero", get + word(0), 0)
    simple("absent", get + word(token), 0)

    def state(address, key, nonce, stored=0):
        assert int(rpc.call("eth_getTransactionCount", address, "latest"), 16) == nonce
        assert int(rpc.call("eth_getStorageAt", address, hex(key), "latest"), 16) == stored

    def trial(name, address, init, key=token, nonce=1, tail=b"", gas=1_000_000,
              failure=None, attempted=("CREATE", "CALL"), create_tag=create, setup_tag=setup, access=()):
        child = child_address(rpc, address, nonce)
        state(address, key, nonce)
        assert rpc.call("eth_getCode", child, "latest") == "0x"
        tx = dict(base, to=address, data=raw(create_tag + word(key) + tail), gas=hex(gas))
        if access:
            tx["accessList"] = access
        receipt = rpc.send(tx)
        if access:
            mined = rpc.call("eth_getTransactionByHash", receipt["transactionHash"])
            assert mined["accessList"] == access
        trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        children = trace["calls"]
        assert tuple(c["type"] for c in children) == attempted
        assert children[0]["input"] == raw(init)
        for c in children:
            assert c["from"] == address and int(c["value"], 16) == 0 and not c.get("calls")
        if len(children) == 2:
            created, call = children
            assert created["to"] == child == call["to"] and not created.get("error")
            assert call["input"] == raw(setup_tag + word(key))
            if init == market:
                assert created["output"] == raw(exchange) and call.get("output", "0x") == "0x"
        assert not receipt["logs"]
        if failure:
            assert receipt["status"] == "0x0" and trace.get("output", "0x") == "0x"
            assert trace["error"] == failure[0] and children[-1].get("error") == failure[1]
            # Includes undoing CREATE's nonce, the code deposit and any partial setup writes.
            state(address, key, nonce)
            assert rpc.call("eth_getCode", child, "latest") == "0x"
            assert rpc.call("eth_getTransactionCount", child, "latest") == "0x0"
            for slot in (0, 3 << 159):
                assert int(rpc.call("eth_getStorageAt", child, hex(slot), "latest"), 16) == 0
        else:
            assert receipt["status"] == "0x1" and trace["output"] == raw(word(int(child, 16)))
            assert not children[-1].get("error")
            state(address, key, nonce + 1, int(child, 16))
            assert rpc.call("eth_getCode", child, "latest") == created["output"]
            if init == market:
                for method, value in (("factoryAddress()", int(address, 16)), ("tokenAddress()", key)):
                    assert rpc.query(dict(base, to=child, data=raw(selector(method)))) == (True, raw(word(value)))
        if address == factory:
            measured(name, tx, receipt, trace.get("output", "0x"), children)
        return child

    revert, oog = "execution reverted", "out of gas"
    trial("createOOG", factory, market, gas=700_000, failure=(revert, oog), attempted=("CREATE",))
    trial("setupOOG", factory, market, gas=730_000, failure=(revert, oog))
    trial("parentOOG", factory, market, gas=750_000, failure=(oog, None))
    # One gas short in the final reply also rolls back the successful registry SSTORE.
    with isolated(rpc):
        trial("estimate", factory, market)
    enough = rows.pop("estimate")["used"]
    trial("replyOOG", factory, market, gas=enough - 1, failure=(oog, None))
    first = trial("retry", factory, market)
    report["first"] = first
    simple("duplicate", create + word(token), **{"from": other})
    execute(rpc, {"from": other, "gas": base["gas"], "to": first, "data": raw(setup + word(123))},
            (False, "0x"))
    # Even a valid alternate initcode in the suffix must not affect the deployed template.
    maximum = (1 << 160) - 1
    second = trial("suffix", factory, market, maximum, 2, b"\x5f\x5f\xfd")
    assert first != second
    simple("lookup", get + word(token), int(first, 16))
    simple("lookupSuffix", get + word(maximum) + b"\xff", int(second, 16))
    state(factory, token, 3, int(first, 16))

    # Warm slots at the next CREATE address before its code exists. Keep the
    # same calldata price as retry, so only distinct accessed slots save gas.
    def entry(address, *keys):
        return dict(address=address, storageKeys=[raw(word(k)) for k in keys])

    def warmed(name, nonce, slots, setup_cost, *, registry=False, fail=False):
        key = token + nonce
        child = child_address(rpc, factory, nonce)
        access = [entry(child, *group) for group in slots]
        if registry:
            access.append(entry(factory, key))
        frame = rows["retry"]["frameUsed"] - (44_496 - setup_cost) - (2_000 if registry else 0)
        limit = intrinsic(create + word(key)) + access_fee(access) + frame
        trial(name, factory, market, key, nonce, gas=limit - int(fail), access=access,
              failure=(oog, None) if fail else None)
        row = rows[name]
        assert row["children"][1]["used"] == setup_cost, (name, row)
        assert row["frameUsed"] == row["frame"] == frame - int(fail), (name, row)

    factory_slot = 3 << 159
    warmed("warmToken", 3, [(0,)], 42_496)
    warmed("warmFactory", 4, [(factory_slot,)], 42_496)
    warmed("warmBothOOG", 5, [(0, factory_slot)], 40_496, fail=True)
    warmed("warmBoth", 5, [(0, factory_slot)], 40_496)
    warmed("warmDuplicates", 6, [(0, 0), (factory_slot, 0)], 40_496)
    warmed("warmUnused", 7, [(1,)], 44_496)
    warmed("warmRegistry", 8, [], 44_496, registry=True)
    state(factory, token, 9, int(first, 16))

    # Deliberately mislinked templates. Each is embedded in a separate factory.
    def template(code):
        return creation({"slots": [], "initial": []}, {}, bytes.fromhex(code))

    for init, ops, error in [(b"\x5f\x5f\xfd", ("CREATE",), revert),
                             (b"\x00", ("CREATE",), None),
                             (template("5f5ffd"), ("CREATE", "CALL"), revert),
                             (template("60205ff3"), ("CREATE", "CALL"), None)]:
        boot, runtime = link(init)
        address = execute(rpc, dict(base, data=raw(boot)), (True, raw(runtime)))["contractAddress"]
        trial("mislinked", address, init, failure=(revert, error), attempted=ops)

    # Keep additional ABI probes out of the original replay journal.
    errors = TestCase()
    with errors.assertRaisesRegex(ValueError, "boolean"):
        build(market, compact=1)
    for role in ("lookup", "create", "setup"):
        for name in ("", "1name", "a.b", "init(address)", "init\n", "ä", "a"*256, [], None):
            with errors.assertRaisesRegex(ValueError, "single method name"):
                link(market, **{role: name})
    with errors.assertRaisesRegex(ValueError, "duplicate"):
        link(market, lookup="createExchange")
    assert selector("entry80606(address)") == selector("entry129906(address)") == bytes.fromhex("0d494b60")
    with errors.assertRaisesRegex(ValueError, "collision at 0x0d494b60"):
        link(market, lookup="entry80606", create="entry129906")

    # A PUSH4 operand is not a jump destination. Exercise the empty revert from
    # both constructor and dispatch, distinguishing it from an invalid jump.
    fake, image = link(bytes.fromhex("635b5f5ffd00"))
    execute(rpc, dict(base, data=raw(fake), value="0x1"), (False, "0x"))
    probe = execute(rpc, dict(base, data=raw(fake)), (True, raw(image)))["contractAddress"]
    execute(rpc, dict(base, to=probe, data="0x"), (False, "0x"))

    # This child records the received address. Inspect the full calldata independently.
    init = template("6004355f5500")
    boot, runtime = link(init, lookup="find87", create="openPool", setup="activate")
    address = execute(rpc, dict(base, data=raw(boot)), (True, raw(runtime)))["contractAddress"]
    find = selector("find87(address)")  # Leading zero, so the linker can emit PUSH3.
    open_pool = selector("openPool(address)")

    def request(tag):
        return dict(base, to=address, data=raw(tag + word(token)))

    assert rpc.query(request(get)) == rpc.query(request(create)) == (False, "0x")
    assert rpc.query(request(find)) == (True, raw(word(0)))
    child = trial("renamed", address, init, create_tag=open_pool, setup_tag=selector("activate(address)"))
    state(child, 0, 1, token)
    assert rpc.query(request(find)) == (True, raw(word(int(child, 16))))
    assert rpc.query(request(open_pool)) == (False, "0x")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--compact", action="store_true", help="replay the compact parent image")
    args = parser.parse_args()
    for malformed in (b"", b"\x00" * 24576, bytearray(b"\x00")):
        try:
            build(malformed)
        except ValueError:
            continue
        raise AssertionError("accepted invalid template")
    with chain.anvil() as node:
        print(json.dumps(check(node, compact=args.compact), indent=2))
