"""Compare compact factory layouts on a private Cancun Anvil.

PATH="$PWD/.work/bench:$PATH" python3 -B scripts/test_atomic_costs.py
"""
from unittest import TestCase

from test_atomic_factory import (ROOT, build, chain, check_gas_schedule, child_address, creation,
                                 execute, hexfile, isolated, raw, word)
from backend.atomic_factory import _deploy_gas, _link
from backend.generate import jumpdests


ARM = bytes.fromhex("5b5f5ffd")
DEFAULT = dict(lookup="getExchange", create="createExchange", setup="setup")
RENAMED = dict(lookup="find87", create="openPool", setup="activate")


def fixtures():
    for name in ("market", "exchange"):
        yield name, hexfile(ROOT / f"backend/{name}.creation.hex"), DEFAULT
    # A minimal child stores the setup argument in slot 0. All padding follows STOP.
    def child(extra):
        return creation({"slots": [], "initial": []}, {}, bytes.fromhex("6004355f5500") + extra)

    tag = bytes.fromhex("66d38203")
    yield "tail", child(bytes(62) + tag), DEFAULT
    yield "wide constructor", child(bytes(112) + ARM), RENAMED
    yield "wide runtime", child(bytes(176) + ARM), RENAMED
    # A PUSH2 size in the child adds a byte to the boot prefix.
    two = bytes(275) + tag + bytes(208) + tag
    assert child(two).rindex(tag) == 512
    yield "repeat", child(two + bytes(32)), DEFAULT
    yield "expansion", child(two), DEFAULT


def original(init, ids):
    # Reconstruct the original compact strategy on the exact same child and ABI.
    pos = init.find(ids[2].to_bytes(4, "big"))
    shared = next((pc for pc in reversed(jumpdests(init[:128])) if init.startswith(ARM, pc)), None)
    runtime, reject = _link(init, ids, pos if 0 <= pos <= len(init) - 36 else None, shared)
    return creation({"slots": [], "initial": []}, {}, runtime, reject=reject), runtime


def measure(rpc, image, init, ids):
    boot, runtime = image
    get, create, setup = [n.to_bytes(4, "big") for n in ids]
    base = {"from": rpc.call("eth_accounts")[0], "gas": hex(1_000_000)}
    token = word(0xabcd)
    with isolated(rpc):
        deploy = execute(rpc, dict(base, data=raw(boot)), (True, raw(runtime)))
        factory = deploy["contractAddress"]
        expected = child_address(rpc, factory, 1)
        result = raw(word(int(expected, 16)))
        receipt = rpc.send(dict(base, to=factory, data=raw(create + token)))
        trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        assert receipt["status"] == "0x1" and trace["output"] == result and not receipt["logs"]
        created, called = trace["calls"]
        assert created["type"] == "CREATE" and created["input"] == raw(init)
        assert created["to"] == expected == called["to"] and not called.get("error")
        assert called["type"] == "CALL" and called["input"] == raw(setup + token)
        assert int(rpc.call("eth_getStorageAt", expected, "0x0", "latest"), 16) == 0xabcd
        lookup = execute(rpc, dict(base, to=factory, data=raw(get + token)), (True, result))
        return tuple(int(r["gasUsed"], 16) for r in (deploy, lookup, receipt))


def check(rpc):
    check_gas_schedule(rpc)
    # The final choice must fit EIP-170, even when the first candidate cannot.
    tight = bytes(24458) + bytes.fromhex("66d38203")
    assert len(build(tight, compact=True)[1]) == 24576
    with TestCase().assertRaisesRegex(ValueError, "invalid Cancun runtime"):
        build(b"\0" + tight, compact=True)
    for name, init, abi in fixtures():
        ids = tuple(int(rpc.keccak(f"{key}(address)".encode())[2:10], 16) for key in abi.values())
        previous = original(init, ids)
        current = build(init, compact=True, **abi)
        before = measure(rpc, previous, init, ids)
        after = measure(rpc, current, init, ids)
        assert after[0] == _deploy_gas(*current)
        assert all(new <= old for new, old in zip(after, before)), (name, before, after)
        if name in ("tail", "wide constructor", "repeat"):
            assert after[0] < before[0], name
        if name == "tail":
            assert after[1] < before[1] and after[2] < before[2]
        if name in ("wide runtime", "expansion"):
            assert previous == current
        print(f"{name} (deploy, lookup, create) {before} -> {after}")


if __name__ == "__main__":
    with chain.anvil() as node:
        check(node)
