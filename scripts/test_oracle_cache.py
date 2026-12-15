"""Run a built Fixed OracleCache package on Cancun, using real CREATEs.

    python3 scripts/test_oracle_cache.py .work/OracleCache
"""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "bench"), str(ROOT)]
from run import chain, hexfile
from scenario import signature, word
from backend.constructor import creation
from backend.generate import Image


def selectors(rpc, abi):
    """Check the public surface before using the package ABI to encode calls."""
    ctor, = (e for e in abi if e["type"] == "constructor")
    assert ctor["stateMutability"] == "nonpayable" and [p["type"] for p in ctor["inputs"]] == ["address"]
    methods = [e for e in abi if e["type"] == "function"]
    assert len(abi) == 5 and len(methods) == 4
    assert {signature(e): (e["stateMutability"], [o["type"] for o in e["outputs"]])
            for e in methods} == {
        "stored()": ("view", ["uint256"]), "live()": ("view", ["uint256"]),
        "sync()": ("nonpayable", []), "asset()": ("view", ["address"]),
    }
    return {e["name"]: rpc.keccak(signature(e).encode())[:10] for e in methods}


def callback(stored):
    """A 32-byte test message configures the reply length, 255 selects REVERT.

    For balanceOf(address), attempt stored() on the caller and encode its
    success bit in the reply. The trace checks the nested call independently.
    """
    image = Image()
    image.emit(f"""
        SIZE 32 EQ @set JUMPI
        {stored} 0 STORE 0 0 4 28 CALLER GAS STATICCALL
        0 SLOAD DUP1 255 EQ @fail JUMPI
        SWAP1 DUP2 ADD 0 STORE 0 RETURN
        fail: DEST 99 0 STORE 32 0 REVERT
        set: DEST 0 LOAD 0 SSTORE STOP
    """)
    return image.link()


def exercise(rpc, package):
    assert rpc.call("anvil_nodeInfo")["hardFork"] == "Cancun"
    tags = selectors(rpc, json.loads((package / "abi.json").read_bytes()))
    init, code = (hexfile(package / name) for name in ("creation.hex", "runtime.hex"))
    owner, user = rpc.call("eth_accounts")[:2]
    base = {"from": owner, "gas": hex(1_000_000)}

    def deploy(creation_code, runtime):
        receipt = rpc.send(dict(base, data="0x"+creation_code.hex()))
        address = receipt["contractAddress"]
        assert receipt["status"] == "0x1" and rpc.call("eth_getCode", address, "latest") == "0x"+runtime.hex()
        return address

    def install(asset):
        cache = deploy(init + bytes.fromhex(word(asset)), code)
        state(cache, asset, 0)
        return cache

    def state(cache, asset, amount):
        for name, value in (("asset", asset), ("stored", amount)):
            assert rpc.query(dict(base, to=cache, data=tags[name])) == (True, "0x"+word(value)), name

    def invoke(cache, asset, name, expected, *, ok=True):
        tx = {**base, "from": user, "to": cache, "data": tags[name]}
        want = "0x"+(word(expected) if ok and name == "live" else "")
        assert rpc.query(tx) == (ok, want), (name, expected)
        receipt = rpc.send(tx)
        assert (receipt["status"], receipt["logs"]) == (hex(int(ok)), []), receipt
        trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        assert trace.get("error") == (None if ok else "execution reverted"), trace
        call, = trace["calls"]
        assert (call["type"], call["from"], call["to"], call["input"]) == (
            "STATICCALL", cache, asset, "0x70a08231"+word(cache)), call
        return call

    token = deploy(*(hexfile(ROOT / f"backend/token.{k}.hex") for k in ("creation", "runtime")))
    cache = install(token)
    prior = 0
    for delta in (123, 456):
        data = "0xa9059cbb" + word(cache) + word(delta)
        assert rpc.send(dict(base, to=token, data=data))["status"] == "0x1"
        invoke(cache, token, "live", prior+delta)
        state(cache, token, prior)
        invoke(cache, token, "sync", None)
        prior += delta
        state(cache, token, prior)

    peer_code = callback(tags["stored"])
    peer = deploy(creation(peer_code, [], []), peer_code)
    cache = install(peer)
    prior = 0
    for mode in (32, 0, 31, 33, 64, 255, 32):
        assert rpc.send(dict(base, to=peer, data="0x"+word(mode)))["status"] == "0x1"
        for name in ("live", "sync"):
            readable = name == "live"
            call = invoke(cache, peer, name, 33 if readable else None, ok=mode == 32)
            assert call.get("error") == ("execution reverted" if mode == 255 else None), call
            expected = word(99) if mode == 255 else word(mode + int(readable)).ljust(2*mode, "0")[:2*mode]
            assert call.get("output", "0x") == "0x"+expected, call
            nested, = call["calls"]
            assert (nested["type"], nested["from"], nested["to"], nested["input"]) == (
                "STATICCALL", peer, cache, tags["stored"]), nested
            assert nested.get("error") == (None if readable else "execution reverted"), nested
            assert nested.get("output", "0x") == ("0x"+word(prior) if readable else "0x"), nested
            if mode == 32 and not readable:
                prior = 32
            state(cache, peer, prior)
    print("OracleCache Cancun OK: 4 CREATEs, 18 traced calls, real ERC20 and 14 callbacks")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    if not __debug__:
        parser.error("assertions are required")
    args = parser.parse_args()
    with chain.anvil() as rpc:
        exercise(rpc, args.package)
