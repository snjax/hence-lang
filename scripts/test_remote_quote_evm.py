"""Compare both RemoteQuotes views with checked integer arithmetic on Cancun.

    python3 -B scripts/test_remote_quote_evm.py .work/RemoteQuotes [--fee 997]
"""
import argparse
import json
from pathlib import Path

from allowance_fixture import ROOT, encode
from fixed_token_fixture import TokenChain, check_call
from run import MAX, chain, execute, hexfile
from scenario import signature, word
from static_forward import create
from backend.generate import Image


def quote(name, reserve, n, y, fee):
    """None denotes a revert. Check intermediates before integer division."""
    if n == 0 or reserve == 0:
        return None
    if name == "quoteIn":
        if y == 0:
            return None
        net = n * fee
        numerator, denominator = net * y, reserve * 1000 + net
    else:
        assert name == "quoteOut"
        if n >= y:
            return None
        numerator, denominator = reserve * n * 1000, (y - n) * fee
    # All factors are positive, so the final products bound their prefixes.
    if max(numerator, denominator) > MAX:
        return None
    result = numerator // denominator + int(name == "quoteOut")
    return result if result <= MAX else None


def peer_code():
    """Set the reply word and length with a 64-byte message. 255 selects REVERT."""
    image = Image()
    image.emit("""
        SIZE 64 EQ @set JUMPI
        0 SLOAD 0 STORE 1 SLOAD DUP1 255 EQ @fail JUMPI 0 RETURN
        fail: DEST 32 0 REVERT
        set: DEST 0 LOAD 0 SSTORE 32 LOAD 1 SSTORE STOP
    """)
    return image.link()


def exercise(rpc, package, fee):
    evm = TokenChain(rpc)
    user = rpc.call("eth_accounts")[1]
    abi = json.loads((package / "abi.json").read_bytes())
    ctor, = (e for e in abi if e["type"] == "constructor")
    assert ctor["stateMutability"] == "nonpayable"
    assert [p["type"] for p in ctor["inputs"]] == ["address", "uint256"]
    methods = [e for e in abi if e["type"] == "function"]
    assert {signature(e): (e["stateMutability"], [p["type"] for p in e["outputs"]])
            for e in methods} == {
        "quoteIn(uint256)": ("view", ["uint256"]), "quoteOut(uint256)": ("view", ["uint256"])}
    tags = {e["name"]: rpc.keccak(signature(e).encode())[:10] for e in methods}
    init, runtime = (hexfile(package / f"{k}.hex") for k in ("creation", "runtime"))

    def install(peer, reserve):
        args = bytes.fromhex(encode((peer, reserve)))
        return create(rpc, evm.deployer, runtime, init + args)

    def check(client, peer, reserve, n, y, *, size=32, tail=""):
        for name, tag in tags.items():
            expected = quote(name, reserve, n, y, fee) if size == 32 else None
            ok = expected is not None
            reply = "0x"+word(expected) if ok else "0x"
            calls = evm.send(user, client, tag + word(n) + tail, ok=ok, reply=reply)
            # The DSL rejects zero before the read and tests reserve only afterwards.
            if n == 0:
                assert not calls, calls
                continue
            child, = calls
            length = 32 if size == 255 else size
            data = word(y).ljust(2*length, "0")[:2*length]
            assert not check_call(child, "STATICCALL", client, peer, "0x70a08231"+word(client),
                                  "0x"+data, ok=size != 255)

    # Real mint and transfers. Reusing the same client makes stale reads visible.
    mint = hexfile(ROOT / "backend/token.creation.hex")
    minted = rpc.send(dict(evm.base, data="0x"+mint.hex()))
    token = minted["contractAddress"]
    assert minted["status"] == "0x1"
    assert rpc.call("eth_getCode", token, "latest") == "0x"+hexfile(ROOT / "backend/token.runtime.hex").hex()
    client = install(token, fee)
    check(client, token, fee, 1, 0)
    balance = 0
    for y, inputs in [(2, (0, 1, 2, 3)), (1_000_003, (1, 73, 10_001, 1_000_002, MAX))]:
        data = "0xa9059cbb"+encode((client, y - balance))
        assert rpc.send(dict(evm.base, to=token, data=data))["status"] == "0x1"
        balance = y
        # At reserve=fee, y=2, n=1, quoteIn rounds to zero and quoteOut
        # adds one even when the ratio is exactly 1000 for ordinary fees.
        for n in inputs:
            check(client, token, fee, n, y)
    check(client, token, fee, 73, balance, tail="ffaa")
    for tag in tags.values():
        # Removing the last byte still leaves a nonzero input after EVM padding.
        tx = dict(evm.base, to=client, data=tag+word(257))
        execute(rpc, dict(tx, value="0x1"), (False, "0x"))
        execute(rpc, dict(tx, data=tx["data"][:-2]), (False, "0x"))

    peer = create(rpc, evm.deployer, peer_code())

    def answer(y, size=32):
        data = "0x"+encode((y, size))
        execute(rpc, dict(evm.base, to=peer, data=data), (True, "0x"))

    client = install(peer, 1)
    for size in (0, 31, 33, 64, 255, 32):
        answer(4096, size)
        check(client, peer, 1, 3, 4096, size=size)

    # Straddle the checked boundaries even where the final quotient would fit.
    for reserve, n, y in [
        (0, 1, 2), (1 << 120, 1 << 119, 1 << 120),
        (1, 1, MAX // fee), (1, 1, MAX // fee + 1), (1, 1, MAX // fee + 2),
        (1, MAX // fee + 1, 1), (2, MAX - 1, MAX),
        ((MAX - fee) // 1000, 1, 2), ((MAX - fee) // 1000 + 1, 1, 2),
        (MAX // 1000, 1, 2), (MAX // 1000 + 1, 1, 2),
    ]:
        if n <= MAX and y <= MAX:
            answer(y)
            check(install(peer, reserve), peer, reserve, n, y)
    print(f"RemoteQuotes (fee {fee}) passed on Cancun with the ERC-20 and controlled replies.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    parser.add_argument("--fee", type=int, default=997)
    args = parser.parse_args()
    if not __debug__ or not 1 <= args.fee <= MAX:
        parser.error("enable assertions and specify a positive uint256 fee")
    with chain.anvil() as node:
        exercise(node, args.package, args.fee)
