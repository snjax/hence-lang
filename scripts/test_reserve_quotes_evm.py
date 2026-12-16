"""Check ReserveQuotes against two ERC-20s and controlled STATICCALL replies on Cancun.

    python3 -B scripts/test_reserve_quotes_evm.py .work/ReserveQuotes
"""
from dataclasses import dataclass
import json

from allowance_fixture import ROOT, encode, standalone
from backend.generate import Image
from fixed_token_fixture import TokenChain, check_call
from run import MAX, execute, hexfile
from scenario import signature, word
from static_forward import create
from test_remote_quote_evm import quote


@dataclass(frozen=True)
class Reply:
    value: int
    size: int = 32
    ok: bool = True

    def data(self):
        return "0x" + word(self.value).ljust(2*self.size, "0")[:2*self.size]


def peer_code():
    """A 96-byte setter controls the first word, reply length and success independently."""
    image = Image()
    image.emit("""
        SIZE 96 EQ @set JUMPI
        0 SLOAD 0 STORE 1 SLOAD 0 2 SLOAD @success JUMPI REVERT
        success: DEST RETURN
        set: DEST 0 LOAD 0 SSTORE 32 LOAD 1 SSTORE 64 LOAD 2 SSTORE STOP
    """)
    return image.link()


def exercise(rpc, package, *, budgets=None):
    evm = TokenChain(rpc)
    user = rpc.call("eth_accounts")[1]
    abi = json.loads((package / "abi.json").read_bytes())
    ctor, = (e for e in abi if e["type"] == "constructor")
    assert ctor["stateMutability"] == "nonpayable"
    assert [p["type"] for p in ctor["inputs"]] == ["address", "address"]
    methods = [e for e in abi if e["type"] == "function"]
    assert len(abi) == 3 and {
        signature(e): (e["stateMutability"], [p["type"] for p in e["outputs"]]) for e in methods
    } == {f"sell{side}(uint256)": ("view", ["uint256"]) for side in "XY"}
    tags = [rpc.keccak(f"sell{side}(uint256)".encode())[:10] for side in "XY"]
    init, runtime = (hexfile(package / f"{k}.hex") for k in ("creation", "runtime"))

    def install(coins):
        return create(rpc, evm.deployer, runtime, init + bytes.fromhex(encode(coins)))

    def check(client, coins, replies, n, tail=""):
        for i, tag in enumerate(tags):
            x, y = replies[i], replies[1-i]
            # The first guard precedes both calls. The second guard can suppress
            # the second call, but even a known overflow must wait for both reads.
            reads = []
            result = None
            if n:
                reads.append((coins[i], x))
                if x.ok and x.size == 32 and x.value:
                    reads.append((coins[1-i], y))
                    if y.ok and y.size == 32:
                        result = quote("quoteIn", x.value, n, y.value, 997)
            output = "0x" if result is None else "0x" + word(result)
            calls = evm.send(user, client, tag + word(n) + tail, ok=result is not None, reply=output)
            assert len(calls) == len(reads), (tag, n, replies, calls)
            for child, (peer, reply) in zip(calls, reads):
                assert not check_call(child, "STATICCALL", client, peer, "0x70a08231"+word(client),
                                      reply.data(), ok=reply.ok)

    # Fund one reserve at a time and then change it without redeploying the client.
    def mint():
        receipt = rpc.send(dict(evm.base, data="0x"+hexfile(ROOT / "backend/token.creation.hex").hex()))
        assert receipt["status"] == "0x1"
        token = receipt["contractAddress"]
        assert rpc.call("eth_getCode", token, "latest") == "0x"+hexfile(ROOT / "backend/token.runtime.hex").hex()
        return token

    tokens = (mint(), mint())
    client = install(tokens)
    amounts = [0, 0]
    check(client, tokens, (Reply(0), Reply(0)), 1)
    for side, amount in [(0, 997), (1, 2), (1, 1_000_001), (0, 730)]:
        data = "0xa9059cbb"+encode((client, amount))
        assert rpc.send(dict(evm.base, to=tokens[side], data=data))["status"] == "0x1"
        amounts[side] += amount
        live = tuple(map(Reply, amounts))
        for n in (0, 1, 73, 10_001, MAX):
            check(client, tokens, live, n)
    check(client, tokens, live, 257, tail="ffaa")
    if budgets is not None:
        from test_fixed_funding import bound_transaction, check_trace
        assert set(budgets) == {signature(e) for e in methods}
        for i, tag in enumerate(tags):
            method = f"sell{'XY'[i]}(uint256)"
            bound = budgets[method]
            tx = bound_transaction(user, client, tag + word(257), bound)
            expected = quote("quoteIn", amounts[i], 257, amounts[1-i], 997)
            assert rpc.query(tx) == (True, "0x" + word(expected))
            assert check_trace(rpc, method, tx, bound, 2) == 0
            receipt = rpc.send(tx)
            assert receipt["status"] == "0x1" and receipt["logs"] == []
    for tag in tags:
        tx = dict(evm.base, to=client, data=tag+word(257))
        execute(rpc, dict(tx, value="0x1"), (False, "0x"))
        execute(rpc, dict(tx, data=tx["data"][:-2]), (False, "0x"))
    execute(rpc, dict(evm.base, to=client, data="0xffffffff"+word(257)), (False, "0x"))

    peers = tuple(create(rpc, evm.deployer, peer_code()) for _ in range(2))
    client = install(peers)

    def controlled(x, y, n):
        for peer, reply in zip(peers, (x, y)):
            data = "0x"+encode((reply.value, reply.size, int(reply.ok)))
            execute(rpc, dict(evm.base, to=peer, data=data), (True, "0x"))
        check(client, peers, (x, y), n)

    # Each case exercises the same reply in first and second position.
    for size in (0, 1, 31, 32, 33, 64, 257):
        for ok in (False, True):
            controlled(Reply(1 << 240, size, ok), Reply(4096), 3)
    for x, y, n in [
        (1, 1, 0), (0, 2, 1), (1 << 120, 1 << 120, 1 << 119),
        (1, MAX // 997, 1), (1, MAX // 997 + 1, 1),
        (1, 1, (MAX - 1000) // 997), (1, 1, MAX // 997), (1, 1, MAX // 997 + 1),
        ((MAX - 997) // 1000, 2, 1), ((MAX - 997) // 1000 + 1, 2, 1),
        (MAX // 1000, 2, 1), (MAX // 1000 + 1, 2, 1), (MAX, MAX, MAX),
    ]:
        controlled(Reply(x), Reply(y), n)

    # Two equal addresses still denote two distinct read steps.
    coins = (peers[0], peers[0])
    controlled(Reply(8191), Reply(1), 500)
    check(install(coins), coins, (Reply(8191), Reply(8191)), 500)
    print("ReserveQuotes passed on Cancun with two ERC-20s and controlled replies.")


if __name__ == "__main__":
    standalone(exercise, __doc__)
