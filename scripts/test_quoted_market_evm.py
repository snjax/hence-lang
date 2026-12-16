"""Exercise a combined quote and exchange package on a private Cancun Anvil.

    python3 -B scripts/test_quoted_market_evm.py .work/QuotedMarket [--fee 997]
"""
import argparse
import json
from pathlib import Path

from allowance_fixture import chain, encode, hexfile, signature, word
from backend.generate import Image
from fixed_token_fixture import TRUE, check_call
from run import MAX, execute
from static_forward import create
from test_fixed_measured_swap import launch


def payout(x, y, n, fee):
    """Solve the capped product constraint directly, after checking the word bounds."""
    net = n * fee
    if not x or max(net * y, 1000*x + net) > MAX:
        return None
    lo, hi = 0, y+1
    while hi-lo > 1:
        mid = (lo+hi)//2
        if (1000*x + net)*(y-mid) >= 1000*x*y:
            lo = mid
        else:
            hi = mid
    return lo


def partial_asset(views, sells):
    """The two test assets credit half the input and debit the whole payout.

    While the balances are changing, each asset attempts all four methods.
    Their success bits are ignored by the asset and checked in the trace.
    """
    code = Image()
    code.emit("""
        SIZE 32 EQ @set JUMPI
        SIZE 36 EQ @read JUMPI
        SIZE 100 EQ @credit JUMPI
        36 LOAD 0 SLOAD SUB @save JUMP
        credit: DEST 2 68 LOAD DIV 0 SLOAD ADD
        save: DEST 0 SSTORE 3000 32 STORE 0 64 STORE
    """)
    for view in views:
        code.emit(f"{view} 0 STORE 0 0 36 28 CALLER 100000 STATICCALL POP")
    for sell in sells:
        code.emit(f"{sell} 0 STORE 0 0 68 28 0 CALLER 100000 CALL POP")
    code.emit("""
        1 0 STORE 32 0 RETURN
        set: DEST 0 LOAD 0 SSTORE STOP
        read: DEST 0 SLOAD 0 STORE 32 0 RETURN
    """)
    return code.link()


def exercise(rpc, package, fee=997):
    assert 1 <= fee <= 1000
    abi = json.loads((package / "abi.json").read_bytes())
    ctor, = (e for e in abi if e["type"] == "constructor")
    assert ctor["stateMutability"] == "nonpayable"
    assert [p["type"] for p in ctor["inputs"]] == ["address", "address"]
    public = {f"quote{k}(uint256)": ("view", ["uint256"]) for k in "XY"}
    public.update({f"sell{k}(uint256,uint256)": ("nonpayable", []) for k in "XY"})
    assert len(abi) == 5 and {
        signature(e): (e["stateMutability"], [p["type"] for p in e["outputs"]])
        for e in abi if e["type"] == "function"
    } == public
    f, coins, pool, data, log = launch(rpc, package)
    owner = f.deployer
    views = [data(f"quote{k}(uint256)") for k in "XY"]
    sells = [data(f"sell{k}(uint256,uint256)") for k in "XY"]
    init, runtime = (hexfile(package / f"{k}.hex") for k in ("creation", "runtime"))
    execute(rpc, dict(f.base, data="0x"+init.hex()+word(coins[0])*2), (False, "0x"))
    for payload in [*(t+word(23) for t in views), *(t+encode((23, 0)) for t in sells)]:
        assert not f.send(owner, pool, payload[:-2], ok=False)
        execute(rpc, dict(f.base, to=pool, data=payload, value="0x1"), (False, "0x"))
    for payload in (data("price(uint256,uint256,uint256)", 1, 2, 3),
                    data("exchange(address,address,uint256,uint256)", *coins, 1, 0)):
        assert not f.send(owner, pool, payload, ok=False)

    def reads(frames, client, assets, balances, side):
        for call, index in zip(frames, (side, 1-side) if balances[side] else (side,), strict=True):
            assert not check_call(call, "STATICCALL", client, assets[index],
                                  data("balanceOf(address)", client), "0x"+word(balances[index]))

    def quote(client, assets, balances, i, n, tail=""):
        result = payout(balances[i], balances[1-i], n, fee)
        frames = f.send(owner, client, views[i]+word(n)+tail, ok=result is not None,
                        reply="0x" if result is None else "0x"+word(result))
        reads(frames, client, assets, balances, i)
        return result

    reserves, limits = [0, 0], [40_000, 40_000]
    assert quote(pool, coins, reserves, 0, 3) is None
    for i, amount in enumerate((100_000, 130_000)):
        asset = coins[i]
        assert not f.send(owner, asset, data("transfer(address,uint256)", pool, amount), reply=TRUE,
                          logs=[log(asset, "Transfer", owner, pool, amount)])
        assert not f.send(owner, asset, data("approve(address,uint256)", pool, limits[i]), reply=TRUE,
                          logs=[log(asset, "Approval", owner, pool, limits[i])])
        reserves[i] = amount
        assert quote(pool, coins, reserves, 0, 0) == 0
        if not i:
            assert quote(pool, coins, reserves, 0, 17) == 0

    def trade(i, n, extra=0):
        j = 1-i
        x, y = reserves[i], reserves[j]
        src, dst = coins[i], coins[j]
        dy = quote(pool, coins, reserves, i, n, "ffaa")
        minimum = dy+extra
        allowed = n <= limits[i]
        ok = allowed and dy > 0 and minimum <= dy
        logs = [log(src, "Transfer", owner, pool, n), log(dst, "Transfer", pool, owner, dy)]
        calls = f.send(owner, pool, sells[i]+encode((n, minimum)), ok=ok, logs=logs if ok else [])
        reads(calls[:2], pool, coins, reserves, i)
        assert len(calls) == (3 if not allowed else 5 if ok else 4)
        error = data("ERC20InsufficientAllowance(address,uint256,uint256)", pool, limits[i], n)
        assert not check_call(calls[2], "CALL", pool, src,
                              data("transferFrom(address,address,uint256)", owner, pool, n),
                              TRUE if allowed else error, allowed)
        if allowed:
            assert not check_call(calls[3], "STATICCALL", pool, src,
                                  data("balanceOf(address)", pool), "0x"+word(x+n))
        if ok:
            assert not check_call(calls[4], "CALL", pool, dst, data("transfer(address,uint256)", owner, dy), TRUE)
            reserves[i], reserves[j] = x+n, y-dy
            limits[i] -= n
            assert reserves[i]*reserves[j] >= x*y
        rpc.check([("eth_call", [{"to": a, "data": query}, "latest"], "0x"+word(value))
                   for k, a in enumerate(coins) for query, value in (
                       (data("balanceOf(address)", pool), reserves[k]),
                       (data("allowance(address,address)", owner, pool), limits[k]))], "post-trade token state")
        return ok

    for i in range(2):
        assert not trade(i, 0)
        assert not trade(i, 10_000, 1)
        assert trade(i, 10_000)
        assert not trade(i, limits[i]+1)
        assert trade(i, limits[i])

    # Stage a reverted trade and a committed trade in a single transaction.
    # The same caller must be able to read again after both outcomes.
    code = partial_asset(views, sells)
    peers = [create(rpc, owner, code) for _ in range(2)]
    probe = create(rpc, owner, runtime, init+bytes.fromhex(encode(peers)))

    def setup(x, y, n):
        for peer, balance in zip(peers, (x, y), strict=True):
            assert not f.send(owner, peer, "0x"+word(balance))
        quote(probe, peers, [x, y], 0, n)

    for limit in ((MAX//1000 + 1, 1, 0), ((MAX-fee)//1000, 1, 1), ((MAX-fee)//1000 + 1, 1, 1),
                  (1, 2, MAX//(2*fee)), (1, 2, MAX//(2*fee)+1), (1, 1, MAX)):
        setup(*limit)

    x, y, n = 100_000, 150_000, 8000
    setup(x, y, n)

    def settlement(side, initial):
        x, y = initial[side], initial[1-side]
        assets = peers[side], peers[1-side]
        received = n//2
        dy = payout(x, y, received, fee)
        assert 0 < dy < payout(x, y, n, fee)
        relay = Image()
        for extra in (1, 0):
            relay.emit(f"{sells[side]} 0 STORE {n} 32 STORE {dy+extra} 64 STORE 0 0 68 28 0 {probe} GAS CALL POP")
            for view in views:
                relay.emit(f"{view} 0 STORE 0 0 36 28 {probe} GAS STATICCALL POP")
        relay.emit("STOP")
        router = create(rpc, owner, relay.link())
        calls = f.send(owner, router, "0x")
        assert len(calls) == 6
        attempted = [(t+word(3000), "STATICCALL") for t in views] + [(t+encode((3000, 0)), "CALL") for t in sells]
        for start, extra in ((0, 1), (3, 0)):
            frames = check_call(calls[start], "CALL", router, probe, sells[side]+encode((n, dy+extra)), ok=not extra)
            assert len(frames) == 5-extra
            reads(frames[:2], probe, peers, initial, side)
            assert not check_call(frames[3], "STATICCALL", probe, peers[side],
                                  data("balanceOf(address)", probe), "0x"+word(x+received))
            payments = [data("transferFrom(address,address,uint256)", router, probe, n),
                        data("transfer(address,uint256)", router, dy)]
            for k, frame in enumerate(frames[2::2]):
                nested = check_call(frame, "CALL", probe, assets[k], payments[k], TRUE)
                for child, (payload, kind) in zip(nested, attempted, strict=True):
                    assert not check_call(child, kind, assets[k], probe, payload, ok=False)
            balances = initial.copy()
            if not extra:
                balances[side], balances[1-side] = x+received, y-dy
            for i, view in enumerate(views):
                result = payout(balances[i], balances[1-i], n, fee)
                child = check_call(calls[start+1+i], "STATICCALL", router, probe, view+word(n), "0x"+word(result))
                reads(child, probe, peers, balances, i)
        return balances

    balances = settlement(0, [x, y])
    settlement(1, balances)
    print(f"QuotedMarket Cancun OK, {fee}/1000, ERC-20 trades, partial credit, 24 blocked callbacks, 8 unlocked views")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    parser.add_argument("--fee", type=int, default=997)
    if not __debug__:
        parser.error("assertions are required")
    args = parser.parse_args()
    with chain.anvil() as rpc:
        exercise(rpc, args.package, args.fee)
