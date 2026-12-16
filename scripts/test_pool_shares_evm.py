"""Replay PoolShares on Cancun with two real ERC-20s and two LPs."""
import json

from allowance_fixture import encode, hexfile, signature, standalone, word
from backend.generate import SUPPLY
from fixed_token_fixture import TRUE, check_call
from run import MAX, execute
from test_fixed_measured_swap import launch
import test_liquidity_market_evm as market
from test_quoted_market_evm import payout

BALANCE = "balanceOf(address)"
VIEWS = {**market.VIEWS, "balanceOf": 1}
METHODS = {**market.METHODS, "balanceOf": 1}
PUBLIC = {**market.PUBLIC, "balanceOf": BALANCE}
PULL = "transferFrom(address,address,uint256)"
SEND = "transfer(address,uint256)"


def exercise(rpc, package, *, history_only=False, token_package=None):
    f, assets, pool, data, log = launch(
        rpc, package, deploy_gas=1_000_000, token_package=token_package)
    x, y = assets
    owner, alice, stranger = rpc.call("eth_accounts")[:3]
    if not history_only:
        abi = json.loads((package / "abi.json").read_bytes())
        ctor, = (e for e in abi if e["type"] == "constructor")
        assert ctor["stateMutability"] == "nonpayable" and [p["type"] for p in ctor["inputs"]] == ["address"]*2
        assert len(abi) == len(PUBLIC)+1 and {
            signature(e): (e["stateMutability"], [p["type"] for p in e["outputs"]])
            for e in abi if e["type"] == "function"
        } == {sig: ("view", ["uint256"]) if name in VIEWS else ("nonpayable", []) for name, sig in PUBLIC.items()}
        init = hexfile(package / "creation.hex")
        execute(rpc, dict(f.base, data="0x"+init.hex()+encode((x, x))), (False, "0x"))

    shares = {owner: 0, alice: 0}
    wallets = {u: dict.fromkeys(assets, SUPPLY if u == owner else 0) for u in (owner, alice, pool)}
    reserves = wallets[pool]
    limits = {u: dict.fromkeys(assets, 0) for u in shares}

    def state(label):
        reads = [(pool, data(PUBLIC["totalShares"]), sum(shares.values()))]
        reads.extend((pool, data(BALANCE, u), shares.get(u, 0)) for u in (*shares, stranger, pool, 0, 2**160-1))
        for a in assets:
            reads.append((a, data("totalSupply()"), SUPPLY))
            reads.extend((a, data(BALANCE, u), w[a]) for u, w in wallets.items())
            reads.extend((a, data("allowance(address,address)", u, pool), w[a]) for u, w in limits.items())
        rpc.check([("eth_call", [{"to": dst, "data": payload}, "latest"], "0x"+word(amount))
                   for dst, payload, amount in reads], label)

    def read_shares(u):
        assert not f.send(u, pool, data(PUBLIC["totalShares"]), reply="0x"+word(sum(shares.values())))
        assert not f.send(u, pool, data(BALANCE, u), reply="0x"+word(shares[u]))

    def approve(u, a, n):
        assert not f.send(u, a, data("approve(address,uint256)", pool, n), reply=TRUE,
                          logs=[log(a, "Approval", u, pool, n)])
        limits[u][a] = n

    def call(u, method, *args, moves=None, minted=0):
        """Signed reserve changes in execution order. Missing changes mean rollback."""
        logs = [log(a, "Transfer", u, pool, n) if n > 0 else log(a, "Transfer", pool, u, -n)
                for a, n in moves or ()]
        frames = f.send(u, pool, data(PUBLIC[method], *args), ok=moves is not None, logs=logs)
        writes = [c for c in frames if c["type"] == "CALL"]
        if moves is not None:
            for frame, (a, n) in zip(writes, moves, strict=True):
                payload = data(PULL, u, pool, n) if n > 0 else data(SEND, u, -n)
                assert not check_call(frame, "CALL", pool, a, payload, TRUE)
                limits[u][a] -= max(0, n)
                wallets[u][a] -= n
                reserves[a] += n
            shares[u] += minted
        state((method, args))
        return writes

    def trade(u, direction, a, b, n):
        product = reserves[a]*reserves[b]
        out = payout(reserves[a], reserves[b], n, 997)
        assert 0 < out < reserves[b]
        reads = f.send(u, pool, data(PUBLIC["quote"+direction], n), reply="0x"+word(out))
        for frame, asset in zip(reads, (a, b), strict=True):
            assert not check_call(frame, "STATICCALL", pool, asset, data(BALANCE, pool), "0x"+word(reserves[asset]))
        # The min-out check occurs after the debit. It must undo the allowance too.
        pull, = call(u, "sell"+direction, n, out+1)
        assert not check_call(pull, "CALL", pool, a, data(PULL, u, pool, n), TRUE)
        call(u, "sell"+direction, n, out, moves=[(a, n), (b, -out)])
        assert reserves[a]*reserves[b] >= product

    def amounts(n, *, deposit=False):
        supply = sum(shares.values())
        return tuple((n*reserves[a] + (supply-1 if deposit else 0)) // supply for a in assets)

    state("created")
    for a in assets:
        assert not f.send(owner, a, data(SEND, alice, 100_000), reply=TRUE,
                          logs=[log(a, "Transfer", owner, alice, 100_000)])
        wallets[owner][a] -= 100_000
        wallets[alice][a] += 100_000
        approve(owner, a, 400_000)
    approve(alice, x, 100_000)
    ax, ay = 100_003, 173_999
    call(owner, "addLiquidity", 1, MAX, MAX)
    call(owner, "removeLiquidity", 1, 0, 0)
    call(owner, "seed", 0, ay)
    call(owner, "seed", ax, 0)
    call(owner, "seed", ax, ay, moves=[(x, ax), (y, ay)], minted=ax)
    call(owner, "seed", ax, ay)
    read_shares(owner)
    for bad in (data(BALANCE), data(BALANCE, 2**160 + int(owner, 16)), data("balanceOf(uint256)", owner)):
        assert rpc.query(dict(f.base, to=pool, data=bad)) == (False, "0x")
    trade(owner, "X", x, y, 9_007)

    minted = 11_359
    dx, dy = amounts(minted, deposit=True)
    assert amounts(minted) == (dx-1, dy-1)
    call(alice, "addLiquidity", 0, MAX, MAX)
    call(alice, "addLiquidity", minted, dx-1, dy)
    call(alice, "addLiquidity", minted, dx, dy-1)
    first, second = call(alice, "addLiquidity", minted, dx, dy)
    assert not check_call(first, "CALL", pool, x, data(PULL, alice, pool, dx), TRUE)
    # Token.lean has no typed errors. The nested call must still revert.
    error = "0x" if token_package is not None else data(
        "ERC20InsufficientAllowance(address,uint256,uint256)", pool, 0, dy)
    assert not check_call(second, "CALL", pool, y, data(PULL, alice, pool, dy), error, False)
    approve(alice, y, 100_000)
    for n in (minted, 23):  # The second deposit must accumulate, not overwrite.
        dx, dy = amounts(n, deposit=True)
        call(alice, "addLiquidity", n, dx, dy, moves=[(x, dx), (y, dy)], minted=n)
    read_shares(alice)
    trade(alice, "Y", y, x, 31_003)

    burned = 2_015
    dx, dy = amounts(burned)
    assert amounts(burned, deposit=True) == (dx+1, dy+1)
    assert amounts(1)[0] == 0
    call(alice, "removeLiquidity", 0, 0, 0)
    call(alice, "removeLiquidity", 1, 0, 0)
    assert not call(stranger, "removeLiquidity", burned, 0, 0)
    assert not call(alice, "removeLiquidity", shares[alice]+1, 0, 0)
    call(alice, "removeLiquidity", burned, dx+1, dy)
    call(alice, "removeLiquidity", burned, dx, dy+1)
    for u, n in ((alice, burned), (alice, shares[alice]-burned), (owner, ax)):
        dx, dy = amounts(n)
        call(u, "removeLiquidity", n, dx, dy, moves=[(x, -dx), (y, -dy)], minted=-n)
    assert shares[owner] == shares[alice] == reserves[x] == reserves[y] == 0
    call(owner, "quoteX", 1)
    call(alice, "seed", 37, 41, moves=[(x, 37), (y, 41)], minted=37)
    assert not call(owner, "removeLiquidity", 1, 0, 0)
    if not history_only:
        print("PoolShares Cancun OK, two LPs, both trades, rounding, rollback, full exit and reseed")


if __name__ == "__main__":
    standalone(exercise, __doc__)
