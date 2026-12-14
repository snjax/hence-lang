"""Shared real-address V1 and Liquidity histories for compiler comparisons."""

from run import MAX, chain
from v1 import ETH, SUPPLY, amount, trades, words


def history(h, addresses, lp, *, net_permille=997):
    pool = h.pool = addresses["pool"]
    a, b = addresses["assetA"], addresses["assetB"]
    owner, other = h.owner, h.other
    limits = {a: 0, b: 0}
    second = {a: 0, b: 0}
    x = y = supply = units = extra = 0
    gas, failures = {}, {}
    h.ids["decimals"] = h.rpc.keccak(b"decimals()")[:10]
    for asset in (a, b):
        h.views([(asset, "decimals", (), 18), (asset, "totalSupply", (), SUPPLY)])

    def state():
        checks = [(pool, "reservesA", (), x), (pool, "reservesB", (), y),
                  (pool, "totalShares", (), supply), (pool, "balanceOf", (owner,), supply-units),
                  (pool, "balanceOf", (other,), units)]
        for asset, funds in [(a, x+extra), (b, y)]:
            checks.extend([(asset, "balanceOf", (pool,), funds),
                           (asset, "balanceOf", (owner,), SUPPLY-funds-second[asset]),
                           (asset, "balanceOf", (other,), second[asset]),
                           (asset, "allowance", (owner, pool), limits[asset])])
        h.views(checks)

    def fail(case, name, *args, steps=()):
        rc, calls = h.call(pool, name, *args, success=False)
        h.nested(calls, steps)
        assert not rc["logs"]
        failures[case] = amount(rc)
        state()

    def change(case, name, n, dx, dy):
        nonlocal x, y, supply, units
        args = (dx, dy) if name == "seed" else (n, dx, dy)
        incoming = name != "remove"
        h.check_abi(name, *args, target=pool)
        rc, calls = h.call(pool, name, *args)
        h.nested(calls, [(a, incoming, dx, True), (b, incoming, dy, True)])
        parties = [h.owner, pool] if incoming else [pool, h.owner]
        event = {"seed": "Seed", "provide": "Provided", "remove": "Removed"}[name]
        assert chain.logs(rc) == [h.event(a, "Transfer", parties, dx), h.event(b, "Transfer", parties, dy),
                                  h.event(pool, event, [h.owner], *args)]
        if incoming:
            assert h.owner == owner
            limits[a] -= dx
            limits[b] -= dy
        elif h.owner == other:
            units -= n
            second[a] += dx
            second[b] += dy
        sign = 1 if incoming else -1
        x += sign*dx
        y += sign*dy
        supply += sign*n
        gas[case] = amount(rc)
        state()

    state()
    init_a, init_b = 20*ETH, 37*ETH
    fail("empty", "swapA", 1, 1)
    fail("zero", "seed", init_a, 0)
    if lp:
        fail("provide.empty", "provide", 1, 1, 1)
        fail("remove.empty", "remove", 1, 0, 0)
    h.approve(a, pool, SUPPLY)
    limits[a] = SUPPLY
    fail("secondPull", "seed", init_a, init_b,
         steps=[(a, True, init_a, True), (b, True, init_b, False)])
    h.approve(b, pool, SUPPLY)
    limits[b] = SUPPLY
    change("seed", "seed", init_a, init_a, init_b)
    fail("repeatSeed", "seed", 1, 1)

    # Donation changes custody but no quoted reserve or LP entitlement.
    rc, calls = h.call(a, "transfer", pool, 17, reply=words(1))
    assert not calls and chain.logs(rc) == [h.event(a, "Transfer", [owner, pool], 17)]
    extra = 17
    state()
    if lp:
        fail("provide.limit", "provide", 1, 1, 1)
        fail("provide.cap", "provide", 10**36-supply+1, MAX, MAX)
        fail("remove.limit", "remove", 1, 1, 2)
        fail("transfer.pool", "transfer", pool, 1)
        fail("transfer.excess", "transfer", owner, supply+1)
        change("provide", "provide", init_a, init_a, init_b)
        h.check_abi("transfer", other, init_a, target=pool)
        gas["transfer.self"] = h.send(owner, supply, pool)
        state()
        gas["transfer"] = h.send(other, init_a, pool)
        units = init_a
        state()
        with h.second():
            change("remove.other", "remove", init_a, init_a, init_b)
        # Mint rounds up to two B units and burning the same share returns one.
        change("provide.round", "provide", 1, 1, 2)
        change("remove.round", "remove", 1, 1, 1)

    fail("dust", "swapB", 1, 1)
    fail("noMinimum", "swapA", ETH, 0)
    fail("reserve", "buyB", y, MAX)
    for name, n, limit, dx, dy, forward, next_x, next_y in trades(x, y, net_permille=net_permille):
        paid, sent = (a, b) if forward else (b, a)
        h.check_abi(name, n, limit, target=pool)
        fail(name, name, n, limit + (1 if name.startswith("swap") else -1))
        rc, calls = h.call(pool, name, n, limit, reply=words(limit))
        h.nested(calls, [(paid, True, dx, True), (sent, False, dy, True)])
        assert chain.logs(rc) == [h.event(paid, "Transfer", [owner, pool], dx),
                                  h.event(sent, "Transfer", [pool, owner], dy),
                                  h.event(pool, "Swap", [owner, paid], dx, dy)]
        limits[paid] -= dx
        x, y = next_x, next_y
        gas[name] = amount(rc)
        state()

    for name, args, result in [("reservesA", (), x), ("reservesB", (), y),
                               ("totalShares", (), supply), ("balanceOf", (owner,), supply),
                               ("balanceOf", (other,), 0)]:
        h.check_abi(name, *args, target=pool)
        rc, calls = h.call(pool, name, *args, reply=words(result))
        assert not calls and not rc["logs"]
        gas[name if result else "balanceOf.other"] = amount(rc)
    state()
    if lp:
        change("remove.last", "remove", supply, x, y)
        change("reseed", "seed", 13, 13, 21)
    assert {sig.split("(")[0] for sig in h.selectors} <= {case.split(".")[0] for case in gas}
    return gas, failures
