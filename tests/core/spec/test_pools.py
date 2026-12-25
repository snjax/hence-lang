#!/usr/bin/env python3
"""Run the specifications in examples/core on
random scenarios and compare their numbers with the historical arithmetic.
Usage: test_pools.py [STEPS] [SEED]"""
import random, sys
from collections import Counter
from compare_stable import CAP, PARTS, UNIT, kept, least, old_d, old_y, reached, settle
from simulate import Revert, Stuck, World, load

OWNER, ALICE, BOB, CAROL = 11, 12, 13, 14
MAX = 2**256 - 1


def answered(ends, least):
    """A method whose calls mostly revert was not compared with anything. A few calls can all be bad ones."""
    calls, done = Counter(), Counter()
    for (name, end, *_), n in ends.items():
        calls[name] += n
        done[name] += n if end == "succeeds" else 0
    bad = [f"{done[k]} of {n} calls of {k}" for k, n in calls.items() if n >= 20 and done[k] < least * n]
    assert not bad, f"too few succeed: {', '.join(bad)}"


def slice_(steps, rng):
    """examples/core/Exchange.hence against the exact formulas in compare_stable.py."""
    spec, coin = load("examples/core/Exchange.hence"), load("examples/fixed/Token.hence")
    ends = Counter()
    for _ in range(max(1, steps // 40)):
        w = World()
        coins = [w.deploy(coin, ALICE, 10**33 // u) for u in UNIT]
        a, rate, share = rng.choice([1, 100, 10**6]), rng.choice([0, 4 * 10**6, 10**10]), rng.choice([0, 5 * 10**9, 10**10])
        pool = w.deploy(spec, OWNER, *coins, a, rate, share)
        for c in coins:
            w.call(ALICE, c, "approve", pool, MAX)
        size = rng.choice([10**20, 10**29])
        w.call(ALICE, pool, "fund", *[int(size * (1 + rng.random())) // u for u in UNIT])
        for _ in range(40):
            i, j = rng.choice([(rng.randrange(3), rng.randrange(3)), tuple(rng.sample(range(3), 2))])
            x = [w.call(ALICE, pool, "balances", k) * UNIT[k] for k in range(3)]
            # The limit covers the reserve and the uncollected fees.
            fees = w.call(ALICE, pool, "admin_balances", i) * UNIT[i]
            room = (CAP - x[i] - fees) // UNIT[i]
            n = rng.choice([0, 1, int(x[i] // UNIT[i] * rng.random() ** 3), room, room + 1, CAP // UNIT[i]])
            z = [x[k] + (n * UNIT[k] if k == i else 0) for k in range(3)]
            want = None
            if i != j and z[i] + fees <= CAP:
                d = least(lambda t: reached(x, a, t), sum(x))
                y = least(lambda t: kept([t if k == j else z[k] for k in range(3)], a, d), x[j])
                want = settle(max(x[j] - y, 0), rate, share, j)
            limit = 0 if want is None else want[0] + rng.choice([0, 0, 1])
            broken = rng.random() < 0.1
            tokens = w.at[coins[j]].state
            mine, other = ("Account.balance", (pool,)), ("Account.balance", (BOB,))
            if broken:  # The pool cannot pay, so the second transfer fails. The supply stays.
                hidden = tokens[mine]
                tokens[mine], tokens[other] = 0, hidden
            old = [dict(c.state) for c in w.at.values()]
            try:
                got = w.call(ALICE, pool, "exchange", i, j, n, limit)
                assert want and got == want[0] >= limit
                assert w.call(ALICE, pool, "balances", j) * UNIT[j] == x[j] - (want[0] + want[1]) * UNIT[j]
                ends["succeeds"] += 1
            except Revert:
                assert broken or want is None or want[0] < limit, "a valid trade fails"
                assert old == [c.state for c in w.at.values()], "a failed trade leaves a trace"
                ends["second transfer fails" if broken and want and want[0] >= limit else "refused"] += 1
            if broken:
                tokens = w.at[coins[j]].state
                assert tokens[mine] == 0 and tokens[other] == hidden
                tokens[mine], tokens[other] = hidden, 0
    print("exchange:", dict(ends))
    return ends


def historical(x, supply, a, rate, share, name, args):
    """What the 2020 contract pays, mints or burns, or None if it reverts."""
    scale = lambda v: [n * u for n, u in zip(v, UNIT)]
    lp = rate * 3 // 8
    try:
        if name == "exchange":
            i, j, dx, _ = args
            z = scale(x)
            d = old_d(z, a)
            z[i] += dx * UNIT[i]
            gross = z[j] - old_y(z, j, a, d) - 1
            return None if gross < 0 else (gross - gross * rate // PARTS) // UNIT[j]
        if name == "remove_liquidity_one_coin":
            n, i, _ = args
            z = scale(x)
            d0 = old_d(z, a)
            d1 = d0 - n * d0 // supply
            y = old_y(z, i, a, d1)
            r = [z[k] - lp * ((z[k] * d1 // d0 - y) if k == i else (z[k] - z[k] * d1 // d0)) // PARTS for k in range(3)]
            return (r[i] - old_y(r, i, a, d1) - 1) // UNIT[i]
        amounts, limit = args[:3], args[3]
        sign = 1 if name == "add_liquidity" else -1
        new = [v + sign * n for v, n in zip(x, amounts)]
        d0 = old_d(scale(x), a) if supply else 0
        d1 = old_d(scale(new), a)
        if supply:
            fees = [lp * abs(d1 * v // d0 - w) // PARTS for v, w in zip(x, new)]
            d2 = old_d(scale([w - f for w, f in zip(new, fees)]), a)
        else:
            return d1
        if sign > 0:
            return supply * (d2 - d0) // d0 if d1 > d0 and d2 >= d0 else None
        burned = (d0 - d2) * supply // d0
        return burned + 1 if burned else None
    except ZeroDivisionError:
        return None


def three_pool(steps, rng):
    spec, lp, coin = load("examples/core/ThreePool.hence"), load("examples/core/CurveLP.hence"), load("examples/fixed/Token.hence")
    ends, gaps, refused, largest = Counter(), {}, Counter(), 0
    for round_ in range(max(1, steps // 40)):
        w = World()
        coins = [w.deploy(coin, OWNER, 10**33 // u) for u in UNIT]
        a, rate, share = rng.choice([1, 100, 2000]), rng.choice([0, 4 * 10**6, 10**8]), rng.choice([0, 5 * 10**9, 10**10])
        shares = w.deploy(lp, OWNER, 0, 0, 18, 0)
        pool = w.deploy(spec, OWNER, OWNER, *coins, shares, a, rate, share)
        w.call(OWNER, shares, "set_minter", pool)
        for user in (ALICE, BOB):
            for c, u in zip(coins, UNIT):
                w.call(OWNER, c, "transfer", user, 10**32 // u)
                w.call(user, c, "approve", pool, MAX)
        read = lambda: ([w.call(ALICE, pool, "balances", k) for k in range(3)], w.call(ALICE, shares, "totalSupply"))
        size = rng.choice([10**21, 10**26])
        plan = [("add_liquidity", [int(size * (1 + rng.random())) // u for u in UNIT] + [0])]
        for _ in range(40):
            x, supply = read()
            some = lambda k: rng.choice([0, 1, int(x[k] * rng.random() ** 3 / 2)])
            i, j = rng.sample(range(3), 2)
            held = w.call(ALICE, shares, "balanceOf", ALICE)
            name, args = plan.pop() if plan else rng.choice([
                ("exchange", [i, j, some(i), 0]), ("exchange", [i, j, some(i), 0]),
                ("add_liquidity", [some(k) for k in range(3)] + [0]),
                ("remove_liquidity", [int(held * rng.random() ** 2 / 2), 0, 0, 0]),
                ("remove_liquidity_imbalance", [some(k) // 3 for k in range(3)] + [MAX]),
                ("remove_liquidity_one_coin", [int(held * rng.random() ** 2 / 3), i, 0])])
            expected = historical(x, supply, a, rate, share, name, args) if name != "remove_liquidity" else "same"
            price = w.call(ALICE, pool, "get_virtual_price") if supply else 0
            before = [w.call(ALICE, c, "balanceOf", ALICE) for c in coins] + [held]
            try:
                w.call(ALICE, pool, name, *args)
            except Revert as e:
                ends[name, "fails", "old fails" if expected is None else "old succeeds" if expected != "same" else ""] += 1
                if expected not in (None, "same") and expected > 0:
                    refused[name, "no input" if args[2 if name == "exchange" else 0] == 0 else "with input"] += 1
                    largest = max(largest, expected)
                continue
            after = [w.call(ALICE, c, "balanceOf", ALICE) for c in coins] + [w.call(ALICE, shares, "balanceOf", ALICE)]
            y, supply2 = read()
            for k, c in enumerate(coins):
                own = w.call(ALICE, c, "balanceOf", pool)
                assert own == y[k] + w.call(ALICE, pool, "admin_balances", k), "the pool does not own its reserves"
            if supply and supply2:
                assert w.call(ALICE, pool, "get_virtual_price") >= price, f"{name} lowers the price of a share"
            got = {"exchange": lambda: after[args[1]] - before[args[1]], "remove_liquidity": lambda: "same",
                   "remove_liquidity_one_coin": lambda: after[args[1]] - before[args[1]]}.get(name, lambda: abs(after[3] - before[3]))()
            ends[name, "succeeds", "old fails" if expected is None else ""] += 1
            if expected not in (None, "same"):
                low, high = gaps.get(name, (0, 0))
                gaps[name] = (min(low, got - expected), max(high, got - expected))
        # Administration
        due = [w.call(ALICE, pool, "admin_balances", k) for k in range(3)]
        w.call(OWNER, pool, "withdraw_admin_fees")
        assert [w.call(ALICE, pool, "admin_balances", k) for k in range(3)] == [0, 0, 0]
        w.time += 86400
        target = min(10 * a, 10**6 - 1)
        w.call(OWNER, pool, "ramp_A", target, w.time + 2 * 86400)
        w.time += 86400
        assert w.call(ALICE, pool, "A") == a + (target - a) // 2
        try:
            w.call(ALICE, pool, "kill_me")
            raise AssertionError("anyone can stop the pool")
        except Revert:
            pass
        # Fill the pool up to its limit and stop it. Everybody can still leave.
        full = [CAP // u - v - w.call(ALICE, pool, "admin_balances", k) for k, (u, v) in enumerate(zip(UNIT, read()[0]))]
        w.call(ALICE, pool, "add_liquidity", *full, 0)
        for k in range(3):
            try:
                w.call(ALICE, pool, "add_liquidity", *[int(k == i) for i in range(3)], 0)
                raise AssertionError("the pool holds more than its limit")
            except Revert:
                pass
        w.call(OWNER, pool, "donate_admin_fees")  # Undo the admin share of the deposit fee.
        assert [v * u for v, u in zip(read()[0], UNIT)] == [CAP] * 3
        w.call(OWNER, pool, "kill_me")
        held = w.call(ALICE, shares, "balanceOf", ALICE)
        w.call(ALICE, shares, "transfer", BOB, rng.randrange(held))
        for user, everything in ((ALICE, False), (BOB, False), (ALICE, True), (BOB, True)):
            held = w.call(ALICE, shares, "balanceOf", user)
            w.call(user, pool, "remove_liquidity", held if everything else rng.randrange(held + 1), 0, 0, 0)
        assert read() == ([0, 0, 0], 0), "somebody could not leave"
    print("three pool")
    for key, n in sorted(ends.items()):
        print("  " + ", ".join(k for k in key if k) + f": {n}")
    print("  specification minus historical, smallest and largest:", gaps)
    print("  refused although the historical result is positive:", dict(refused), "largest:", largest)
    # Balances stay within a factor of about 100 here, see compare_stable.py for others.
    assert all(-10 <= low and high <= 10 for low, high in gaps.values()), "too far from the historical results"
    # The specification rounds down once more, so it can refuse a deposit that brought one unit of shares.
    assert largest <= 10, "the specification refuses what the historical pool allowed"
    answered(ends, .8)


def leave(steps, rng):
    """Extreme pools: one coin almost gone, the limit reached, the largest fees, holders of
    one unit of shares. A withdrawal must never fail for a reason of its own."""
    spec, lp, coin = load("examples/core/ThreePool.hence"), load("examples/core/CurveLP.hence"), load("examples/fixed/Token.hence")
    ends, thinnest, ratio = Counter(), CAP, 1
    for _ in range(max(1, steps // 20)):
        w = World()
        coins = [w.deploy(coin, OWNER, 10**36 // u) for u in UNIT]
        a, rate, share = rng.choice([1, 3, 100, 999999]), rng.choice([0, 4 * 10**6, 5 * 10**9]), rng.choice([0, 5 * 10**9, 10**10])
        shares = w.deploy(lp, OWNER, 0, 0, 18, 0)
        pool = w.deploy(spec, OWNER, OWNER, *coins, shares, a, rate, share)
        w.call(OWNER, shares, "set_minter", pool)
        users = [ALICE, BOB, CAROL]
        for user in users:
            for c, u in zip(coins, UNIT):
                w.call(OWNER, c, "transfer", user, 10**35 // u)
                w.call(user, c, "approve", pool, MAX)
        reserves = lambda: [w.call(ALICE, pool, "balances", k) for k in range(3)]
        shape = rng.choice([[1, 1, 1], [10**12, 1, 1], [10**18, 10**6, 10**6], [CAP, CAP // 10**12, 1], [10**24, 1, 10**12]])
        w.call(ALICE, pool, "add_liquidity", *shape, 0)
        for _ in range(12):
            # Push one coin up to the limit so that another one runs out.
            i, j = rng.sample(range(3), 2)
            x = reserves()
            room = CAP // UNIT[i] - x[i] - w.call(ALICE, pool, "admin_balances", i)
            n = min(room, rng.choice([0, 1, 2, room, room, room // 2, x[i], 10**6]))
            trader = rng.choice(users)
            before, owned = w.call(ALICE, coins[j], "balanceOf", trader), w.call(ALICE, coins[j], "balanceOf", pool)
            w.call(trader, pool, "exchange", i, j, n, 0)
            ends["trades"] += 1
            # Fees stay where they were as reserves, so whatever a trade paid out fits in again.
            paid = w.call(ALICE, coins[j], "balanceOf", trader) - before
            assert w.call(ALICE, coins[j], "balanceOf", pool) == owned - paid
            if rng.random() < 0.3:
                w.call(trader, pool, "exchange", j, i, paid, 0)
                ends["trades back"] += 1
            user, x = rng.choice(users), reserves()
            held = w.call(ALICE, shares, "balanceOf", user)
            supply = w.call(ALICE, shares, "totalSupply")
            name, args = rng.choice([
                ("add_liquidity", [rng.choice([0, 1, x[k] // 3]) for k in range(3)] + [0]),
                ("remove_liquidity_imbalance", [rng.choice([0, 1, x[k] // 4]) for k in range(3)] + [MAX]),
                ("remove_liquidity_one_coin", [min(held, rng.choice([0, 1, held // 2, held])), i, 0]),
                ("transfer", [rng.choice(users), rng.choice([1, held // 2, max(held - 1, 0)])]),
                ("remove_liquidity", [max(held - rng.choice([1, 2]), 0), 0, 0, 0])])
            if name == "transfer" and args[1] <= held:
                w.call(user, shares, name, *args)
            elif name == "remove_liquidity":
                w.call(user, pool, name, *args)
                ends["withdrawals of all coins"] += 1
            elif name == "remove_liquidity_one_coin" and args[0] < supply:
                w.call(user, pool, name, *args)
                ends["withdrawals of one coin"] += 1
            elif name in ("add_liquidity", "remove_liquidity_imbalance"):
                try:
                    w.call(user, pool, name, *args)
                    ends[name, "succeeds"] += 1
                except Revert as e:
                    ends[name, str(e).split(": ")[-1]] += 1
            z = [v * u for v, u in zip(reserves(), UNIT)]
            assert min(z) > 0, "a coin is gone while there are shares"
            assert w.call(ALICE, shares, "totalSupply") > 0, "the coins belong to nobody"
            thinnest, ratio = min(thinnest, min(z)), max(ratio, max(z) // min(z))
        if rng.random() < 0.5:
            w.call(OWNER, pool, "kill_me")
        order = users * 3
        rng.shuffle(order)
        for k, user in enumerate(order + users):
            held = w.call(ALICE, shares, "balanceOf", user)
            n = held if k >= len(order) else rng.choice([0, 1, held // 2, held - 1, rng.randrange(held + 1)])
            if w.call(ALICE, shares, "totalSupply") and 0 <= n <= held:
                w.call(user, pool, "remove_liquidity", n, 0, 0, 0)
                ends["withdrawals of all coins"] += 1
        assert reserves() == [0, 0, 0] and w.call(ALICE, shares, "totalSupply") == 0, "somebody could not leave"
        w.call(OWNER, pool, "withdraw_admin_fees")
        assert [w.call(ALICE, c, "balanceOf", pool) for c in coins] == [0, 0, 0], "tokens are left behind"
    print("extreme pools, smallest balance in 10^-18 dollars:", thinnest, "largest ratio:", ratio)
    for key, n in sorted(ends.items(), key=str):
        print("  " + (key if isinstance(key, str) else ", ".join(key)) + f": {n}")


def uniswap(steps, rng):
    base = "examples/core/uniswap/"
    market = load(base + "Exchange.hence")
    factory, coin = load(base + "Factory.hence"), load("examples/fixed/Token.hence")
    ends, gaps = Counter(), {}
    for _ in range(max(1, steps // 40)):
        w = World()
        w.plans["Exchange"] = market
        for user in (OWNER, ALICE, BOB):
            w.ether[user] = 10**27
        hub = w.deploy(factory, OWNER)
        coins = [w.deploy(coin, ALICE, 10**30) for _ in range(2)]
        pools = [w.call(ALICE, hub, "createExchange", c) for c in coins]
        assert [w.call(ALICE, hub, "getExchange", c) for c in coins] == pools
        assert [w.call(ALICE, hub, "getTokenWithId", k + 1) for k in range(2)] == coins
        try:
            w.call(BOB, hub, "createExchange", coins[0])
            raise AssertionError("two markets for one token")
        except Revert:
            pass
        far = w.time + 1000
        for c, p in zip(coins, pools):
            w.call(ALICE, c, "approve", p, MAX)
            w.call(ALICE, p, "addLiquidity", 0, rng.randrange(10**18, 10**24), far, value=rng.randrange(10**9, 10**24))
        def old_in(x, y, n): return n * 997 * y // (x * 1000 + n * 997)
        def old_out(x, y, n): return x * n * 1000 // ((y - n) * 997) + 1
        for _ in range(40):
            k = rng.randrange(2)
            p, c = pools[k], coins[k]
            x, y = w.ether[p], w.call(ALICE, c, "balanceOf", p)
            n = rng.choice([0, 1, 10**9, int(min(x, y) * rng.random() ** 3)])
            product, supply = x * y, w.call(ALICE, p, "totalSupply")
            name, args, value, old = rng.choice([
                ("ethToTokenSwapInput", [1, far], n, lambda: old_in(x, y, n)),
                ("ethToTokenSwapOutput", [n, far], 10**25, lambda: old_out(x, y, n)),
                ("tokenToEthSwapInput", [n, 1, far], 0, lambda: old_in(y, x, n)),
                ("tokenToEthSwapOutput", [n, MAX, far], 0, lambda: old_out(y, x, n)),
                ("tokenToTokenSwapInput", [n, 1, 1, far, coins[1 - k]], 0, lambda: None),
                ("tokenToTokenSwapOutput", [n, MAX, MAX, far, coins[1 - k]], 0, lambda: None),
                ("addLiquidity", [1, MAX, far], n, lambda: n * supply // x),
                ("removeLiquidity", [n, 1, 1, far], 0, lambda: None)])
            try:
                got = w.call(ALICE, p, name, *args, value=value)
            except Revert:
                ends[name, "fails"] += 1
                continue
            ends[name, "succeeds"] += 1
            after = w.ether[p] * w.call(ALICE, c, "balanceOf", p)
            supply2 = w.call(ALICE, p, "totalSupply")
            assert after * supply**2 >= product * supply2**2, f"{name} takes value from the shares"
            assert w.ether[hub] == 0 if hub in w.ether else True
            if old() is not None:
                low, high = gaps.get(name, (0, 0))
                gaps[name] = (min(low, got - old()), max(high, got - old()))
        w.call(BOB, pools[0], "receive", value=10**12) if w.ether[pools[0]] else None
    print("uniswap")
    for key, n in sorted(ends.items()):
        print("  " + ", ".join(key) + f": {n}")
    print("  specification minus historical, smallest and largest:", gaps)
    # The historical price is one too high when the quotient is exact.
    assert all(-1 <= low and high <= 0 for low, high in gaps.values()), "too far from the historical results"
    # A quarter of the numbers is zero, and others are more than the caller has.
    answered(ends, .25)


if __name__ == "__main__":
    steps = int(sys.argv[1]) if len(sys.argv) > 1 else 800
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    ends = slice_(steps, rng)
    assert min(ends[k] for k in ("succeeds", "refused", "second transfer fails")) > 0, "a case never happened"
    three_pool(steps, rng)
    leave(steps, rng)
    uniswap(steps, rng)
