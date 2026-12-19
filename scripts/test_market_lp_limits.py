"""Post-price LP guards with independent ABI and constant bounds on both outputs."""
from itertools import product
import sys
from unittest.mock import patch

from test_market_trade import ROOT, live_market, market

UNIT = 10**18


def lp_limits(source):
    """Constrain a second deposit and a withdrawal without changing the ABI."""
    for field, guard in [("minted", f"minted >= {UNIT} && amount <= {UNIT + 2}"),
                         ("tokens", "eth >= 256 && tokens < 258")]:
        begin = source.index(f"    let {field} = ")
        pos = source.index("require ", begin) + len("require ")
        source = source[:pos] + guard + " && " + source[pos:]
    return source


def equivalent_bounds():
    """Exercise opposite directions, distinct operands and the open endpoints of a word."""
    top = (1 << 256) - 1
    endpoints = [0, 1, 255, 256, top - 1, top]
    comparisons = [dict(bound=side, slot=1, argument=0, strict=strict, literal=n)
                   for side, strict, n in product(("min", "max"), (False, True), endpoints)]

    def accepts(tests, x):
        return all((x >= g["literal"] + g["strict"]) if g["bound"] == "min" else
                   (x <= g["literal"] - g["strict"]) for g in tests)

    for pair in product(comparisons, repeat=2):
        kept = list(market.tight_limits(pair))
        assert all(0 <= g["literal"] <= top for g in kept)
        assert all(accepts(pair, x) == accepts(kept, x) for x in endpoints + [2, 254, 257, top+1])
    dynamic = [dict(bound="min", argument=i, strict=s, slot=k)
               for i, s, k in product((0, 1), (False, True), (1, 2))]
    kept = list(market.tight_limits([*dynamic, *dynamic[::-1], comparisons[1]]))
    assert len(kept) == 5 and sum(g["strict"] for g in kept) == 4
    assert {g["argument"] for g in kept} == {0, 1} and {g["slot"] for g in kept} == {1, 2}


def live(code):
    with live_market(code) as (v1, rpc, m):
        sender, pool, token = m.users[0], m.p[0], m.t[0]

        def tx(target, name, args, value=0):
            return {"from": v1.address(sender), "to": v1.address(target), "value": hex(value),
                    "gas": hex(1_000_000), "data": v1.calldata(m.s, name, args)}

        # A one-to-one pool makes both redemption outputs equal to the
        # burned shares. A later deposit requires one additional token.
        seed = 5 * UNIT
        for req in (tx(m.f, "setup", [token]), tx(token, "approve", [pool, v1.MAX]),
                    tx(pool, "addLiquidity", [0, seed, v1.FUTURE], seed)):
            assert rpc.send(req)["status"] == "0x1", req

        def check(req, expected):
            observed = rpc.query(req)
            assert observed == expected, (req, expected, observed)
            if expected == v1.REVERT:
                trace = rpc.call("debug_traceCall", req, "latest", {"tracer": "callTracer"})
                read, = list(v1.children(trace))
                assert read[:4] == ("STATICCALL", v1.address(pool), v1.address(token),
                                    v1.calldata(m.s, "balanceOf", [pool])), trace

        # Run all calls from the same snapshot. A failed limit must stop
        # before the transferFrom, ETH payment or token transfer.
        for value in (UNIT - 1, UNIT, UNIT + 1, UNIT + 2):
            allowed = UNIT <= value <= UNIT + 1
            check(tx(pool, "addLiquidity", [1, seed, v1.FUTURE], value),
                  v1.result(value) if allowed else v1.REVERT)
        for amount in (255, 256, 257, 258):
            allowed = 256 <= amount < 258
            check(tx(pool, "removeLiquidity", [amount, 1, 1, v1.FUTURE]),
                  v1.result(amount, amount) if allowed else v1.REVERT)
        check(tx(pool, "addLiquidity", [UNIT + 1, seed, v1.FUTURE], UNIT), v1.REVERT)
        check(tx(pool, "addLiquidity", [1, UNIT, v1.FUTURE], UNIT), v1.REVERT)
        check(tx(pool, "removeLiquidity", [256, 257, 1, v1.FUTURE]), v1.REVERT)
        check(tx(pool, "removeLiquidity", [256, 1, 257, v1.FUTURE]), v1.REVERT)

        costs = [m.info["deployed"]["poolA"]["gas"]]
        for req in (tx(pool, "addLiquidity", [1, seed, v1.FUTURE], UNIT),
                    tx(pool, "removeLiquidity", [256, 1, 1, v1.FUTURE])):
            receipt = rpc.send(req)
            assert receipt["status"] == "0x1", receipt
            costs.append(int(receipt["gasUsed"], 16))
        return costs


def main():
    source = lp_limits((ROOT / "examples/historical/ExchangeActions.hence").read_text())
    equivalent_bounds()
    more = source.replace(f"minted >= {UNIT}",
                          f"minted > {UNIT - 1} && minted >= {UNIT - 1} && minted >= 0")
    more = more.replace("tokens < 258", "tokens <= 257 && tokens < 258 && tokens < 259")
    more = more.replace("amount <= maxTokens", "amount <= maxTokens && amount <= maxTokens")
    plan, redundant = market.trade_plans([source, more])
    assert isinstance(plan, dict), plan
    for key, expected in [
            ("issue", [(2, "min", False, UNIT), (1, "max", False, UNIT + 2)]),
            ("burn", [(1, "min", False, 256), (2, "max", True, 258)])]:
        tests = plan["liquidity"][key]["limits"]
        literal = [(g["slot"], g["bound"], g["strict"], g["literal"])
                   for g in tests if "literal" in g]
        assert literal == expected and len(tests) == 4, tests
    code, _, _ = market.link_runtime(plan)
    assert plan != redundant and market.link_runtime(redundant)[0] == code
    with patch.object(market, "tight_limits", lambda xs: xs):
        naive = market.link_runtime(redundant)[0]
    assert len(code) < len(naive), (len(code), len(naive))
    if "--anvil" in sys.argv:
        before, after = live(naive), live(code)
        assert all(x > y for x, y in zip(before, after, strict=True)), (before, after)
        print(f"LP redundant guards, runtime {len(naive)} -> {len(code)} bytes,"
              f" gas (deploy, add, remove) {before} -> {after}")
    print("LP deposit and redemption preserve both ABI and literal constraints")


if __name__ == "__main__":
    main()
