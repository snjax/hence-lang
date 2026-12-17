"""Post-price LP guards with independent ABI and constant bounds on both outputs."""
import sys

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


def main():
    source = lp_limits((ROOT / "examples/historical/ExchangeActions.fem").read_text())
    plan, = market.trade_plans([source])
    assert isinstance(plan, dict), plan
    for key, expected in [
            ("issue", [(2, "min", False, UNIT), (1, "max", False, UNIT + 2)]),
            ("burn", [(1, "min", False, 256), (2, "max", True, 258)])]:
        tests = plan["liquidity"][key]["limits"]
        literal = [(g["slot"], g["bound"], g["strict"], g["literal"])
                   for g in tests if "literal" in g]
        assert literal == expected and len(tests) == 4, tests
    code, _, _ = market.link_runtime(plan)
    if "--anvil" in sys.argv:
        live(code)
    print("LP deposit and redemption preserve both ABI and literal constraints")


if __name__ == "__main__":
    main()
