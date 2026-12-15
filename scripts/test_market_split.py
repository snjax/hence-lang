"""Exercise different pre-reserve guards for swaps and transfers on one live V1 pool."""
from test_market_trade import ROOT, live_market, market
from test_market_trades import permuted


def split_source(source):
    # The inlined ETH transfer can drop its minimum without changing swap or receive.
    source = permuted(source)
    minimum = "minTokens > 0 && deadline >="
    call = "return tokenInput(sold, minEth, deadline, recipient)"
    assert source.count(minimum) == source.count(call) == 1
    return source.replace(minimum, "deadline >=").replace(
        call, f"require deadline > block.timestamp\n    {call}")


def exercise(code):
    with live_market(code) as (v1, rpc, m):
        sender, recipient = m.users[:2]
        pool, token = m.p[0], m.t[0]
        eth, reserve, amount = 5 * v1.ETH, 500 * v1.ETH, v1.ETH

        def tx(target, method, args, value=0):
            return {"from": v1.address(sender), "to": v1.address(target),
                    "data": v1.calldata(m.s, method, args), "value": hex(value), "gas": hex(1_000_000)}

        for setup in (tx(m.f, "setup", [token]), tx(token, "approve", [pool, v1.MAX]),
                      tx(pool, "addLiquidity", [0, reserve, v1.FUTURE], eth)):
            assert rpc.send(setup)["status"] == "0x1", setup

        # No blocks are mined between these eth_calls. Both paths see exactly
        # the same block timestamp, reserves and allowances.
        now = int(rpc.call("eth_getBlockByNumber", "latest", False)["timestamp"], 16)

        def check(method, args, expected, value=0):
            request = tx(pool, method, args, value)
            observed = rpc.query(request)
            assert observed == expected, (method, args, value, observed, expected)
            if expected == v1.REVERT:
                # A later price or payment failure cannot stand in for an entry guard.
                trace = rpc.call("debug_traceCall", request, "latest", {"tracer": "callTracer"})
                assert not trace.get("calls"), (method, args, value, trace)

        paid = v1.result(v1.quote(False, reserve, eth, amount))
        for deadline in (now - 1, now, now + 1):
            args = [amount, 1, deadline]
            check("tokenToEthSwapInput", args, paid if deadline >= now else v1.REVERT)
            check("tokenToEthTransferInput", args + [recipient], paid if deadline > now else v1.REVERT)

        bought = v1.result(v1.quote(False, eth, reserve, amount))
        for minimum in (0, 1):
            for value in (0, amount):
                check("ethToTokenSwapInput", [minimum, now], bought if value and minimum else v1.REVERT, value)
                check("ethToTokenTransferInput", [minimum, now, recipient], bought if value else v1.REVERT, value)
        check("receive", [], v1.REVERT)
        check("receive", [], v1.OK, amount)


def split_guards():
    source = (ROOT / "examples/historical/ExchangeActions.fem").read_text()
    plan, = market.trade_plans([split_source(source)])
    code, _, _ = market.link_runtime(plan)
    exercise(code)
    print("V1 split swap/transfer guards passed deadline, minimum and value boundaries on Anvil")


if __name__ == "__main__":
    split_guards()
