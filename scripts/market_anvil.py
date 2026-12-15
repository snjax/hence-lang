"""Exercise entry checks for direct and routed swaps on two live V1 pools."""
from itertools import product

from test_market_routes import split_routes
from test_market_trade import ROOT, live_market, market
from test_market_trades import split_source


def exercise(code):
    with live_market(code) as (v1, rpc, m):
        sender, recipient = m.users[:2]
        pool, peer = m.p
        eth, reserve, amount = 5 * v1.ETH, 500 * v1.ETH, v1.ETH

        def tx(target, method, args, value=0):
            return {"from": v1.address(sender), "to": v1.address(target),
                    "data": v1.calldata(m.s, method, args), "value": hex(value), "gas": hex(1_000_000)}

        for token, exchange in zip(m.t, m.p, strict=True):
            for setup in (tx(m.f, "setup", [token]), tx(token, "approve", [exchange, v1.MAX]),
                          tx(exchange, "addLiquidity", [0, reserve, v1.FUTURE], eth)):
                assert rpc.send(setup)["status"] == "0x1", setup

        # No blocks are mined between these eth_calls. Both paths see exactly
        # the same block timestamp, reserves and allowances.
        now = int(rpc.call("eth_getBlockByNumber", "latest", False)["timestamp"], 16)

        def check(method, args, expected, value=0, *, lookup=False):
            request = tx(pool, method, args, value)
            observed = rpc.query(request)
            assert observed == expected, (method, args, value, observed, expected)
            if expected == v1.REVERT:
                # A later price or payment failure cannot stand in for an entry guard.
                trace = rpc.call("debug_traceCall", request, "latest", {"tracer": "callTracer"})
                # A registry route must make exactly the lookup before rejecting.
                calls = [("STATICCALL", v1.address(pool), v1.address(m.f),
                          v1.calldata(m.s, "getExchange", [m.t[1]]), 0, None, v1.result(peer)[1])] if lookup else []
                assert list(v1.children(trace)) == calls, (method, args, value, trace)
            return request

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

        # Only two methods gained a strict deadline. Bind both price limits
        # exactly, so each successful result depends on both pools.
        variants = product(("tokenToToken", "tokenToExchange"), ("Swap", "Transfer"), ("Input", "Output"))
        for prefix, op, side in variants:
            method = prefix + op + side
            strict = method in ("tokenToTokenSwapInput", "tokenToExchangeTransferOutput")
            lookup = prefix == "tokenToToken"
            target = m.t[1] if lookup else peer
            if side == "Input":
                bridge = v1.quote(False, reserve, eth, amount)
                price = v1.quote(False, eth, reserve, bridge)
            else:
                bridge = v1.quote(True, eth, reserve, amount)
                price = v1.quote(True, reserve, eth, bridge)
            for deadline in (now - 1, now, now + 1):
                args = [amount, price, bridge, deadline]
                args += [recipient, target] if op == "Transfer" else [target]
                allowed = deadline > now if strict else deadline >= now
                request = check(method, args, v1.result(price) if allowed else v1.REVERT, lookup=lookup)
                if allowed:
                    trace = rpc.call("debug_traceCall", request, "latest", {"tracer": "callTracer"})
                    bought = price if side == "Input" else amount
                    dst = recipient if op == "Transfer" else sender
                    data = v1.calldata(m.s, "ethToTokenTransfer" + side, [bought, deadline, dst])
                    reply = bought if side == "Input" else bridge
                    calls = [c for c in v1.children(trace) if c[0] == "CALL" and c[2] == v1.address(peer)]
                    assert calls == [("CALL", v1.address(pool), v1.address(peer), data, bridge, None,
                                      v1.result(reply)[1])], (method, args, trace)


def split_guards():
    source = (ROOT / "examples/historical/ExchangeActions.fem").read_text()
    plan, = market.trade_plans([split_routes(split_source(source))])
    code, _, _ = market.link_runtime(plan)
    exercise(code)
    print("V1 split direct guards and all eight routed methods passed on two Anvil pools")


if __name__ == "__main__":
    split_guards()
