"""Selector-specific post-price guards for direct Exchange trades."""
import sys
from itertools import product

from test_market_trade import live_market, market, ROOT

DEFAULT = ROOT / "examples/historical/ExchangeActions.hence"
CHANGES = {
    "ethInput": ("require tokens >= minTokens", "require tokens > minTokens"),
    "ethOutput": ("let refund =", "require sold < msg.value\n    let refund ="),
    "tokenInput": ("require eth >= minEth", "require eth > minEth"),
    "tokenOutput": ("require sold <= maxTokens", "require sold < maxTokens"),
}


def split_prices(source, transfer=True, receive=True):
    """Each method calls the same transition except for its own price bound."""
    for path, (before, after) in CHANGES.items():
        at = source.index("  transition " + path + "(")
        end = source.index("\n  }", at) + 4
        new_name = path + "Tight"
        copy = source[at:end].replace(before, after).replace(path + "(", new_name + "(")
        source = source[:at] + copy + "\n" + source[at:]
        # The recipient overload returns the result explicitly. Select
        # receive independently of the two named ethInput callers.
        first_arg = {"ethInput": "minTokens", "ethOutput": "tokens",
                     "tokenInput": "sold", "tokenOutput": "eth"}[path]
        old = ("return " if transfer else "    ") + path + "(" + first_arg + ","
        assert source.count(old) == 1 and after in copy
        source = source.replace(old, old.replace(path, new_name))
    return source.replace("    ethInput(1,", "    ethInputTight(1,") if receive else source


def exercise(code, *, transfer, receive):
    with live_market(code) as (v1, rpc, m):
        sender, recipient = m.users[:2]
        token, pool = m.t[0], m.p[0]
        eth, reserve = 5 * v1.ETH, 10 * v1.ETH

        def tx(target, method, args, value=0):
            return {"from": v1.address(sender), "to": v1.address(target),
                    "data": v1.calldata(m.s, method, args), "value": hex(value), "gas": hex(1_000_000)}

        for setup in (tx(m.f, "setup", [token]), tx(token, "approve", [pool, v1.MAX]),
                      tx(pool, "addLiquidity", [0, reserve, v1.FUTURE], eth)):
            assert rpc.send(setup)["status"] == "0x1", setup

        def check(name, args, value, expected):
            request = tx(pool, name, args, value)
            observed = rpc.query(request)
            assert observed == expected, (name, args, value, expected, observed)
            if expected == v1.REVERT:
                trace = rpc.call("debug_traceCall", request, "latest", {"tracer": "callTracer"})
                read, = list(v1.children(trace))
                assert read[:4] == ("STATICCALL", v1.address(pool), v1.address(token),
                                    v1.calldata(m.s, "balanceOf", [pool])), trace

        # At this reserve ratio one wei buys exactly one token unit, the
        # minimum in receive. Two wei buy more even with the trading fee.
        assert v1.quote(False, eth, reserve, 1) == 1
        check("receive", [], 1, v1.REVERT if receive else v1.OK)
        check("receive", [], 2, v1.OK)
        for ether, output, to, diff in product((True, False), (False, True), (True, False), (-1, 0, 1)):
            amount = v1.ETH
            source, target = (eth, reserve) if ether else (reserve, eth)
            price = v1.quote(output, source, target, amount)
            method = ("ethToToken" if ether else "tokenToEth") + ("Transfer" if to else "Swap") + (
                "Output" if output else "Input")
            bound = price + diff
            args = ([amount if output else bound] if ether else [amount, bound]) + [v1.FUTURE]
            if to:
                args.append(recipient)
            value = (bound if output else amount) if ether else 0
            allowed = (diff > 0 if output else diff < 0) or (diff == 0 and to != transfer)
            check(method, args, value, v1.result(price) if allowed else v1.REVERT)


def check_rules(plan, strict):
    """Require the expected mapping independently of the byte-level proof."""
    assert plan["receiveStrict"] == strict
    assert len(plan["direct"]) == 8
    assert all(r["strict"] == ((r["recipient"] is not None) == strict) for r in plan["direct"])


def check_plans(plans, *, anvil):
    for strict, plan in zip((True, False), plans, strict=True):
        check_rules(plan, strict)
        code, _, _ = market.link_runtime(plan)
        if anvil:
            exercise(code, transfer=strict, receive=strict)
    print("Market selector-based strict price checks passed on complementary source layouts")


if __name__ == "__main__":
    source = DEFAULT.read_text()
    sources = [split_prices(source, strict, strict) for strict in (True, False)]
    check_plans(market.trade_plans(sources), anvil="--anvil" in sys.argv)
