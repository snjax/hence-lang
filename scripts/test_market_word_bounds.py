"""Replay strict and inclusive word bounds in distinct exchange entry phases."""
import sys

import market_replay as replay
import test_market_routes as routed
import test_market_trade_entry as direct
from test_market_trade import live_market


def bounded(source):
    for old, new in [
        ("sold > 0 && minEth > 0", "sold >= 5 && sold < 99 && minEth > 0"),
        ("deadline >= block.timestamp && eth > 0", "deadline >= block.timestamp && eth > 1 && maxTokens <= 2^128"),
        ("tokens > 0 && msg.value > 0", "tokens > 0 && msg.value >= 2 && msg.value < 2^80"),
        ("sold > 0 && minTokens > 0", "sold > 4 && minTokens > 0"),
        ("let target = findExchange(asset)", "require sold <= 99\n    let target = findExchange(asset)"),
    ]:
        assert old in source
        source = source.replace(old, new, 1)
    return source


def named_only(source):
    # Make the two named ETH inputs stricter than receive() without touching
    # the transition reached from empty calldata.
    start, end = source.index("  transition ethInput("), source.index("  receive()")
    receive = source[start:end].replace("ethInput(", "receiveInput(")
    return source[:start] + receive + source[start:].replace(
        "msg.value > 0 && minTokens > 0", "msg.value > 2 && minTokens > 0", 1).replace(
        "ethInput(1, block.timestamp", "receiveInput(1, block.timestamp", 1)


def live(code):
    with live_market(code) as (v1, rpc, m):
        def tx(target, name, args, value=0):
            return {"from": v1.address(m.users[0]), "to": v1.address(target),
                    "data": v1.calldata(m.s, name, args), "value": hex(value), "gas": hex(1_000_000)}

        cash, future = 10**9, v1.FUTURE
        for token, pool in zip(m.t, m.p, strict=True):
            for request in (tx(m.f, "setup", [token]), tx(token, "approve", [pool, v1.MAX]),
                            tx(pool, "addLiquidity", [0, cash, future], cash)):
                assert rpc.send(request)["status"] == "0x1", request

        def probe(name, args, expected=None, *, value=0, reads=()):
            request = tx(m.p[0], name, args, value)
            observed = rpc.query(request)
            want = v1.REVERT if expected is None else v1.result(expected)
            assert observed == want, (name, args, value, observed, want)
            if expected is None:
                trace = rpc.call("debug_traceCall", request, "latest", {"tracer": "callTracer"})
                assert [(k, dst, err) for k, _, dst, _, _, err, _ in v1.children(trace)] == [
                    ("STATICCALL", v1.address(a), None) for a in reads], trace

        def quote(n):
            return v1.quote(False, cash, cash, n)

        for n in (4, 5, 98, 99):
            probe("tokenToEthSwapInput", [n, 1, future], quote(n) if 5 <= n < 99 else None)
        for n in (4, 5, 99, 100):
            probe("tokenToTokenSwapInput", [n, 1, 1, future, m.t[1]], quote(quote(n)) if 5 <= n <= 99 else None,
                  reads=[m.f] if n < 5 else [])
        probe("tokenToEthSwapOutput", [1, 2**128, future])
        probe("tokenToEthSwapOutput", [2, 2**128, future], v1.quote(True, cash, cash, 2))
        probe("tokenToEthSwapOutput", [2, 2**128 + 1, future])
        probe("ethToTokenSwapOutput", [1, future], value=1)
        probe("ethToTokenSwapOutput", [1, future], 2, value=2)
        probe("ethToTokenSwapInput", [1, future], value=2)
        probe("ethToTokenSwapInput", [1, future], quote(3), value=3)
        assert rpc.query(tx(m.p[0], "receive", [], 2)) == v1.OK


def main():
    replay.lake_build.build(direct.MODULE, routed.routes.MODULE, replay.MODULE, replay.ROUTER, replay.BOOT)
    original = replay.DEFAULT.read_text()
    clean = named_only(bounded(original))
    source = clean.replace("sold >= 5 && sold < 99", "sold >= 5 && sold < 99 && sold > 0 && sold <= 99 && sold > 4")
    same = clean.replace("sold >= 5", "sold > 4").replace("sold < 99", "sold <= 98")
    raw = "sold > 0 && minEth > 0"
    base, plan, equivalent, wide, weak = replay.market.trade_plans([
        original, source, same,
        original.replace(raw, "sold >= 2^256 && minEth > 0"),
        original.replace(raw, "sold >= 0 && minEth > 0")])
    assert wide == "guard literal exceeds uint256", wide
    assert weak == "missing positive price amount in tokenToEthSwapInput", weak
    assert replay.market.link_runtime(base)[0].hex() == (replay.ROOT / "backend/market.runtime.hex").read_text().strip()
    code, at, mode = replay.market.link_runtime(plan)
    assert (code, at, mode) == replay.market.link_runtime(equivalent)
    direct.accepted(direct.certificate(source, plan, code, at))
    routed.accepted(routed.certificate(source, plan, code, at))

    # The source relation fixes the registry phase, even for a pure ABI check.
    crossed = source.replace("require sold <= 99\n    let target = findExchange(asset)",
                             "let target = findExchange(asset)\n    require sold <= 99")
    assert crossed != source
    routed.rejected(routed.certificate(crossed, plan, code, at), {"decoding", "routed"}, mismatch=True)

    # Regenerate every trace from bytes that differ only in one shared PUSH1.
    bad = bytearray(code)
    pc = code.index(bytes.fromhex("600560043510"), at["tokenInput"], at["acquireTI"])
    bad[pc+1] += 1
    routed.rejected(direct.certificate(source, plan, bytes(bad), at), {"trade4_checked", "trade5_checked"})
    if "--anvil" in sys.argv:
        live(code)
    print("Exchange word bounds and registry phases replayed, moved guard and mutated endpoint rejected")


if __name__ == "__main__":
    main()
