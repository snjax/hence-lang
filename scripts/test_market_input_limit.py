"""Compile the shared ETH input payout guard. Add --anvil for boundary
transactions and --model for the complete Market certificate and replay.
"""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

import market_fee
import verify_market as package
from test_hence_market import hence
from test_market_floor import FLAGS, SOURCE, original
from test_market_trade import live_market, market

NAME = "ExchangeActions.hence"
GUARD = b"require tokens >= minTokens"


def exercise(work):
    files = package.read(SOURCE, package.SOURCES)
    source = files[NAME]
    assert source.count(GUARD) == 1
    strict = source.replace(GUARD, b"require tokens > minTokens")
    base, edited = market.trade_plans([s.decode() for s in (source, strict)])
    code, labels, mode = market.link_runtime(base, fixed_seed=True)
    updated, moved, variant = market.link_runtime(edited, fixed_seed=True)
    assert code == original("runtime.hex") and (moved, variant) == (labels, mode)
    at = labels["eiPrice"]
    assert code[:at] == updated[:at] and code[at+14:] == updated[at+14:]
    assert updated[at:at+14] == bytes.fromhex("5b90811115603f57348161093656")
    # Partial replay still uses its selector-sensitive comparison block.
    assert market.link_runtime(edited)[0] != updated

    files[NAME] = strict.replace(b"minTokens", b"leastTokens")
    source_dir = work / "exchange"
    package.write(files, source_dir)
    wanted, local = market_fee.operands(files, model=True)
    assert wanted == (*local[:4], 1, 0, 0) and local[4:] == (0, 0, 0)
    files[NAME] = source.replace(GUARD, b"require tokens != minTokens")
    with TestCase().assertRaisesRegex(ValueError, "missing payout guard"):
        market_fee.operands(files, model=True)
    return (code, updated), source_dir


def boundary(code, strict):
    gas = []
    with live_market(code) as (v1, rpc, m):
        user, token, pool = m.users[0], m.t[0], m.p[0]

        def tx(target, name, args, value=0):
            return {"from": v1.address(user), "to": v1.address(target), "data": v1.calldata(m.s, name, args),
                    "value": hex(value), "gas": hex(1_000_000)}

        cash = 10**9
        for setup in (tx(m.f, "setup", [token]), tx(token, "approve", [pool, v1.MAX]),
                      tx(pool, "addLiquidity", [0, cash, v1.FUTURE], cash)):
            assert rpc.send(setup)["status"] == "0x1"
        for name, args in (("receive", []), ("ethToTokenSwapInput", [2, v1.FUTURE]),
                           ("ethToTokenTransferInput", [2, v1.FUTURE, m.users[1]])):
            limit = args[0] if args else 1
            for paid in (limit-1, limit, limit+1):
                with v1.isolated(rpc):
                    sold = paid + 1
                    assert v1.quote(False, cash, cash, sold) == paid
                    ok = paid > limit if strict else paid >= limit
                    request = tx(pool, name, args, sold)
                    expected = v1.result(paid) if args else v1.OK
                    assert rpc.query(request) == (expected if ok else v1.REVERT)
                    receipt = rpc.send(request)
                    assert int(receipt["status"], 16) == ok == bool(receipt["logs"])
                    assert int(rpc.call("eth_getBalance", v1.address(pool), "latest"), 16) == cash + (sold if ok else 0)
                    assert rpc.query(tx(token, "balanceOf", [pool])) == v1.result(cash - (paid if ok else 0))
                    trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
                    calls = [child[0] for child in v1.children(trace)]
                    assert calls == (["STATICCALL", "CALL"] if ok else ["STATICCALL"]), trace
                    gas.append(int(receipt["gasUsed"], 16))

        # The second pool's TransferInput rejects a tie after a successful
        # pull in the first pool. The transaction must roll back both pools.
        peer, other = m.p[1], m.t[1]
        for setup in (tx(m.f, "setup", [other]), tx(other, "approve", [peer, v1.MAX]),
                      tx(peer, "addLiquidity", [0, cash, v1.FUTURE], cash)):
            assert rpc.send(setup)["status"] == "0x1"
        for target, prefix in ((other, "tokenToToken"), (peer, "tokenToExchange")):
            for delivery, recipient in (("Swap", []), ("Transfer", [m.users[1]])):
                with v1.isolated(rpc):
                    request = tx(pool, prefix + delivery + "Input", [4, 2, 1, v1.FUTURE, *recipient, target])
                    assert rpc.query(request) == (v1.REVERT if strict else v1.result(2))
                    receipt = rpc.send(request)
                    assert int(receipt["status"], 16) == (not strict) == bool(receipt["logs"])
                    trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
                    calls = [(dst, err) for kind, _, dst, _, _, err, _ in v1.children(trace) if kind == "CALL"]
                    assert calls == [(v1.address(token), None), (v1.address(peer), "execution reverted" if strict else None),
                                     *([] if strict else [(v1.address(other), None)])]
                    sold = 0 if strict else 3
                    assert v1.balance(rpc, pool) == cash - sold
                    assert v1.balance(rpc, peer) == cash + sold
                    assert rpc.query(tx(token, "balanceOf", [pool])) == v1.result(cash + (0 if strict else 4))
                    assert rpc.query(tx(other, "balanceOf", [peer])) == v1.result(cash - (0 if strict else 2))
    return gas


def certify(work, source_dir, expected):
    source = (SOURCE / NAME).read_bytes()
    strict = source.replace(GUARD, b"require tokens > minTokens")
    files = package.read(source_dir, package.SOURCES)
    assert "ETH input payout  tokens > minTokens" in hence(work, "explain", source_dir, *FLAGS)
    assert "reference ExchangeActions.hence" in hence(work, "explain", source_dir, *FLAGS[:-2], reject=True)

    # Keep a strict receive but leave one named buyer inclusive.
    method = source[source.index(b"  transition ethInput("):source.index(b"  receive()")]
    mixed = strict.replace(b"  receive()", method.replace(b"ethInput(", b"inclusive(") + b"  receive()")
    mixed = mixed.replace(b"ethInput(minTokens, deadline, msg.sender)", b"inclusive(minTokens, deadline, msg.sender)")
    (source_dir / NAME).write_bytes(mixed)
    assert "Different Exchange model" in hence(work, "explain", source_dir, *FLAGS, reject=True)
    (source_dir / NAME).write_bytes(files[NAME])
    folder = work / "package"
    checked = None
    for action in ("build", "verify"):
        report = json.loads(hence(work, action, source_dir, folder, *FLAGS).splitlines()[-1])
        assert report["scope"] == "Market.ModelDelivery" and report["trust"]["policy"] == "native"
        assert report["ethInputPayout"] == ">"
        assert checked is None or checked == report
        checked = report
    assert tuple(package.images(package.read(folder, package.IMAGES)))[1] == expected
    for name in package.IMAGES:
        (folder / name).write_text("0x" + original(name).hex() + "\n")
    stale = hence(work, "verify", source_dir, folder, *FLAGS, reject=True)
    assert "type mismatch" in stale.lower(), stale


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anvil", action="store_true")
    parser.add_argument("--model", action="store_true")
    opts = parser.parse_args()
    with TemporaryDirectory() as tmp:
        (old, new), source_dir = exercise(Path(tmp))
        if opts.anvil:
            before, after = boundary(old, False), boundary(new, True)
            assert before[2::3] == after[2::3]
            assert after[::3] == [n+3 for n in before[::3]]
        if opts.model:
            certify(Path(tmp), source_dir, new)
    print("Verified shared ETH input payout guard")
