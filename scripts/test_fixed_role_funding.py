"""Replay both DistinctMarket swaps at the frame budgets in a generated RoleLink certificate.

    python3 -B scripts/test_fixed_role_funding.py PACKAGE RoleLink.lean

This checks the literal bytecode and runs it on Cancun. Lean verification is separate.
"""
import argparse
import json
from pathlib import Path

from allowance_fixture import ROOT, chain, hexfile, signature, word
from fixed_token_fixture import TRUE, check_call
from test_fixed_funding import bound_transaction, budgets, check_trace
from test_fixed_measured_swap import launch

METHODS = ("sellX(uint256,uint256)", "sellY(uint256,uint256)")


def schedule(package, source):
    abi = json.loads((package / "abi.json").read_text())
    assert {signature(row) for row in abi if row["type"] == "function"} == set(METHODS)
    boot, code = (list(hexfile(package / f"{part}.hex")) for part in ("creation", "runtime"))
    for name, part in (("tokenInit", "creation"), ("tokenBody", "runtime")):
        image = list(hexfile(ROOT / f"backend/token.{part}.hex"))
        assert f"def {name} : Bytes := {image}" in source, f"{part} token mismatch"
    assert source.count("def funded (") == 1
    assert "theorem schedule : funded Client.code Client.router Client.Safe" in source
    delivery = source.split("def Delivery : Prop :=")[1].split("#eval", 1)[0]
    assert f"Timed.Certified {boot} {code} pc _root_.ClientDSL.DistinctMarket.init " in delivery
    assert f"funded {code} rc ic" in delivery
    plan = budgets(source)
    assert plan.keys() == set(METHODS) and all(type(v) is int and v > 0 for v in plan.values())
    return plan


def exercise(rpc, package, plan):
    f, coins, pool, data, log = launch(rpc, package)
    read = data("balanceOf(address)", pool)

    def fund(coin, recipient, amount):
        assert not f.send(f.deployer, coin, data("transfer(address,uint256)", recipient, amount),
                          reply=TRUE, logs=[log(coin, "Transfer", f.deployer, recipient, amount)])

    reserves = [1000, 2000]
    for coin, reserve in zip(coins, reserves, strict=True):
        fund(coin, pool, reserve)

    # A fresh trader in each direction forces a new output balance. Keep the
    # input balance and allowance nonzero so neither earns a clearing refund.
    traders = rpc.call("eth_accounts")[1:3]
    for i, (method, payer, n) in enumerate(zip(METHODS, traders, [100, 140], strict=True)):
        src, dst = coins[i], coins[1-i]
        x, y = reserves[i], reserves[1-i]
        dy = 997*n*y // (1000*x + 997*n)
        assert dy > 0 and (x+n)*(y-dy) >= x*y
        fund(src, payer, n+1)
        assert not f.send(payer, src, data("approve(address,uint256)", pool, n+1), reply=TRUE,
                          logs=[log(src, "Approval", payer, pool, n+1)])

        def balances(a, b, incoming, outgoing):
            held = data("balanceOf(address)", payer)
            spent = data("allowance(address,address)", payer, pool)
            rpc.check([("eth_call", [{"to": coin, "data": query}, "latest"], "0x"+word(amount))
                       for coin, query, amount in [(src, read, a), (dst, read, b), (src, held, incoming),
                                                   (dst, held, outgoing), (src, spent, incoming)]], method)

        balances(x, y, n+1, 0)
        bound = plan[method]
        tx = bound_transaction(payer, pool, data(method, n, dy), bound)
        assert check_trace(rpc, method, tx, bound, 5) == 2
        receipt = rpc.send(tx)
        assert receipt["status"] == "0x1", receipt
        assert chain.logs(receipt) == [log(src, "Transfer", payer, pool, n),
                                       log(dst, "Transfer", pool, payer, dy)]
        frame = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        assert int(str(frame["gas"]), 0) == bound, method
        calls = check_call(frame, "CALL", payer, pool, tx["data"])
        expected = [
            ("STATICCALL", src, read, "0x"+word(x)),
            ("STATICCALL", dst, read, "0x"+word(y)),
            ("CALL", src, data("transferFrom(address,address,uint256)", payer, pool, n), TRUE),
            ("STATICCALL", src, read, "0x"+word(x+n)),
            ("CALL", dst, data("transfer(address,uint256)", payer, dy), TRUE),
        ]
        for call, (kind, coin, payload, reply) in zip(calls, expected, strict=True):
            assert not check_call(call, kind, pool, coin, payload, reply)
        balances(x+n, y-dy, 1, dy)
        reserves[i], reserves[1-i] = x+n, y-dy


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    parser.add_argument("certificate", type=Path)
    if not __debug__:
        parser.error("assertions must be enabled")
    args = parser.parse_args()
    plan = schedule(args.package, args.certificate.read_text())
    with chain.anvil() as rpc:
        exercise(rpc, args.package, plan)
