"""Run all seven conditional SharePool frame budgets on Cancun.

    python3 -B scripts/test_share_pool_funding.py .work/fundedShare57

This exercises the generated schedule. Lean replay is a separate check.
"""
from allowance_fixture import ROOT, chain, hexfile, standalone, word
from fixed_token_fixture import TRUE, check_call
from test_fixed_funding import bound_transaction, budgets, check_trace
from test_fixed_measured_swap import launch
from test_pool_shares_evm import BALANCE, PUBLIC, PULL, SEND
from test_quoted_market_evm import payout
from test_share_pool_evm import APPROVE, check_abi


def schedule(package, source):
    check_abi(package)
    for part, client, peer in (("creation", "clientBoot", "tokenInit"),
                               ("runtime", "clientRuntime", "tokenBody")):
        for name, path in ((client, package / f"{part}.hex"), (peer, ROOT / f"backend/token.{part}.hex")):
            assert f"def {name} : Bytes := {list(hexfile(path))}" in source, f"{name} mismatch"
    assert source.count("def funded (") == 1
    assert "theorem schedule : funded FixedRequest.code FixedRequest.router FixedRequest.Safe" in source
    delivery = source.split("def RoleDelivery : Prop :=", 1)[1].split("#eval", 1)[0]
    assert "Batch.PairCertificate clientBoot clientRuntime" in delivery
    assert "funded clientRuntime router FixedRequest.condition" in delivery
    plan = budgets(source)
    names = ("quoteX", "quoteY", "seed", "addLiquidity", "removeLiquidity", "sellX", "sellY")
    assert set(plan) == {PUBLIC[n] for n in names}
    assert all(type(n) is int and n > 0 for n in plan.values())
    return plan


def exercise(rpc, folder):
    package = folder / "package"
    plan = schedule(package, (folder / "RoleLink.lean").read_text())
    f, coins, pool, data, log = launch(rpc, package, deploy_gas=1_000_000)
    owner, lp, trader_x, trader_y = rpc.call("eth_accounts")[:4]
    reserves = dict.fromkeys(coins, 0)
    shares = {owner: 0, lp: 0}
    read = data(BALANCE, pool)

    def prepare(payer, coin, n):
        if payer != owner:
            assert not f.send(owner, coin, data(SEND, payer, n), reply=TRUE,
                              logs=[log(coin, "Transfer", owner, payer, n)])
        assert not f.send(payer, coin, data(APPROVE, pool, n+1), reply=TRUE,
                          logs=[log(coin, "Approval", payer, pool, n+1)])

    def balance(coin, n):
        return "STATICCALL", coin, read, "0x"+word(n)

    def call(payer, name, args, moves, *, quote=None, minted=0):
        # Signed reserve deltas in execution order. Sales re-read the input
        # after collection. A quote has the same two opening reads as a sale.
        sig = PUBLIC[name]
        bound = plan.pop(sig)
        tx = bound_transaction(payer, pool, data(sig, *args), bound)
        children = [] if name == "seed" else [balance(c, reserves[c]) for c, _ in moves]
        logs = []
        if quote is None:
            for c, n in moves:
                payload = data(PULL, payer, pool, n) if n > 0 else data(SEND, payer, -n)
                children.append(("CALL", c, payload, TRUE))
                src, dst = (payer, pool) if n > 0 else (pool, payer)
                logs.append(log(c, "Transfer", src, dst, abs(n)))
                reserves[c] += n
                if name.startswith("sell") and n > 0:
                    children.append(balance(c, reserves[c]))
            if minted:
                shares[payer] += minted
        assert check_trace(rpc, sig, tx, bound, len(children)) == len(logs)
        receipt = rpc.send(tx)
        assert receipt["status"] == "0x1" and chain.logs(receipt) == logs, receipt
        frame = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        assert int(str(frame["gas"]), 0) == bound, sig
        reply = "0x" if quote is None else "0x"+word(quote)
        calls = check_call(frame, "CALL", payer, pool, tx["data"], reply)
        for child, (kind, coin, payload, answer) in zip(calls, children, strict=True):
            assert not check_call(child, kind, pool, coin, payload, answer)
        state = [(c, read, n) for c, n in reserves.items()]
        state += [(pool, data(BALANCE, who), n) for who, n in shares.items()]
        state.append((pool, data(PUBLIC["totalShares"]), sum(shares.values())))
        rpc.check([("eth_call", [{"to": c, "data": payload}, "latest"], "0x"+word(n))
                   for c, payload, n in state], name)

    def trade(direction, trader, src, dst, n):
        # A fresh trader has zero output balance before the swap.
        prepare(trader, src, n)
        paid = payout(reserves[src], reserves[dst], n, 997)
        assert 0 < paid < reserves[dst]
        moves = [(src, n), (dst, -paid)]
        call(trader, "quote"+direction, [n], moves, quote=paid)
        call(trader, "sell"+direction, [n, paid], moves)

    seed = [100_003, 173_999]
    for c, n in zip(coins, seed, strict=True):
        prepare(owner, c, n)
    call(owner, "seed", seed, list(zip(coins, seed, strict=True)), minted=seed[0])
    x, y = coins
    trade("X", trader_x, x, y, 9_007)

    # Both reserve ratios are fractional. Use exact ceiling and floor limits.
    mint = 11_359
    supply = sum(shares.values())
    assert all(mint*r % supply for r in reserves.values())
    deposit = [(mint*reserves[c]+supply-1)//supply for c in coins]
    for c, n in zip(coins, deposit, strict=True):
        prepare(lp, c, n)
    call(lp, "addLiquidity", [mint, *deposit], list(zip(coins, deposit, strict=True)), minted=mint)
    trade("Y", trader_y, y, x, 31_003)

    burn = 2_015
    supply = sum(shares.values())
    assert all(burn*r % supply for r in reserves.values())
    withdraw = [burn*reserves[c]//supply for c in coins]
    moves = [(c, -n) for c, n in zip(coins, withdraw, strict=True)]
    call(lp, "removeLiquidity", [burn, *withdraw], moves, minted=-burn)
    assert not plan, plan


if __name__ == "__main__":
    standalone(exercise, __doc__)
