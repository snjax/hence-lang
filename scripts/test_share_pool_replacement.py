"""Replace SharePool code between mined transactions on a private Cancun Anvil.

    python3 -B scripts/test_share_pool_replacement.py .work/releaseShare2/package .work/pairUpgradeV2/package

This simulates a code substitution at one address. No proxy or upgrade authority is exercised.
"""
import argparse
import json
from pathlib import Path

from allowance_fixture import chain, hexfile, signature, word
from fixed_token_fixture import TRUE, check_call
from test_fixed_measured_swap import launch
from test_pool_shares_evm import BALANCE, PUBLIC, PULL, SEND
from test_quoted_market_evm import payout
from test_share_pool_evm import ALLOWANCE, APPROVE, check_abi


def exercise(rpc, earlier, later):
    check_abi(earlier)
    abi = json.loads((later / "abi.json").read_bytes())
    extra, = (e for e in abi if e.get("name") == "totalSupply" and e["type"] == "function")
    assert signature(extra) == "totalSupply()" and extra["stateMutability"] == "view"
    assert [o["type"] for o in extra["outputs"]] == ["uint256"]
    abi.remove(extra)
    previous = json.loads((earlier / "abi.json").read_bytes())
    assert len(abi) == len(previous) and all(entry in abi for entry in previous)

    f, assets, pool, data, log = launch(rpc, earlier, deploy_gas=1_000_000)
    actors = owner, alice, spender = rpc.call("eth_accounts")[:3]
    seed = (1000, 1739)
    for asset, n in zip(assets, seed, strict=True):
        assert not f.send(owner, asset, data(APPROVE, pool, n), reply=TRUE,
                          logs=[log(asset, "Approval", owner, pool, n)])
    f.send(owner, pool, data(PUBLIC["seed"], *seed),
           logs=[log(a, "Transfer", owner, pool, n) for a, n in zip(assets, seed, strict=True)])
    assert not f.send(owner, pool, data(SEND, alice, 30), reply=TRUE,
                      logs=[log(pool, "Transfer", owner, alice, 30)])
    limits = {(owner, spender): 42, (owner, alice): 7, (alice, spender): 51}
    for (src, delegate), n in limits.items():
        assert not f.send(src, pool, data(APPROVE, delegate, n), reply=TRUE,
                          logs=[log(pool, "Approval", src, delegate, n)])

    def state(label, *, replaced=True, moved=0, burned=0):
        supply = seed[0] - burned
        balances = {owner: seed[0]-30-moved, alice: 30+moved-burned, spender: 0}
        x, y = reserves = [n - burned*n//seed[0] for n in seed]
        reads = [(pool, data(PUBLIC["totalShares"]), supply),
                 (pool, data(PUBLIC["quoteX"], 50), payout(x, y, 50, 997)),
                 (pool, data(PUBLIC["quoteY"], 50), payout(y, x, 50, 997))]
        reads.extend((pool, data(BALANCE, u), n) for u, n in balances.items())
        reads.extend((pool, data(ALLOWANCE, u, v), limits.get((u, v), 0)) for u in actors for v in actors)
        for asset, initial, reserve in zip(assets, seed, reserves, strict=True):
            reads.extend([(asset, data(BALANCE, pool), reserve), (asset, data(BALANCE, alice), initial-reserve)])
        if replaced:
            reads.append((pool, data("totalSupply()"), supply))
        else:
            assert rpc.query(dict(f.base, to=pool, data=data("totalSupply()"))) == (False, "0x")
        rpc.check([("eth_call", [{"to": dst, "data": payload}, "latest"], "0x"+word(n))
                   for dst, payload, n in reads], label)

    state("before replacement", replaced=False)
    runtime = "0x"+hexfile(later / "runtime.hex").hex()
    assert rpc.call("eth_getCode", pool, "latest") != runtime
    rpc.call("anvil_setCode", pool, runtime)
    assert rpc.call("eth_getCode", pool, "latest") == runtime
    state("after replacement")

    moved = 20
    assert not f.send(spender, pool, data(PULL, owner, alice, moved), reply=TRUE,
                      logs=[log(pool, "Transfer", owner, alice, moved)])
    limits[owner, spender] -= moved
    state("delegated transfer", moved=moved)
    assert not f.send(spender, pool, data(PULL, owner, alice, limits[owner, spender]+1), ok=False)
    state("over allowance", moved=moved)

    # Redeem more than Alice held before transferFrom. Check both external
    # transfers and the updated supply through both getter versions.
    burn = 37
    amounts = [n*burn//seed[0] for n in seed]
    calls = f.send(alice, pool, data(PUBLIC["removeLiquidity"], burn, *amounts),
                   logs=[log(a, "Transfer", pool, alice, n) for a, n in zip(assets, amounts, strict=True)])
    for read, pay, asset, reserve, n in zip(calls[:2], calls[2:], assets, seed, amounts, strict=True):
        assert not check_call(read, "STATICCALL", pool, asset, data(BALANCE, pool), "0x"+word(reserve))
        assert not check_call(pay, "CALL", pool, asset, data(SEND, alice, n), TRUE)
    state("partial redemption", moved=moved, burned=burn)
    print("SharePool Cancun replacement OK, retained views, allowances, transferFrom and two-token redemption")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("earlier", type=Path)
    parser.add_argument("later", type=Path)
    if not __debug__:
        parser.error("assertions are required")
    args = parser.parse_args()
    with chain.anvil() as rpc:
        exercise(rpc, args.earlier, args.later)
