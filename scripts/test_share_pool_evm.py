"""Exercise delegated LP transfers and full redemption with two real ERC-20s on Cancun.

    python3 -B scripts/test_share_pool_evm.py .work/SharePool/package
"""
import json

from allowance_fixture import signature, standalone, word
from backend.generate import SUPPLY
from fixed_token_fixture import TRUE, check_call
from run import MAX
from test_fixed_measured_swap import launch
from test_pool_shares_evm import BALANCE, PUBLIC, PULL, SEND, VIEWS

ALLOWANCE = "allowance(address,address)"
APPROVE = "approve(address,uint256)"


def check_abi(package):
    abi = json.loads((package / "abi.json").read_bytes())
    ctor, = (e for e in abi if e["type"] == "constructor")
    assert ctor["stateMutability"] == "nonpayable" and [p["type"] for p in ctor["inputs"]] == ["address"]*2
    expected = {sig: ("view", ["uint256"]) if name in VIEWS else ("nonpayable", [])
                for name, sig in PUBLIC.items()}
    expected[ALLOWANCE] = ("view", ["uint256"])
    expected.update({sig: ("nonpayable", ["bool"]) for sig in (SEND, APPROVE, PULL)})
    assert len(abi) == len(expected)+3 and {
        signature(e): (e["stateMutability"], [p["type"] for p in e["outputs"]])
        for e in abi if e["type"] == "function"
    } == expected
    for name in ("Transfer", "Approval"):
        event, = (e for e in abi if e["type"] == "event" and e["name"] == name)
        assert signature(event) == name+"(address,address,uint256)" and not event.get("anonymous")
        assert [p["indexed"] for p in event["inputs"]] == [True, True, False]


def exercise(rpc, package, *, token_package=None):
    check_abi(package)
    f, assets, pool, data, log = launch(
        rpc, package, deploy_gas=1_000_000, token_package=token_package)
    actors = owner, alice, spender = rpc.call("eth_accounts")[:3]
    amounts = (SUPPLY, SUPPLY-17)
    deposits = list(zip(assets, amounts, (7, 13), strict=True))
    for asset, n, left in deposits:
        assert not f.send(owner, asset, data(APPROVE, pool, n+left), reply=TRUE,
                          logs=[log(asset, "Approval", owner, pool, n+left)])
    pulls = f.send(owner, pool, data(PUBLIC["seed"], *amounts),
                   logs=[log(asset, "Transfer", owner, pool, n) for asset, n, _ in deposits])
    for frame, (asset, n, _) in zip(pulls, deposits, strict=True):
        assert not check_call(frame, "CALL", pool, asset, data(PULL, owner, pool, n), TRUE)

    shares = {owner: amounts[0], alice: 0, spender: 0, pool: 0}
    limits = {(u, v): 0 for u in actors for v in actors}

    def state(label, *, withdrawn=False):
        supply = 0 if withdrawn else amounts[0]
        assert sum(shares.values()) == supply
        reads = [(pool, data(PUBLIC["totalShares"]), supply)]
        reads.extend((pool, data(BALANCE, u), n) for u, n in shares.items())
        reads.extend((pool, data(ALLOWANCE, u, v), n) for (u, v), n in limits.items())
        for asset, n, left in deposits:
            reads.append((asset, data("totalSupply()"), SUPPLY))
            balances = {owner: SUPPLY-n, pool: 0 if withdrawn else n, alice: n if withdrawn else 0, spender: 0}
            reads.extend((asset, data(BALANCE, u), v) for u, v in balances.items())
            reads.extend((asset, data(ALLOWANCE, u, pool), left if u == owner else 0) for u in actors)
        rpc.check([("eth_call", [{"to": dst, "data": payload}, "latest"], "0x"+word(expected))
                   for dst, payload, expected in reads], label)

    def approve(src, delegate, n):
        assert not f.send(src, pool, data(APPROVE, delegate, n), reply=TRUE,
                          logs=[log(pool, "Approval", src, delegate, n)])
        limits[src, delegate] = n
        state(("approve", src, delegate, n))

    def move(src, dst, n, *, by=None):
        # Check the debit before combining deltas, including when src == dst.
        allowed = MAX if by is None else limits[src, by]
        ok = n <= shares[src] and n <= allowed
        payload = data(SEND, dst, n) if by is None else data(PULL, src, dst, n)
        assert not f.send(src if by is None else by, pool, payload, ok=ok, reply=TRUE if ok else "0x",
                          logs=[log(pool, "Transfer", src, dst, n)] if ok else [])
        if ok:
            shares[src] -= n
            shares[dst] += n
            if by is not None and allowed != MAX:
                limits[src, by] -= n
        state(("move", src, dst, n, by))

    state("seed")
    dirty = int(alice, 16) + 2**160
    for payload in (data(APPROVE, dirty, 1), data(PULL, owner, alice), data(PULL, dirty, alice, 0),
                    data(PULL, owner, dirty, 0), data(ALLOWANCE, owner, dirty)):
        assert not f.send(owner, pool, payload, ok=False)
        state(("malformed", payload))

    move(owner, owner, amounts[0])
    move(owner, owner, amounts[0]+1)
    move(owner, alice, 30)
    move(owner, alice, 0, by=spender)
    move(owner, alice, 1, by=spender)
    approve(owner, spender, 42)
    approve(owner, spender, 29)
    approve(owner, alice, 7)
    approve(alice, spender, 51)
    move(owner, alice, 8, by=alice)
    move(owner, alice, 30, by=spender)
    move(owner, owner, 9, by=spender)  # Unchanged balance, finite limit consumed.
    move(owner, alice, 20, by=spender)
    move(owner, alice, 1, by=spender)
    move(alice, alice, 51, by=spender)  # Sufficient limit, insufficient balance.
    move(alice, owner, 51, by=spender)
    approve(alice, spender, 0)
    move(alice, owner, 1, by=spender)
    approve(owner, spender, MAX)
    move(owner, owner, MAX, by=spender)
    move(owner, owner, 11, by=spender)
    move(owner, alice, shares[owner], by=spender)
    assert shares[alice] == amounts[0] and limits[owner, spender] == MAX

    for u in (owner, spender):
        assert not f.send(u, pool, data(PUBLIC["removeLiquidity"], 1, 0, 0), ok=False)
        state(("denied", u))
    calls = f.send(alice, pool, data(PUBLIC["removeLiquidity"], amounts[0], *amounts),
                   logs=[log(asset, "Transfer", pool, alice, n) for asset, n, _ in deposits])
    for read, pay, (asset, n, _) in zip(calls[:2], calls[2:], deposits, strict=True):
        assert not check_call(read, "STATICCALL", pool, asset, data(BALANCE, pool), "0x"+word(n))
        assert not check_call(pay, "CALL", pool, asset, data(SEND, alice, n), TRUE)
    shares[alice] = 0
    state("full exit by recipient", withdrawn=True)
    print("SharePool Cancun OK, LP approvals, direct and delegated transfers, rollback and full redemption")


if __name__ == "__main__":
    standalone(exercise, __doc__)
