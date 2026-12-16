"""Real token funding, two distinct owners, cumulative mint and rollback on Cancun."""
from allowance_fixture import standalone, encode, word
from fixed_token_fixture import TokenFixture, TRUE, check_call


def exercise(rpc, package, *, vault=False):
    abi = {"mint(uint256)": ("nonpayable", [])}
    if vault:
        abi.update({"burn(uint256)": ("nonpayable", []), "balanceOf(address)": ("view", ["uint256"]),
                    "totalSupply()": ("view", ["uint256"])})
    f = TokenFixture(rpc, package, abi)
    pool = f.install(f.deployer, f.token)
    owners = rpc.call("eth_accounts")[1:3]

    def slot(k):
        return int(rpc.call("eth_getStorageAt", pool, hex(k), "latest"), 16)

    def query(data):
        return rpc.query(dict(f.base, to=pool, data=data))

    def check(a, b):
        assert slot(0) == int(f.token, 16)
        assert slot(1) == a + b and slot(2) == 0
        assert [slot(int(owner, 16) + 2) for owner in owners] == [a, b]
        if vault:
            assert query(f.tags["totalSupply"]) == (True, "0x" + word(a + b))
            for owner, amount in zip([*owners, 0, 2**160 - 1], [a, b, 0, 0]):
                assert query(f.tags["balanceOf"] + word(owner)) == (True, "0x" + word(amount))
        for owner, amount in zip([pool, *owners], [a+b, 100-a, 100-b]):
            assert rpc.query(dict(f.base, to=f.token, data=f.tags["balanceOf"] + word(owner))) == (
                True, "0x" + word(amount))

    for owner in owners:
        f.fund(owner, 100)
        f.approve(owner, pool, 60)

    check(0, 0)
    for owner, n, a, b, ok in [(owners[0], 42, 42, 0, True), (owners[1], 16, 42, 16, True),
                               (owners[0], 19, 42, 16, False), (owners[0], 18, 60, 16, True)]:
        logs = [f.event("Transfer", owner, pool, n)] if ok else []
        child, = f.send(owner, pool, f.tags["mint"] + word(n), logs=logs, ok=ok)
        response = TRUE if ok else f.tags["ERC20InsufficientAllowance"] + encode((pool, 18, n))
        assert not check_call(child, "CALL", pool, f.token,
                              f.tags["transferFrom"] + encode((owner, pool, n)), response, ok)
        check(a, b)

    if vault:
        balance = f.tags["balanceOf"]
        for bad in [balance, balance + word(0)[:-2], balance + word(2**160), balance + word(2**256 - 1)]:
            assert query(bad) == (False, "0x")
        assert query(balance + word(owners[0]) + "00") == (True, "0x" + word(60))
        # The pooled token balance is sufficient, but this owner's balance is not.
        assert not f.send(owners[1], pool, f.tags["burn"] + word(17), ok=False)
        check(60, 16)
        for owner, n, a, b in [(owners[0], 5, 55, 16), (owners[1], 16, 55, 0), (owners[0], 55, 0, 0)]:
            child, = f.send(owner, pool, f.tags["burn"] + word(n), logs=[f.event("Transfer", pool, owner, n)])
            assert not check_call(child, "CALL", pool, f.token, f.tags["transfer"] + encode((owner, n)), TRUE)
            check(a, b)


if __name__ == "__main__":
    standalone(exercise, __doc__)
