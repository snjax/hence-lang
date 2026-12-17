"""A separate SharePool sequence with three LPs, two issuers and a delegated donor."""
from collections import defaultdict

import project_pool as pp
from liquidity_compilers import MAX, TokenChain, encode, market, word

pm = pp.pm


def exercise(paths, abis):
    with pm.chain.anvil() as rpc:
        pm.check_gas_schedule(rpc)
        h = pm.History(rpc, paths, abis, roles=pp.ROLES)
        scenario(h)
        assert tuple(h.roles.values()) == pp.ROLES
        assert {s["method"] for s in h.steps if s["group"] == "market"} == pm.liq.share.PUBLIC.keys()
        return h


def scenario(h):
    f = TokenChain(h)
    alice, bob, carol, delegate, creator = h.call("eth_accounts")[3:8]
    users = alice, bob, carol
    tags = {name: tag for tag, name in h.methods.items()}

    def data(name, *args):
        return tags[name] + encode(args)

    def deploy(image, sender, *args):
        init, runtime = image
        return market.create(h, sender, runtime, init+bytes.fromhex(encode(args)), gas=1_000_000)

    issued = 8_000_019, 5_000_041
    assets = x, y = tuple(deploy(h.token, u, n) for u, n in zip((alice, bob), issued, strict=True))
    lp = deploy(h.market, creator, x, y)
    balances = defaultdict(int, {(x, alice): issued[0], (y, bob): issued[1]})
    grants = {}
    topics = {k: h.keccak((k+"(address,address,uint256)").encode()) for k in ("Transfer", "Approval")}

    def supply():
        return sum(balances[lp, u] for u in users)

    def state(label):
        reads = [(lp, data("totalShares"), supply())]
        for a, n in zip(assets, issued, strict=True):
            assert sum(balances[a, u] for u in (*users, lp)) == n
            reads.append((a, data("totalSupply"), n))
        reads.extend((a, data("balanceOf", u), balances[a, u]) for a in (*assets, lp) for u in (*users, lp))
        reads.extend((a, data("allowance", u, v), n) for (a, u, v), n in grants.items())
        h.check([("eth_call", [{"to": a, "data": q}, "latest"], "0x"+word(n))
                 for a, q, n in reads], label)

    def tx(u, target, method, *args, moves=(), answer=None, ok=True):
        approval = method == "approve"
        logs = []
        for a, src, dst, n in moves:
            topic = topics["Approval" if approval else "Transfer"]
            logs.append(dict(address=a, data="0x"+word(n), topics=[topic, "0x"+word(src), "0x"+word(dst)]))
            if approval:
                grants[a, src, dst] = n
                continue
            spender = u if a == target else lp
            if spender != src:
                key = a, src, spender
                assert grants[key] >= n
                if grants[key] != MAX:
                    grants[key] -= n
            assert balances[a, src] >= n
            balances[a, src] -= n
            balances[a, dst] += n
        reply = "0x" if answer is None else "0x"+word(answer)
        frames = f.send(u, target, data(method, *args), reply=reply, ok=ok, logs=logs)
        if moves or not ok:
            state((method, args))
        return frames

    def approve(a, u, v, n):
        tx(u, a, "approve", v, n, moves=[(a, u, v, n)], answer=1)

    def move(a, src, dst, n, by=None):
        args = ("transfer", dst, n) if by is None else ("transferFrom", src, dst, n)
        tx(by or src, a, *args, moves=[(a, src, dst, n)], answer=1)

    def liquidity(u, n):
        top = supply()
        # Signed ceil(n * reserve / supply) gives -floor for redemption.
        dx, dy = (-(-n*balances[a, lp] // top) for a in assets)
        src, dst = (u, lp) if n > 0 else (lp, u)
        balances[lp, u] += n
        assert balances[lp, u] >= 0
        tx(u, lp, "addLiquidity" if n > 0 else "removeLiquidity", abs(n), abs(dx), abs(dy),
           moves=[(x, src, dst, abs(dx)), (y, src, dst, abs(dy))])

    def seed(u, dx, dy):
        assert not supply()
        balances[lp, u] = dx
        tx(u, lp, "seed", dx, dy, moves=[(x, u, lp, dx), (y, u, lp, dy)])

    state("deployed")
    for a, owner in zip(assets, (alice, bob), strict=True):
        for u in users:
            if u != owner:
                move(a, owner, u, 900_017)
            if (a, u) != (y, carol):
                approve(a, u, lp, MAX if owner == u else 800_009)

    seed(bob, 403_007, 97_019)
    # The second debit fails. The first debit and allowance must roll back.
    frames = tx(carol, lp, "addLiquidity", 91_019, MAX, MAX, ok=False)
    assert [c.get("error") for c in frames if c["type"] == "CALL"] == [None, "execution reverted"]
    approve(y, carol, lp, 701_011)
    liquidity(carol, 91_019)
    liquidity(alice, 117_011)
    move(lp, bob, alice, 297)
    approve(lp, alice, delegate, 2_009)
    move(lp, alice, alice, 103, delegate)
    tx(delegate, lp, "transferFrom", alice, carol, 1_907, ok=False)
    move(lp, alice, carol, 1_906, delegate)
    tx(bob, lp, "allowance", alice, delegate, answer=0)
    approve(lp, carol, delegate, MAX)
    move(lp, carol, bob, 7_999, delegate)
    tx(bob, lp, "allowance", carol, delegate, answer=MAX)
    tx(carol, lp, "totalShares", answer=supply())
    tx(delegate, lp, "balanceOf", alice, answer=balances[lp, alice])

    for i in range(12):
        if i == 3:
            # A direct delegated payment changes the reserve without minting shares.
            approve(y, alice, delegate, 10_003)
            move(y, alice, lp, 10_001, delegate)
        if i == 6:
            liquidity(alice, -37_019)
        if i == 9:
            liquidity(bob, 5_021)
        u = users[i % len(users)]
        a, b, side = (x, y, "X") if i % 4 else (y, x, "Y")
        n = 1 if i == 1 else 3_017 + (i * 8_039) % 16_007
        before = balances[a, lp] * balances[b, lp]
        out = market.payout(balances[a, lp], balances[b, lp], n, 997)
        tx(u, lp, "quote"+side, n, answer=out)
        if i in (1, 4, 10):
            frames = tx(u, lp, "sell"+side, n, out + int(out > 0), ok=False)
            assert [c.get("error") for c in frames if c["type"] == "CALL"] == [None]
        if out:
            tx(u, lp, "sell"+side, n, out, moves=[(a, u, lp, n), (b, lp, u, out)])
            assert balances[a, lp]*balances[b, lp] >= before
    for u in (carol, bob, alice):
        liquidity(u, -balances[lp, u])
    assert supply() == balances[x, lp] == balances[y, lp] == 0
    seed(carol, 113, 8_129)
    tx(alice, lp, "quoteY", 1, answer=0)
    move(lp, carol, alice, 113, delegate)
    liquidity(alice, -113)
    assert supply() == balances[x, lp] == balances[y, lp] == 0
