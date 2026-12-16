"""Replay a two-provider liquidity history and transient-lock probes on Cancun.

    python3 -B scripts/test_liquidity_market_evm.py .work/LiquidityMarket
    python3 -B scripts/test_liquidity_market_evm.py .work/LiquidityMarket .work/Token --check-scope examples/fixed

Use --write-scope examples/fixed to refresh LiquidityToken.scope.json.
"""
import json

from allowance_fixture import ROOT, encode, hexfile, signature, word
from backend.constructor import creation
from backend.generate import Image, SUPPLY
from fixed_token_fixture import TRUE, TokenChain, check_call
from run import MAX, execute
from static_forward import create
from test_quoted_market_evm import payout


VIEWS = {"totalShares": 0, "quoteX": 1, "quoteY": 1}
METHODS = {**VIEWS, "seed": 2, "addLiquidity": 3, "removeLiquidity": 3, "sellX": 2, "sellY": 2}
PUBLIC = {name: name+"("+",".join(["uint256"]*n)+")" for name, n in METHODS.items()}


def exercise(rpc, package, token_package=None, *, history_only=False, interleave=False):
    """Use the same valid-ABI calls, balances and allowance checks for other compilers."""
    f = TokenChain(rpc)
    f.base["gas"] = hex(2_000_000)
    owner, alice, creator = rpc.call("eth_accounts")[:3]
    ax, ay, minted = 100_003, 173_999, 11_359
    linked = token_package is not None
    if linked:
        from test_fixed_token import check_abi as token_abi
        token_abi(json.loads((token_package / "abi.json").read_bytes()))
    else:
        mint, token = (hexfile(ROOT / f"backend/token.{k}.hex") for k in ("creation", "runtime"))
    init, runtime = (hexfile(package / f"{k}.hex") for k in ("creation", "runtime"))

    def asset(capacity=SUPPLY):
        if linked:
            return f.dsl_token(token_package, capacity)
        receipt = rpc.send(dict(f.base, data="0x"+mint.hex()))
        a = receipt["contractAddress"]
        assert receipt["status"] == "0x1" and rpc.call("eth_getCode", a, "latest") == "0x"+token.hex()
        return a

    capacity = ax + minted if linked else SUPPLY
    assets = x, y, lp = asset(), asset(), asset(capacity)
    assert len(set(assets)) == 3
    issued = {x: SUPPLY, y: SUPPLY, lp: capacity}

    def deploy(peers):
        tx = dict(f.base, data="0x"+init.hex()+encode(peers))
        if linked:
            tx["from"] = creator
        receipt = execute(rpc, tx, (True, "0x"+runtime.hex()))
        pool = receipt["contractAddress"]
        assert rpc.call("eth_getCode", pool, "latest") == "0x"+runtime.hex()
        return pool

    # Approve the future client before activation.
    pool = next_creation(rpc, creator) if linked else deploy(assets)
    signatures = [*PUBLIC.values(), "transfer(address,uint256)", "transferFrom(address,address,uint256)",
                  "approve(address,uint256)", "allowance(address,address)", "balanceOf(address)", "totalSupply()"]
    tags = {sig.split("(")[0]: rpc.keccak(sig.encode())[:10] for sig in signatures}
    topics = {s: rpc.keccak((s+"(address,address,uint256)").encode()) for s in ("Transfer", "Approval")}

    def data(name, *args):
        return tags[name]+encode(args)

    def log(a, name, src, dst, n):
        return dict(address=a, topics=[topics[name], "0x"+word(src), "0x"+word(dst)], data="0x"+word(n))

    balances = {u: {a: issued[a] if u == owner else 0 for a in assets} for u in (owner, alice, pool)}
    limits = {u: dict.fromkeys(assets, 0) for u in (owner, alice)}
    extra_limits = {(lp, owner, alice): 7, (lp, alice, owner): 0} if linked else {}
    reserve = balances[pool]
    supply = 0

    def state(label):
        reads = [(pool, tags["totalShares"], supply)]
        for a in assets:
            assert sum(wallet[a] for wallet in balances.values()) == issued[a]
            if linked:
                reads.append((a, data("totalSupply"), issued[a]))
            reads.extend((a, data("balanceOf", u), wallet[a]) for u, wallet in balances.items())
            reads.extend((a, data("allowance", u, pool), allowed[a]) for u, allowed in limits.items())
        reads.extend((a, data("allowance", u, spender), n) for (a, u, spender), n in extra_limits.items())
        rpc.check([("eth_call", [{"to": dst, "data": query}, "latest"], "0x"+word(value))
                   for dst, query, value in reads], label)

    def fund(a, dst, n):
        assert not f.send(owner, a, data("transfer", dst, n), reply=TRUE,
                          logs=[log(a, "Transfer", owner, dst, n)])
        balances[owner][a] -= n
        balances[dst][a] += n

    def approve(u, a, n):
        assert not f.send(u, a, data("approve", pool, n), reply=TRUE, logs=[log(a, "Approval", u, pool, n)])
        limits[u][a] = n

    def call(u, method, *args, moves=None, answer=None):
        """Signed moves are pool deltas. Omit both moves and answer for a rollback."""
        nonlocal supply
        ok = moves is not None or answer is not None
        transfers = [(a, u, pool, n) if n > 0 else (a, pool, u, -n) for a, n in moves or ()]
        logs = [log(a, "Transfer", src, dst, n) for a, src, dst, n in transfers]
        reply = "0x" if answer is None else "0x"+word(answer)
        frames = f.send(u, pool, data(method, *args), ok=ok, reply=reply, logs=logs)
        if ok:
            writes = [frame for frame in frames if frame["type"] == "CALL"]
            for frame, (a, src, dst, n) in zip(writes, transfers, strict=True):
                if src == u:
                    query = data("transferFrom", src, dst, n)
                    assert limits[u][a] >= n
                    if limits[u][a] != MAX:
                        limits[u][a] -= n
                else:
                    query = data("transfer", dst, n)
                assert not check_call(frame, "CALL", pool, a, query, TRUE)
                assert balances[src][a] >= n
                balances[src][a] -= n
                balances[dst][a] += n
                if a == lp:
                    supply += n if src == pool else -n
            assert supply + reserve[lp] == capacity
        state((method, args))
        return frames

    def trade(u, a, b, direction, n):
        product = reserve[x] * reserve[y]
        dy = payout(reserve[a], reserve[b], n, 997)
        assert 0 < dy < reserve[b]
        call(u, "quote"+direction, n, answer=dy)
        refused = call(u, "sell"+direction, n, dy+1)
        if linked:
            debit, = [frame for frame in refused if frame["type"] == "CALL"]
            assert not check_call(debit, "CALL", pool, a, data("transferFrom", u, pool, n), TRUE)
        call(u, "sell"+direction, n, dy, moves=[(a, n), (b, -dy)])
        assert reserve[x] * reserve[y] >= product

    if not linked:
        state("created")
    for a in (x, y):
        fund(a, alice, 100_000)
        approve(owner, a, 400_000)
    approve(owner, lp, MAX)
    approve(alice, x, 100_000)
    approve(alice, lp, 100_000)
    if linked:
        fund(lp, pool, capacity)
        approve(alice, y, 60_000)
        # The market never touches this setup allowance.
        assert not f.send(owner, lp, data("approve", alice, 7), reply=TRUE,
                          logs=[log(lp, "Approval", owner, alice, 7)])
        assert deploy(assets) == pool
        state("activated")
    call(owner, "addLiquidity", 1, MAX, MAX)
    call(owner, "removeLiquidity", 1, 0, 0)
    if not linked:
        call(owner, "seed", ax, ay)  # Missing LP inventory.
        fund(lp, pool, SUPPLY-1)
        call(owner, "seed", ax, ay)  # One share outside the pool is enough to prevent bootstrap.
        fund(lp, pool, 1)
    call(owner, "seed", 0, ay)
    call(owner, "seed", ax, 0)
    seed = call(owner, "seed", ax, ay, moves=[(x, ax), (y, ay), (lp, -ax)])
    if linked:
        inventory, total, *_ = seed
        assert not check_call(inventory, "STATICCALL", pool, lp, data("balanceOf", pool), "0x"+word(capacity))
        assert not check_call(total, "STATICCALL", pool, lp, data("totalSupply"), "0x"+word(capacity))
    call(owner, "seed", ax, ay)
    call(owner, "totalShares", answer=ax)
    trade(owner, x, y, "X", 9_007)

    def deposit(n):
        return tuple(-(-n*reserve[a] // supply) for a in (x, y))

    assert all(minted*reserve[a] % supply for a in (x, y))
    dx, dy = deposit(minted)
    call(alice, "addLiquidity", 0, MAX, MAX)
    call(alice, "addLiquidity", minted, dx-1, dy)
    call(alice, "addLiquidity", minted, dx, dy-1)
    # First pull succeeds, second fails. Both balances and the first allowance must roll back.
    denied = 50_000 if linked else minted
    rx, ry = deposit(denied)
    assert rx <= limits[alice][x] and limits[alice][y] < ry <= balances[alice][y]
    refusal = call(alice, "addLiquidity", denied, rx, ry)
    first, second = [child for child in refusal if child["type"] == "CALL"]
    assert not check_call(first, "CALL", pool, x, data("transferFrom", alice, pool, rx), TRUE)
    assert second["to"] == y and second["error"] == "execution reverted"
    if linked:
        assert not check_call(second, "CALL", pool, y, data("transferFrom", alice, pool, ry), ok=False)
        # Both debits succeed. The final transfer is one LP unit short.
        rx, ry = deposit(minted+1)
        refusal = call(alice, "addLiquidity", minted+1, rx, ry)
        first, second, last = [child for child in refusal if child["type"] == "CALL"]
        for child, asset, n in ((first, x, rx), (second, y, ry)):
            assert not check_call(child, "CALL", pool, asset, data("transferFrom", alice, pool, n), TRUE)
        assert not check_call(last, "CALL", pool, lp, data("transfer", alice, minted+1), ok=False)
    else:
        approve(alice, y, 100_000)
    call(alice, "addLiquidity", minted, dx, dy, moves=[(x, dx), (y, dy), (lp, -minted)])
    trade(alice, y, x, "Y", 31_003)

    burned = 2_015
    assert all(burned*reserve[a] % supply for a in (x, y))
    assert reserve[x] < supply  # A one-unit redemption would return zero X.
    dx, dy = (burned*reserve[a] // supply for a in (x, y))
    call(alice, "removeLiquidity", 0, 0, 0)
    call(alice, "removeLiquidity", 1, 0, 0)  # Rounded X output would be zero.
    call(alice, "removeLiquidity", supply+1, 0, 0)
    call(alice, "removeLiquidity", minted+1, 0, 0)  # Within total supply, over Alice's balance.
    call(alice, "removeLiquidity", burned, dx+1, dy)
    call(alice, "removeLiquidity", burned, dx, dy+1)
    for user, amount in ((alice, burned), (alice, minted-burned), (owner, ax)):
        dx, dy = (amount*reserve[a] // supply for a in (x, y))
        call(user, "removeLiquidity", amount, dx, dy, moves=[(lp, amount), (x, -dx), (y, -dy)])
    assert supply == reserve[x] == reserve[y] == 0
    call(owner, "totalShares", answer=0)
    call(alice, "seed", 37, 41, moves=[(x, 37), (y, 41), (lp, -37)])
    if interleave:
        assert linked
        spender = rpc.call("eth_accounts")[3]
        balances[spender] = dict.fromkeys(assets, 0)
        # Include both LP keys in the direct invocation history, not just eth_call snapshots.
        for (a, u, delegate), amount in extra_limits.items():
            assert not f.send(owner, a, data("allowance", u, delegate), reply="0x"+word(amount))

        # X enters outside the market. The next quote must use this new opening
        # reserve. The stale minimum rolls back only the market's own debit.
        n = 11
        old_quote = payout(reserve[x], reserve[y], n, 997)
        call(alice, "quoteX", n, answer=old_quote)
        fund(x, pool, 17)
        state("direct donation")
        fresh = payout(reserve[x], reserve[y], n, 997)
        assert 0 < fresh < old_quote
        refused = call(alice, "sellX", n, old_quote)
        debit, = [frame for frame in refused if frame["type"] == "CALL"]
        assert not check_call(debit, "CALL", pool, x, data("transferFrom", alice, pool, n), TRUE)

        # The next pull must respect a direct revocation, then the exact grant.
        approve(alice, x, 0)
        refused = call(alice, "sellX", n, fresh)
        debit, = [frame for frame in refused if frame["type"] == "CALL"]
        assert not check_call(debit, "CALL", pool, x, data("transferFrom", alice, pool, n), ok=False)
        approve(alice, x, n)
        trade(alice, x, y, "X", n)
        assert limits[alice][x] == 0

        # The spender is an EOA, never the market. This introduces exactly one
        # additional allowance key on X and changes the reserve for the Y sale.
        old_quote = payout(reserve[y], reserve[x], 9, 997)
        call(alice, "quoteY", 9, answer=old_quote)
        key = (x, alice, spender)
        assert not f.send(alice, x, data("approve", spender, 9), reply=TRUE,
                          logs=[log(x, "Approval", alice, spender, 9)])
        extra_limits[key] = 9
        state("direct approval")
        assert not f.send(spender, x, data("transferFrom", alice, pool, 7), reply=TRUE,
                          logs=[log(x, "Transfer", alice, pool, 7)])
        extra_limits[key] -= 7
        balances[alice][x] -= 7
        reserve[x] += 7
        state("delegated donation")
        assert not f.send(spender, x, data("transferFrom", alice, pool, 3), ok=False)
        state("excess delegated debit rolled back")
        assert payout(reserve[y], reserve[x], 9, 997) > old_quote
        trade(alice, y, x, "Y", 9)
        dx, dy = reserve[x], reserve[y]
        call(alice, "removeLiquidity", supply, dx, dy, moves=[(lp, supply), (x, -dx), (y, -dy)])
        assert supply == reserve[x] == reserve[y] == 0
        print("Direct Token calls between market trades OK, fresh quotes, revocation, "
              "delegated transfer, rollback and full redemption")
    if history_only:
        return
    check_abi(f, package, pool, assets, init, data)
    if linked:
        print("LiquidityMarket + three DSL Tokens on Cancun OK, LP inventory, both trades, "
              "rounded deposits and withdrawals, rollback, full exit and reseed")
        return
    check_lp_replies(f, deploy, assets, data, log)
    callbacks(f, deploy, data)
    print("LiquidityMarket Cancun OK, two providers, both trades, rounded deposits and withdrawals, rollback, callbacks")


def check_abi(f, package, pool, assets, init, data):
    abi = json.loads((package / "abi.json").read_bytes())
    ctor, = (e for e in abi if e["type"] == "constructor")
    assert ctor["stateMutability"] == "nonpayable"
    assert [p["type"] for p in ctor["inputs"]] == ["address"]*3
    assert len(abi) == 1+len(PUBLIC) and {
        signature(e): (e["stateMutability"], [p["type"] for p in e["outputs"]])
        for e in abi if e["type"] == "function"
    } == {sig: ("view", ["uint256"]) if name in VIEWS else ("nonpayable", []) for name, sig in PUBLIC.items()}
    x, y, lp = assets
    from fixed_views import _suffix_hint
    payloads = [encode((x, x, lp)), encode((x, y, x)), encode((x, y, y)), encode(assets)[:-2]]
    suffix = "0x"+init.hex()+encode(assets)+"00"
    execute(f.rpc, dict(f.base, data=suffix),
            (True, f.rpc.call("eth_getCode", pool, "latest")) if _suffix_hint(init) else (False, "0x"))
    for i, a in enumerate(assets):
        dirty = list(assets)
        dirty[i] = int(a, 16) + (1 << 160)
        payloads.append(encode(dirty))
    for suffix in payloads:
        execute(f.rpc, dict(f.base, data="0x"+init.hex()+suffix), (False, "0x"))
    execute(f.rpc, dict(f.base, data="0x"+init.hex()+encode(assets), value="0x1"), (False, "0x"))
    for name, n in METHODS.items():
        q = data(name, *([1]*n))
        assert not f.send(f.deployer, pool, q[:-2], ok=False)
        execute(f.rpc, dict(f.base, to=pool, data=q, value="0x1"), (False, "0x"))
    for internal, args in [("price(uint256,uint256,uint256)", (1, 2, 3)),
                           ("quote(address,address,uint256)", (x, y, 3)),
                           ("exchange(address,address,uint256,uint256)", (x, y, 3, 0))]:
        assert not f.send(f.deployer, pool, f.rpc.keccak(internal.encode())[:10]+encode(args), ok=False)


def next_creation(rpc, sender):
    """CREATE uses the last 20 bytes of keccak(RLP([sender, nonce]))."""
    nonce = int(rpc.call("eth_getTransactionCount", sender, "latest"), 16)
    raw = nonce.to_bytes(8, "big").lstrip(b"\x00")
    number = raw if 0 < nonce < 128 else bytes([0x80 + len(raw)]) + raw
    payload = b"\x94" + bytes.fromhex(sender[2:]) + number
    return "0x" + rpc.keccak(bytes([0xc0 + len(payload)]) + payload)[-40:]


def check_lp_replies(f, deploy, assets, data, log):
    """An ABI-only shares address may point to self or refuse the last transfer."""
    x, y, _ = assets
    rpc, user = f.rpc, f.deployer
    # Reusing a mined nonce just after evm_revert can stall Anvil's transaction pool.
    predicted = next_creation(rpc, user)
    pool = deploy((x, y, predicted))
    assert pool == predicted
    child, = f.send(user, pool, data("seed", 1, 1), ok=False)
    assert not check_call(child, "STATICCALL", pool, pool, data("balanceOf", pool), ok=False)

    # A mock LP returns a configurable (ack, length) after the two real ERC-20 pulls.
    code = Image()
    code.emit("""
        SIZE 64 EQ @set JUMPI
        SIZE 68 EQ @send JUMPI
        1000 0 STORE 32 0 RETURN
        set: DEST 0 LOAD 0 SSTORE 32 LOAD 1 SSTORE STOP
        send: DEST 0 SLOAD 0 STORE 1 SLOAD 0 RETURN
    """)
    lp = create(rpc, user, code.link())
    pool = deploy((x, y, lp))
    for a in (x, y):
        assert not f.send(user, a, data("approve", pool, 10), reply=TRUE, logs=[log(a, "Approval", user, pool, 10)])
    for value, size in [(0, 32), (2, 32), (1, 0), (1, 31), (1, 33)]:
        assert not f.send(user, lp, "0x"+encode((value, size)))
        frames = f.send(user, pool, data("seed", 2, 3), ok=False)
        for frame, a, n in zip(frames[2:4], (x, y), (2, 3), strict=True):
            assert not check_call(frame, "CALL", pool, a, data("transferFrom", user, pool, n), TRUE)
        reply = "0x"+word(value).ljust(2*size, "0")[:2*size]
        assert not check_call(frames[4], "CALL", pool, lp, data("transfer", user, 2), reply)
        checks = [(pool, data("totalShares"), 0)]
        for a in (x, y):
            checks.extend([(a, data("balanceOf", pool), 0), (a, data("allowance", user, pool), 10)])
        rpc.check([("eth_call", [{"to": dst, "data": query}, "latest"], "0x"+word(amount))
                   for dst, query, amount in checks], "LP refusal")


def callbacks(f, deploy, data, *, local_shares=False):
    """Probe every entry after each reserve change, then read again in the same transaction."""
    peer = Image()
    peer.emit("""
        SIZE 4 EQ @supply JUMPI
        SIZE 36 EQ @read JUMPI
        SIZE 32 EQ @fund JUMPI
        SIZE 100 EQ @pull JUMPI
        36 LOAD 0 SLOAD SUB @save JUMP
        pull: DEST 68 LOAD 0 SLOAD ADD
        save: DEST 0 SSTORE
    """)
    attempted = []
    methods = {**METHODS, "balanceOf": 1} if local_shares else METHODS
    for method, count in methods.items():
        args = (3, 100, 100) if method in ("seed", "addLiquidity") else (3, 0, 0)
        for i in range(count):
            peer.emit(f"{args[i]} {32*(i+1)} STORE")
        op = "STATICCALL" if method in VIEWS or method == "balanceOf" else "CALL"
        value = "" if op == "STATICCALL" else "0"
        peer.emit(f"{data(method)} 0 STORE 0 0 {4+32*count} 28 {value} CALLER 100000 {op} POP")
        attempted.append((op, data(method, *args[:count])))
    peer.emit("""
        1 0 STORE 32 0 RETURN
        fund: DEST 0 LOAD 0 SSTORE STOP
        supply: DEST 1000000 0 STORE 32 0 RETURN
        read: DEST 0 SLOAD 0 STORE 32 0 RETURN
    """)
    owner, rpc = f.deployer, f.rpc
    rt = peer.link()
    assets = [create(rpc, owner, rt, creation(rt, [], [])) for _ in range(2 if local_shares else 3)]
    x, y, *lp = assets
    if lp:
        assert not f.send(owner, lp[0], "0x"+word(1_000_000))
    pool = deploy(assets)
    relay = Image()
    relay.emit(f"""
        0 LOAD 0 STORE 32 LOAD 32 STORE 64 LOAD 64 STORE 96 LOAD 96 STORE
        0 0 SIZE 0 0 {pool} GAS CALL POP
        {data("totalShares")} 0 STORE 0 0 4 28 {pool} GAS STATICCALL POP
        STOP
    """)
    router = create(rpc, owner, relay.link())

    def invoke(method, args, total, payments, ok=True):
        payload = data(method, *args)
        action, read = f.send(owner, router, payload)
        frames = check_call(action, "CALL", router, pool, payload, ok=ok)
        movements = [frame for frame in frames if frame["type"] == "CALL"]
        for frame, a in zip(movements, payments, strict=True):
            assert frame["from"] == pool and frame["to"] == a and frame.get("output") == TRUE
            for child, (op, query) in zip(frame["calls"], attempted, strict=True):
                assert not check_call(child, op, a, pool, query, ok=False)
        assert not check_call(read, "STATICCALL", router, pool, data("totalShares"), "0x"+word(total))

    invoke("seed", (1000, 1400), 1000, assets)
    invoke("addLiquidity", (9, 20, 20), 1009, assets)
    invoke("removeLiquidity", (9, 0, 0), 1000, [*lp, x, y])
    invoke("sellX", (30, 999), 1000, [x], ok=False)
    invoke("sellX", (30, 0), 1000, [x, y])
    invoke("sellY", (40, 0), 1000, [y, x])


if __name__ == "__main__":
    from token_scope_fixture import run
    run(exercise, __doc__, client="LiquidityMarket", provider="LiquidityToken", local_pairs=False, optional=True)
