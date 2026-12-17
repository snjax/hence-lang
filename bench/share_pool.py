"""Transferable LP shares and scoped allowances on the PoolShares history."""
import json

from allowance_fixture import encode, word
from fixed_token_fixture import TRUE, TokenChain, check_call
from run import MAX
from test_share_pool_evm import ALLOWANCE, APPROVE
import test_pool_shares_evm as pool

VIEWS = {**pool.VIEWS, "allowance": 2}
MOVES = {"transfer": 2, "approve": 2, "transferFrom": 3}
METHODS = {**pool.METHODS, "allowance": 2, **MOVES}
PUBLIC = {**pool.PUBLIC, "allowance": ALLOWANCE, "approve": APPROVE, "transfer": pool.SEND, "transferFrom": pool.PULL}


def requests(history):
    """Keep all direct, timed pool calls in the --pair-scope input format."""
    rows = [{"from": tx["from"], "data": tx["data"], "value": tx.get("value", 0)}
            for method, _, tx, *_ in history if method in METHODS]
    return json.dumps(rows, indent=2) + "\n"


def reference(sources, ext, *, strict):
    """Keep the complete liquidity and exchange implementation shared with PoolShares."""
    base = (sources / f"PoolShares.{ext}").read_text()
    extra = (sources / f"SharePool.{ext}.part").read_text()
    if strict:
        if ext == "sol":
            guard = "external returns (bool) {\n        require(locked == 0);"
            store = '        assembly ("memory-safe") { tstore(0, 0) }'
        else:
            guard = ": bool raises forwarded is {\n  check(not transient.guard.locked);"
            store = "  transient.guard.locked := false;"
        # approve unconditionally writes the allowance. Only the transfers
        # need an early static trap before a failing debit or allowance check.
        head, transfers = extra.split("function move(")
        assert head.count(guard) == 1 and transfers.count(guard) == 2
        extra = head + "function move(" + transfers.replace(guard, guard + "\n" + store)
    if ext == "sol":
        assert base.count("contract PoolShares {") == 1
        return base.replace("contract PoolShares {", "contract SharePool {").replace(
            "    constructor(", extra + "\n    constructor(")
    storage = "shares : map(address, uint);"
    assert ext == "lithe" and base.count(storage) == 1
    return base.replace(storage, storage + " limits : map(address, map(address, uint));") + "\n" + extra


def direct_limits(sources, direct):
    """Use the same one-hash, tagged key on the Solidity direct-balance layout."""
    extra = (sources / "SharePool.pair.sol.part").read_text()
    decl = "    mapping(address => mapping(address => uint256)) private limits;\n"
    assert direct.count(decl) == 1
    direct = direct.replace(decl, extra)
    for a, b in (("owner", "spender"), ("owner", "msg.sender"), ("msg.sender", "spender")):
        direct = direct.replace(f"limits[{a}][{b}]", f"limit({a}, {b}).amount")
    assert "limits[" not in direct
    return direct


def exercise(rpc, package, *, history_only):
    # Reuse all 34 PoolShares calls. Alice owns all 37 shares after the second seed.
    pool.exercise(rpc, package, history_only=history_only)
    market = rpc.market
    _, _, creation, *_ = next(row for row in rpc.history if row[0] == "create")
    assets = ["0x"+creation["data"][i+24:i+64] for i in (2, 66)]
    transfers(rpc, market, assets)


def transfers(rpc, market, assets):
    """Continue the existing deployment after Alice's second seed."""
    actors = owner, alice, spender = rpc.call("eth_accounts")[:3]
    f = TokenChain(rpc)
    shares = {owner: 0, alice: 37, spender: 0}
    limits = {(a, b): 0 for a in actors for b in actors}
    tags = {name: rpc.keccak(sig.encode())[:10] for name, sig in PUBLIC.items()}
    topics = {name: rpc.keccak((name+"(address,address,uint256)").encode()) for name in ("Transfer", "Approval")}

    def payload(name, *args):
        return tags[name]+encode(args)

    def log(token, event, src, dst, n):
        return dict(address=token, topics=[topics[event], "0x"+word(src), "0x"+word(dst)], data="0x"+word(n))

    def state(label, *, empty=False):
        assert sum(shares.values()) == (0 if empty else 37)
        reads = [(market, payload("totalShares"), sum(shares.values()))]
        reads.extend((market, payload("balanceOf", u), n) for u, n in shares.items())
        reads.extend((market, payload("allowance", u, v), n) for (u, v), n in limits.items())
        reads.extend((a, payload("balanceOf", market), 0 if empty else n)
                     for a, n in zip(assets, (37, 41), strict=True))
        rpc.check([("eth_call", [{"to": dst, "data": data}, "latest"], "0x"+word(n)) for dst, data, n in reads], label)

    def approve(src, dst, n):
        assert not f.send(src, market, payload("approve", dst, n), reply=TRUE,
                          logs=[log(market, "Approval", src, dst, n)])
        limits[src, dst] = n
        state(("approve", src, dst, n))

    def allowance(src, dst):
        assert not f.send(owner, market, payload("allowance", src, dst), reply="0x"+word(limits[src, dst]))

    def move(src, dst, n, *, by=None):
        cap = MAX if by is None else limits[src, by]
        ok = n <= shares[src] and n <= cap
        data = payload("transfer", dst, n) if by is None else payload("transferFrom", src, dst, n)
        assert not f.send(src if by is None else by, market, data, ok=ok, reply=TRUE if ok else "0x",
                          logs=[log(market, "Transfer", src, dst, n)] if ok else [])
        if ok:
            shares[src] -= n
            shares[dst] += n
            if by is not None and cap != MAX:
                limits[src, by] -= n
        state(("move", src, dst, n, by))

    state("second seed")
    allowance(alice, spender)
    move(alice, alice, 37)
    move(alice, alice, 38)
    move(alice, owner, 7)
    move(alice, owner, 0, by=spender)
    move(alice, owner, 1, by=spender)
    approve(alice, spender, 15)
    approve(alice, spender, 12)
    approve(owner, spender, 10)
    move(owner, alice, 8, by=spender)  # Sufficient allowance, insufficient balance.
    move(alice, owner, 13, by=spender)
    move(alice, alice, 3, by=spender)
    allowance(alice, spender)
    move(alice, owner, 9, by=spender)
    move(alice, owner, 1, by=spender)
    approve(owner, spender, 0)
    approve(alice, spender, MAX)
    move(alice, owner, MAX, by=spender)
    move(alice, owner, 21, by=spender)
    allowance(alice, spender)
    assert shares[owner] == 37 and limits[alice, spender] == MAX
    assert not f.send(alice, market, payload("removeLiquidity", 1, 0, 0), ok=False)
    state("former owner denied")

    # The recipient can redeem the entire pool. Reopen it at the same reserves
    # for the arithmetic probes shared with PoolShares.
    for method, user, src, dst in (("removeLiquidity", owner, market, owner), ("seed", alice, alice, market)):
        exit_pool = method == "removeLiquidity"
        args = (37, 37, 41) if exit_pool else (37, 41)
        payments = list(zip(assets, (37, 41), strict=True))
        calls = f.send(user, market, payload(method, *args),
                       logs=[log(a, "Transfer", src, dst, n) for a, n in payments])
        if exit_pool:
            for read, (a, n) in zip(calls[:2], payments, strict=True):
                assert not check_call(read, "STATICCALL", market, a, payload("balanceOf", market), "0x"+word(n))
            calls = calls[2:]
        for call, (a, n) in zip(calls, payments, strict=True):
            data = payload("transfer", dst, n) if exit_pool else payload("transferFrom", src, dst, n)
            assert not check_call(call, "CALL", market, a, data, TRUE)
        shares[user] = 0 if exit_pool else 37
        state(method, empty=exit_pool)


def local_controls(env, deploy, data, market, *, strict):
    """Probe the four extra entry points while an actual seed holds the lock."""
    from allowance_fixture import create
    from backend.generate import Image

    # Explicitly check the off-history difference under STATICCALL. No LP
    # shares belong to this fresh relay, so a regular transfer would revert.
    relay = Image()
    relay.emit(f"0 LOAD 0 STORE 32 LOAD 32 STORE 64 LOAD 64 STORE 0 0 SIZE 0 {market} 50000 STATICCALL POP STOP")
    receiver = create(env.rpc, env.deployer, relay.link())

    def static(payload, *, trap):
        failed, = env.send(env.deployer, receiver, payload)
        assert (failed["type"], failed["from"], failed["to"], failed["input"]) == ("STATICCALL", receiver, market, payload)
        assert failed["error"] == ("StateChangeDuringStaticCall" if trap else "execution reverted")
        assert int(failed["gas"], 16) == 50000 and (int(failed["gasUsed"], 16) == 50000) == trap
        assert failed.get("output", "0x") == "0x" and not failed.get("calls")

    static(data("transfer", 0, 1), trap=strict)
    # Both a zero-to-zero approval and a real change must trap, while a
    # malformed argument must still revert in the ABI decoder before writing.
    grant = data("approve", env.deployer, 1)
    static(grant, trap=True)
    static(data("approve", env.deployer, 0), trap=True)
    static(grant[:-2], trap=False)
    static(data("approve", 2**160, 1), trap=False)

    # A zero transfer works even for a caller without shares or allowance.
    # Check it separately so that an unrelated failure cannot hide a missing lock.
    peer = Image()
    attempted = []
    for name in ("allowance", *MOVES):
        for i in range(METHODS[name]):
            peer.emit(f"0 {32*(i+1)} STORE")
        opcode = "STATICCALL" if name == "allowance" else "CALL"
        value = "" if opcode == "STATICCALL" else "0"
        peer.emit(f"{data(name)} 0 STORE 0 0 {4+32*METHODS[name]} 28 {value} CALLER 100000 {opcode} POP")
        attempted.append((opcode, data(name, *([0]*METHODS[name]))))
        for i, kind in enumerate(PUBLIC[name].partition("(")[2][:-1].split(",")):
            if kind == "address":
                args = [0]*METHODS[name]
                args[i] = 2**160
                assert not env.send(env.deployer, market, data(name, *args), ok=False)
    peer.emit("1 0 STORE 32 0 RETURN")
    rt = peer.link()
    tokens = [create(env.rpc, env.deployer, rt) for _ in range(2)]
    pool_addr = deploy(tokens)
    for opcode, payload in attempted:
        assert env.rpc.query(dict(env.base, to=pool_addr, data=payload)) == (
            True, "0x"+word(0) if opcode == "STATICCALL" else TRUE)
    calls = env.send(env.deployer, pool_addr, data("seed", 37, 41))
    for frame, asset, n in zip(calls, tokens, (37, 41), strict=True):
        probes = check_call(frame, "CALL", pool_addr, asset, data("transferFrom", env.deployer, pool_addr, n), TRUE)
        for probe, (opcode, payload) in zip(probes, attempted, strict=True):
            assert not check_call(probe, opcode, asset, pool_addr, payload, ok=False)
