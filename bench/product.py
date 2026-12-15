"""Gas and differential checks for two-token Fixed Product exchanges on Cancun."""
from pathlib import Path
from tempfile import TemporaryDirectory

from auto_compare import ROOT, digest
from collection import TRUE, check_call, create, encode, suite, word
from count_cache import deploy
from fixed_profile import SOURCES, canonical, static_observation
from run import MAX, chain, execute, hexfile, isolated, toolchain
from backend.generate import Image

VIEWS = ("reserveX", "reserveY")
WRITES = ("supply", "sellX", "sellY")
METHODS = WRITES + VIEWS
SIGNATURES = [m+"()" for m in VIEWS] + [m+"(uint256,uint256)" for m in WRITES]
TOKEN = ["transfer(address,uint256)", "transferFrom(address,address,uint256)", "balanceOf(address)",
         "approve(address,uint256)", "allowance(address,address)", "ERC20InsufficientAllowance(address,uint256,uint256)",
         "ERC20InsufficientBalance(address,uint256,uint256)"]
FUNDS = 10_000


def surface(abi):
    ctor, = (entry for entry in abi if entry["type"] == "constructor")
    assert ctor["stateMutability"] == "nonpayable" and not ctor.get("outputs")
    assert [p["type"] for p in ctor["inputs"]] == ["address", "address"]
    expected = [("function", m, (), ("uint256",), "view", None) for m in VIEWS]
    expected += [("function", m, (("uint256", None),)*2, (), "nonpayable", None) for m in WRITES]
    assert canonical([entry for entry in abi if entry != ctor]) == sorted(expected)


def callback(tags):
    """Configurable strict-reply control with read and write callbacks on both token legs."""
    img = Image()
    img.emit("SIZE 96 EQ @set JUMPI")
    for method in VIEWS:
        img.emit(f"{tags[method]} 0 STORE 32 0 4 28 CALLER 70000 STATICCALL POP")
    img.emit(f"""
        {tags['supply']} 0 STORE 0 32 STORE 0 64 STORE 0 0 68 28 0 CALLER 70000 CALL POP
        32 SIZE SUB LOAD DUP1 3 SSTORE 0 0 0 LOG2
        0 SLOAD 0 STORE 2 SLOAD @fail JUMPI 1 SLOAD 0 RETURN
        fail: DEST 1 SLOAD 0 REVERT
        set: DEST 0 LOAD 0 SSTORE 32 LOAD 1 SSTORE 64 LOAD 2 SSTORE STOP
    """)
    return img.link()


def guard(trace, method, ok, count):
    steps = [s for s in trace["structLogs"] if s["depth"] == 1 and
             s["op"] in ("TLOAD", "TSTORE", "CALL", "STATICCALL", "SSTORE")]
    ops = [s["op"] for s in steps]
    if method in WRITES:
        assert ops == ["TLOAD", "TSTORE"] + ["CALL"]*count + (["SSTORE", "SSTORE", "TSTORE"] if ok else []), ops
        slot = steps[0]["stack"][-1]
        assert steps[1]["stack"][-1] == slot and int(steps[1]["stack"][-2], 16) == 1
        if ok:
            assert steps[-1]["stack"][-1] == slot and int(steps[-1]["stack"][-2], 16) == 0
    elif method in VIEWS:
        assert ops == ["TLOAD"]
    else:
        assert ops in ([], ["TLOAD"])
    return sum(s["gasCost"] for s in steps if s["op"].startswith("T"))


def measure(rpc, tags, coins, init, rt, *, extra_calls=None):
    owner, user, helper = rpc.call("eth_accounts")[:3]
    base = {"from": owner, "gas": hex(1_000_000)}
    args = bytes.fromhex(encode(coins))
    client, paid = deploy(rpc, base, init+args, rt)
    extra = rpc.query(dict(base, data="0x"+(init+args+b"\xff").hex()))
    assert extra in ((True, "0x"+rt.hex()), (False, "0x"))
    gas, transient, cases = {}, {}, {}
    for label, data, value in [("value", args, 1), ("short", args[:-1], 0),
                               ("dirtyX", b"\x01"+args[1:], 0), ("dirtyY", args[:32]+b"\x01"+args[33:], 0)]:
        tx = dict(base, data="0x"+(init+data).hex(), value=hex(value))
        gas["deploy."+label] = int(execute(rpc, tx, (False, "0x"))["gasUsed"], 16)

    def record(key, target, method, payload, *, ok=True, output="0x", logs=(), value=0, **details):
        assert key not in cases
        tx = dict(base, to=target, data=payload, value=hex(value))
        tx["from"] = user
        cases[key] = dict(target=target, method=method, data=payload, ok=ok, output=output, value=value, **details)
        if method:
            mode = "view" if method in VIEWS else "update"
            static_observation(rpc, tx, helper, dict(mode=mode, status=True, output=output), "guarded")
        assert rpc.query(tx) == (ok, output), (key, tx, rpc.query(tx))
        trace = rpc.call("debug_traceCall", tx, "latest", {"disableStorage": True, "disableMemory": True})
        assert trace["failed"] != ok
        receipt = rpc.send(tx)
        assert (receipt["status"], chain.logs(receipt)) == (hex(int(ok)), list(logs)), (key, receipt)
        gas[key] = int(receipt["gasUsed"], 16)
        top = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        assert top.get("output", "0x") == output and top.get("error") == (None if ok else "execution reverted")
        frames = top.get("calls", [])
        transient[key] = guard(trace, method, ok, len(frames))
        return frames

    def state(target, assets, reserves):
        rpc.check([("eth_getStorageAt", [target, hex(i), "latest"], "0x"+word(n))
                   for i, n in enumerate([*assets, *reserves])] +
                  [("eth_call", [dict(to=target, data=tags[m]), "latest"], "0x"+word(n))
                   for m, n in zip(VIEWS, reserves, strict=True)] +
                  [("eth_getBalance", [target, "latest"], "0x0")], "pool")

    balances, allowances = [0, 0], [0, 0]
    topics = {m: rpc.keccak(f"{m}(address,address,uint256)".encode()) for m in ("Transfer", "Approval")}

    def event(coin, name, src, dst, n):
        return dict(address=coin, topics=[topics[name], "0x"+word(src), "0x"+word(dst)], data="0x"+word(n))

    def setup(i, n, approve=False):
        sender, method = (user, "approve") if approve else (owner, "transfer")
        dest, log = (client, "Approval") if approve else (user, "Transfer")
        tx = dict(base, to=coins[i], data=tags[method]+encode((dest, n)))
        tx["from"] = sender
        assert rpc.query(tx) == (True, TRUE)
        receipt = rpc.send(tx)
        assert receipt["status"] == "0x1" and chain.logs(receipt) == [event(coins[i], log, sender, dest, n)]
        if approve:
            allowances[i] = n

    def validate():
        state(client, coins, balances)
        rpc.check([("eth_call", [dict(to=coin, data=tags[k]+encode(args)), "latest"], "0x"+word(n))
                   for i, coin in enumerate(coins) for k, args, n in
                   [("balanceOf", (user,), FUNDS-balances[i]), ("balanceOf", (client,), balances[i]),
                    ("allowance", (user, client), allowances[i])]], "ERC-20")

    def views(label):
        for i, method in enumerate(VIEWS):
            assert not record(method+"."+label, client, method, tags[method], output="0x"+word(balances[i]))
        validate()

    def trade(method, label, n, limit, *, approve=(), tail=""):
        for i, amount in approve:
            setup(i, amount, True)
        # Unbounded integers, with the source program's explicit word checks.
        if method == "supply":
            legs = [(0, True, n), (1, True, limit)]
        else:
            i = int(method == "sellY")
            a, b = balances[i], balances[1-i]
            dy = n*b//(a+n) if a+n else 0
            accepted = a+n <= MAX and n*b <= MAX and dy > 0 and limit <= dy
            legs = [(i, True, n), (1-i, False, dy)] if accepted else []
        after, budget = balances.copy(), allowances.copy()
        logs, calls = [], []
        error = None
        for i, pull, amount in legs:
            src, dst = (user, client) if pull else (client, user)
            data = tags["transferFrom"]+encode((src, dst, amount)) if pull else tags["transfer"]+encode((dst, amount))
            if pull and amount > budget[i]:
                error = tags["ERC20InsufficientAllowance"]+encode((client, budget[i], amount))
            elif pull and amount > FUNDS-after[i]:
                error = tags["ERC20InsufficientBalance"]+encode((user, FUNDS-after[i], amount))
            calls.append((coins[i], data, error or TRUE, not error))
            if error:
                break
            logs.append(event(coins[i], "Transfer", src, dst, amount))
            if pull and budget[i] != MAX:
                budget[i] -= amount
            after[i] += amount if pull else -amount
        ok = bool(legs) and not error
        if ok:
            assert method == "supply" or after[0]*after[1] >= balances[0]*balances[1]
            balances[:], allowances[:] = after, budget
        frames = record(method+"."+label, client, method, tags[method]+encode((n, limit))+tail,
                        ok=ok, logs=logs if ok else [], approvals=approve, calls=calls,
                        reserves=balances.copy(), allowance=allowances.copy())
        for frame, call in zip(frames, calls, strict=True):
            assert not check_call(frame, "CALL", client, *call)
        validate()

    for i in range(2):
        setup(i, FUNDS)
    views("empty")
    trade("sellX", "zeroDenominator", 0, 0)
    trade("sellY", "emptyOutput", 10, 0)
    trade("supply", "deniedX", 10, 20)
    trade("supply", "deniedY", 10, 20, approve=[(0, 1500)])
    trade("supply", "first", 1000, 2000, approve=[(1, 2500)])
    trade("supply", "second", 101, 200, tail="cafe")
    trade("supply", "zero", 0, 0)
    for i, method in enumerate(("sellX", "sellY")):
        amount = 73
        quote = amount*balances[1-i]//(balances[i]+amount)
        trade(method, "minimum", amount, quote+1)
        trade(method, "exact", amount, quote)
        trade(method, "tail", 51, 1, tail="ff00")
        trade(method, "denied", 300, 1)
        trade(method, "unlimited", 300, 1, approve=[(i, MAX)])
        trade(method, "balance", FUNDS+1, 1)
        trade(method, "overflowAdd", MAX, 0)
        trade(method, "overflowMul", MAX//2, 0)
    trade("sellY", "roundedToZero", 1, 0)
    views("after")
    for method in METHODS:
        payload = tags[method] + (encode((11, 0)) if method in WRITES else "")
        assert not record(method+".value", client, None, payload, value=1, ok=False)
        assert not record(method+".short", client, None, payload[:-2], ok=False)
    for name, payload in [("unknown", "0xffffffff"), ("empty", "0x")]:
        assert not record(name, client, None, payload, ok=False)
    validate()
    if extra_calls is not None:
        extra_calls(trade, views)
    probes = [create(rpc, owner, callback(tags)) for _ in coins]
    probe, _ = deploy(rpc, base, init+bytes.fromhex(encode(probes)), rt)
    controls(rpc, base, user, tags, probes, probe, record, state)
    return dict(client=client, deploy=paid, accepts_extra_constructor_byte=extra[0], probe=probe, callbacks=probes,
                gas=gas, transient=transient), cases


def controls(rpc, base, user, tags, peers, probe, record, state):
    """Synthetic controls include post-call overflow and second-leg rollback."""
    last, reserves = [0, 0], [0, 0]
    bad = [("zero", 0, 32), ("two", 2, 32), ("wide", 257, 32), ("empty", 1, 0),
           ("short", 256, 31), ("extra", 1, 33), ("long", 1, 64), ("revert", 1, 32)]
    modes = [("seed", 1, 32, 1)] + [(k, v, n, i) for i in (0, 1) for k, v, n in bad]
    modes.extend((k, 1, 32, 1) for k in ("swap", "toMax", "overflow"))
    for name, value, size, index in modes:
        setup = ["0x"+encode((1, 32, 0))]*2
        setup[index] = "0x"+encode((value, size, name == "revert"))
        for peer, data in zip(peers, setup, strict=True):
            execute(rpc, dict(base, to=peer, data=data), (True, "0x"))
        out = "0x"+encode((value, 0))[:size*2]
        acknowledged = out == TRUE and name != "revert"
        supply = name in ("seed", "toMax", "overflow")
        method = "supply" if supply else "sellX"
        n = MAX-reserves[0] if name == "toMax" else (1 if name == "overflow" else (10 if supply else 13))
        amount = 30 if supply else n*reserves[1]//(n+reserves[0])
        data = tags[method]+encode((n, amount))
        after = [reserves[0]+n, reserves[1]+(amount if supply else -amount)]
        ok = acknowledged and max(after) <= MAX
        logs = [dict(address=peer, topics=["0x"+word(0), "0x"+word(k)], data="0x")
                for peer, k in zip(peers, (n, amount), strict=True)]
        key = name if acknowledged else ("first." if index == 0 else "second.") + name
        frames = record("probe."+key, probe, method, data, ok=ok, logs=logs if ok else [], setup=setup, reply=out)
        attempts = [("STATICCALL", tags[k]) for k in VIEWS] + [("CALL", tags["supply"]+encode((0, 0)))]
        first = tags["transferFrom"]+encode((user, probe, n))
        second = tags["transferFrom"]+encode((user, probe, amount)) if supply else tags["transfer"]+encode((user, amount))
        for i, frame in enumerate(frames):
            nested = check_call(frame, "CALL", probe, peers[i], (first, second)[i],
                                out if i == index else TRUE, i != index or name != "revert")
            for attempt, (kind, payload) in zip(nested, attempts, strict=True):
                assert not check_call(attempt, kind, peers[i], probe, payload, ok=False)
        assert len(frames) == (2 if acknowledged else index+1)
        if ok:
            reserves, last = after, [n, amount]
        state(probe, peers, reserves)
        for peer, amount in zip(peers, last, strict=True):
            assert rpc.call("eth_getStorageAt", peer, "0x3", "latest") == "0x"+word(amount)


def references():
    """Compile a shared Solidity prefix with both orders of token-address reads."""
    lazy = (SOURCES / "Product.sol").read_text()
    prefix, sep, _ = lazy.partition("    function sell(")
    assert sep and lazy.count(sep) == 1
    eager = prefix + (SOURCES / "ProductEager.sol.part").read_text()
    lithe = (SOURCES / "Product.lithe").read_text()
    return dict(lazy=lazy, eager=eager, lithe=lithe)


def candidates(refs):
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        (folder / "Product.lithe").write_text(refs["lithe"])
        for order in ("lazy", "eager"):
            (folder / "Product.sol").write_text(refs[order])
            for label, image in toolchain.builds("Product", folder, check_abi=surface):
                if label.startswith("lithe/"):
                    if order == "lazy":
                        compiled = image
                        yield label, image
                    else:
                        assert image == compiled
                else:
                    yield label + "/" + order, image


def compare(rpc, path, *, extra=None, extra_calls=None):
    assert rpc.call("anvil_nodeInfo")["hardFork"] == "Cancun"
    tags = {s.split("(")[0]: rpc.keccak(s.encode())[:10] for s in SIGNATURES + TOKEN}
    expected = {s: tags[s.split("(")[0]][2:] for s in SIGNATURES}
    builds = {tuple(hexfile(path / f"{k}.hex") for k in ("creation", "runtime")): ["fixed"]}
    refs = references()
    for label, (init, rt, ids) in candidates(refs):
        assert ids == expected
        builds.setdefault((bytes.fromhex(init), bytes.fromhex(rt)), []).append(label)
    assert len({label for group in builds.values() for label in group}) == 34
    if extra:
        assert builds.keys().isdisjoint(extra)
        builds.update(extra)

    users = rpc.call("eth_accounts")[:3]
    token = {k: hexfile(ROOT / f"backend/token.{k}.hex") for k in ("creation", "runtime")}
    coins = []
    for _ in range(2):
        receipt = rpc.send({"from": users[0], "gas": hex(1_000_000), "data": "0x"+token["creation"].hex()})
        addr = receipt["contractAddress"]
        assert receipt["status"] == "0x1" and rpc.call("eth_getCode", addr, "latest") == "0x"+token["runtime"].hex()
        coins.append(addr)
    rows = []
    for (init, rt), labels in builds.items():
        print(" ".join(labels), flush=True)
        with isolated(rpc):
            row, cases = measure(rpc, tags, coins, init, rt, extra_calls=extra_calls)
        if not rows:
            history = cases
        else:
            assert cases == history and all(row[k] == rows[0][k] for k in ("client", "probe", "callbacks"))
        rows.append(dict(labels=labels, init_bytes=len(init), runtime_bytes=len(rt),
                         init_sha256=digest(init), runtime_sha256=digest(rt), **row))
    return dict(users=users, tags=tags, cases=history, peers=coins, peer_sha256={k: digest(v) for k, v in token.items()},
                mock_runtime_sha256=digest(callback(tags)), measurements=rows,
                references={k: digest(v.encode()) for k, v in refs.items()})


if __name__ == "__main__":
    suite("Product", METHODS, surface, compare)
