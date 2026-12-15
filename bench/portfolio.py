"""Compare Fixed Portfolio and ABI-matched clients using the same two live peers."""
from pathlib import Path
from tempfile import TemporaryDirectory

from collection import (MAX, ROOT, SOURCES, TRUE, Profile, TokenFixture, callback, canonical,
                        chain, check_call, create, deploy, digest, encode, execute, guard,
                        hexfile, isolated, package, relay, static_observation, suite, toolchain, word)
from fixed_token_fixture import TokenChain
from test_oracle_cache import callback as counter_callback


def token_callback(tags):
    # transferFrom tries both reads and the write. balanceOf nests index().
    return callback(dict(tags, stored=tags["index"], balance=tags["cash"], collect=tags["deposit"]))


PROFILE = Profile("Portfolio", "deposit", ("index", "cash"), token_callback)


def surface(abi):
    ctor, = (x for x in abi if x["type"] == "constructor")
    assert ctor["stateMutability"] == "nonpayable" and not ctor.get("outputs")
    assert [p["type"] for p in ctor["inputs"]] == ["address", "address"]
    assert canonical([x for x in abi if x != ctor]) == [
        ("function", "cash", (), ("uint256",), "view", None),
        ("function", "deposit", (("uint256", None),), (), "nonpayable", None),
        ("function", "index", (), ("uint256",), "view", None)]


class Peers(TokenFixture):
    """Reuse the transfer and approval checks without the one-asset constructor."""

    def __init__(self, rpc):
        TokenChain.__init__(self, rpc)
        signatures = [*PROFILE.abi, "count()", "increase(uint256)", "balanceOf(address)",
                      "transfer(address,uint256)", "transferFrom(address,address,uint256)",
                      "approve(address,uint256)", "allowance(address,address)",
                      "ERC20InsufficientAllowance(address,uint256,uint256)",
                      "ERC20InsufficientBalance(address,uint256,uint256)"]
        self.tags = {s.split("(")[0]: rpc.keccak(s.encode())[:10] for s in signatures}
        self.topics = {name: rpc.keccak((name+"(address,address,uint256)").encode())
                       for name in ("Approval", "Transfer")}
        with TemporaryDirectory() as tmp:
            source, native, abi, init, rt = package("Count", Path(tmp)/"Count", False, "fixed")
        assert canonical(abi) == [
            ("function", "count", (), ("uint256",), "view", None),
            ("function", "increase", (("uint256", None),), (), "nonpayable", None)]
        self.counter, cost = deploy(rpc, self.base, init, rt)
        self.count_info = dict(address=self.counter, deploy=cost, source_sha256=source,
                               native_decide_facts=native, init_sha256=digest(init), runtime_sha256=digest(rt))

        init, rt = (hexfile(ROOT / f"backend/token.{k}.hex") for k in ("creation", "runtime"))
        receipt = rpc.send(dict(self.base, data="0x"+init.hex()))
        self.token = receipt["contractAddress"]
        assert receipt["status"] == "0x1" and rpc.call("eth_getCode", self.token, "latest") == "0x"+rt.hex()
        self.token_info = dict(address=self.token, deploy=int(receipt["gasUsed"], 16),
                               init_sha256=digest(init), runtime_sha256=digest(rt))


def measure(f, init, runtime):
    rpc, tags, counter, token = f.rpc, f.tags, f.counter, f.token
    user, helper = rpc.call("eth_accounts")[1:3]
    base = {**f.base, "from": user}
    args = bytes.fromhex(encode((counter, token)))
    client, paid = deploy(rpc, f.base, init+args, runtime)
    gas, transient, entry, cases = {}, {}, {}, {}
    extra = rpc.query(dict(f.base, data="0x"+(init+args+b"\xff").hex()))
    assert extra in ((True, "0x"+runtime.hex()), (False, "0x"))
    for key, data, value in (("value", args, 1), ("dirtyCounter", b"\x01"+args[1:], 0),
                             ("dirtyToken", args[:32]+b"\x01"+args[33:], 0), ("short", args[:-1], 0)):
        tx = dict(f.base, data="0x"+(init+data).hex(), value=hex(value))
        gas["deploy."+key] = int(execute(rpc, tx, (False, "0x"))["gasUsed"], 16)

    def record(key, target, method, data, *, value=0, ok=True, output="0x", logs=(), **expected):
        tx = dict(base, to=target, data=data, value=hex(value))
        assert key not in cases
        cases[key] = dict(target=target, method=method, data=data, value=value, ok=ok, output=output,
                          logs=list(logs), **expected)
        if method == "deposit":
            static_observation(rpc, tx, helper, dict(mode="update", status=True, output="0x"), "guarded")
        assert rpc.query(tx) == (ok, output), (key, tx)
        trace = rpc.call("debug_traceCall", tx, "latest", {"disableStorage": True, "disableMemory": True})
        assert trace["failed"] != ok
        # Both reads follow Collection's external balance path, with different targets.
        transient[key] = guard(trace, "balance" if method in PROFILE.views else method, ok, PROFILE)
        if method:
            # Include all work before the first persistent read or lock
            # acquisition. This is an observable cut, not a dispatcher model.
            steps = trace["structLogs"]
            cut = next(step for step in steps if step["op"] in ("SLOAD", "TSTORE"))
            assert cut["depth"] == 1
            entry[key] = steps[0]["gas"] - cut["gas"]
        receipt = rpc.send(tx)
        assert (receipt["status"], chain.logs(receipt)) == (hex(int(ok)), list(logs)), (key, receipt)
        gas[key] = int(receipt["gasUsed"], 16)
        top = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        if value:
            assert top["error"] == "execution reverted" and top.get("output", "0x") == "0x"
            assert not top.get("calls")
            return []
        children = check_call(top, "CALL", user, target, data, output, ok)
        if target == client and children:
            # Require identical inner work across compilers independently of
            # differences in forwarded gas. This excludes CALL's own charge.
            frame, = children
            cases[key]["peer_gas"] = int(frame["gasUsed"], 16)
        return children

    def state(target, source, asset, last):
        rpc.check([("eth_getStorageAt", [target, hex(i), "latest"], "0x"+word(v))
                   for i, v in enumerate((source, asset, last))] +
                  [("eth_getBalance", [target, "latest"], "0x0")], "client slots")

    f.fund(user, 100)
    held = last = allowed = index = 0

    def balances():
        state(client, counter, token, last)
        rpc.check([("eth_call", [dict(to=token, data=tags[k]+encode(a)), "latest"], "0x"+word(n))
                   for k, a, n in (("balanceOf", (user,), 100-held), ("balanceOf", (client,), held),
                                   ("allowance", (user, client), allowed))] +
                  [("eth_call", [dict(to=addr, data=tags[k]), "latest"], "0x"+word(n))
                   for addr, k, n in ((counter, "count", index), (client, "index", index),
                                      (client, "cash", held))], "peer state")

    def views(key, delta=0, tail=""):
        nonlocal index
        if delta:
            execute(rpc, dict(f.base, to=counter, data=tags["increase"]+word(delta)), (True, "0x"))
            index += delta
        for method, target, query, result in (("index", counter, tags["count"], index),
                                              ("cash", token, tags["balanceOf"]+word(client), held)):
            reply = "0x"+word(result)
            child, = record(method+"."+key, client, method, tags[method]+tail, output=reply,
                            increase_before=delta if method == "index" else 0)
            assert not check_call(child, "STATICCALL", client, target, query, reply)
        balances()

    for length in range(36):
        data = (tags["deposit"]+word(1))[:2+2*length]
        assert rpc.query(dict(base, to=client, data=data)) == (False, "0x")
    views("empty")
    for key, approval, n in (("denied", None, 1), ("zero", 70, 0), ("first", None, 13),
                             ("same", None, 13), ("rewrite", None, 11), ("allowance", None, 34),
                             ("insufficient", MAX, 64), ("unlimited", None, 7), ("clear", None, 0)):
        if approval is not None:
            allowed = approval
            f.approve(user, client, allowed)
        error = None
        if n > allowed:
            error = tags["ERC20InsufficientAllowance"]+encode((client, allowed, n))
        elif n > 100-held:
            error = tags["ERC20InsufficientBalance"]+encode((user, 100-held, n))
        else:
            held += n
            last = n
            if allowed != MAX:
                allowed -= n
        payload = tags["deposit"]+word(n)+("cafe" if key == "rewrite" else "")
        logs = [] if error else [f.event("Transfer", user, client, n)]
        child, = record("deposit."+key, client, "deposit", payload, ok=not error, logs=logs, approval=approval,
                        last=last, held=held, allowance=allowed, reply=error or TRUE)
        assert not check_call(child, "CALL", client, token, tags["transferFrom"]+encode((user, client, n)),
                              error or TRUE, not error)
        balances()
        if key == "first":
            views("hit", 42)
    views("trailing", 7, "ff")
    for method in ("deposit", *PROFILE.views):
        payload = tags[method] + (word(9) if method == "deposit" else "")
        assert not record(method+".value", client, None, payload, value=1, ok=False)
        assert not record(method+".short", client, None, payload[:-2], ok=False)
    for key, payload in (("unknown", "0xffffffff"), ("empty", "0x")):
        assert not record(key, client, None, payload, ok=False)
    balances()

    # Unscored controls: substitute one service at a time, retaining the
    # real peer on the opposite side of a nested read.
    peer = create(rpc, f.deployer, token_callback(tags))
    probe, _ = deploy(rpc, f.base, init+bytes.fromhex(encode((counter, peer))), runtime)
    saved = 0
    modes = [("one", 1, 32), ("zero", 0, 32), ("two", 2, 32), ("wide", 257, 32), ("max", MAX, 32),
             ("empty", 1, 0), ("short", 256, 31), ("extra", 1, 33), ("long", 1, 64), ("revert", 1, 32)]
    for n, (key, value, size) in enumerate(modes, 40):
        reverted = key == "revert"
        setup = "0x"+encode((value, size, reverted))
        execute(rpc, dict(f.base, to=peer, data=setup), (True, "0x"))
        result = "0x"+encode((value, 0))[:2*size]
        ok = not reverted and result == TRUE
        log = dict(address=peer, topics=["0x"+word(0), "0x"+word(n)], data="0x")
        child, = record("callback."+key, probe, "deposit", tags["deposit"]+word(n), ok=ok,
                        logs=[log] if ok else [], setup=setup, reply=result)
        frames = check_call(child, "CALL", probe, peer, tags["transferFrom"]+encode((user, probe, n)),
                            result, not reverted)
        attempts = [("STATICCALL", tags[k]) for k in PROFILE.views] + [("CALL", tags["deposit"]+word(987))]
        for frame, (kind, payload) in zip(frames, attempts, strict=True):
            assert not check_call(frame, kind, peer, probe, payload, ok=False)
        if ok:
            saved = n
        assert rpc.call("eth_getStorageAt", peer, "0x3", "latest") == "0x"+word(saved)
        state(probe, counter, peer, saved)
        if key in ("one", "empty", "short", "extra", "long", "revert"):
            reply = "0x"+word(index)
            result = reply.ljust(2+2*size, "0")[:2+2*size]
            ok = not reverted and size == 32
            child, = record("nested.cash."+key, probe, "cash", tags["cash"], ok=ok,
                            output=result if ok else "0x", reply=result)
            nested, = check_call(child, "STATICCALL", probe, peer, tags["balanceOf"]+word(probe),
                                 result, not reverted)
            leaf, = check_call(nested, "STATICCALL", peer, probe, tags["index"], reply)
            assert not check_call(leaf, "STATICCALL", probe, counter, tags["count"], reply)

    oracle = create(rpc, f.deployer, counter_callback(tags["cash"]))
    index_probe, _ = deploy(rpc, f.base, init+bytes.fromhex(encode((oracle, token))), runtime)
    f.fund(index_probe, 3)
    for size in (32, 0, 31, 33, 64, 255):
        reverted = size == 255
        setup = "0x"+word(size)
        execute(rpc, dict(f.base, to=oracle, data=setup), (True, "0x"))
        result = "0x"+(word(99) if reverted else word(size+1).ljust(2*size, "0")[:2*size])
        ok = size == 32
        child, = record("nested.index."+str(size), index_probe, "index", tags["index"], ok=ok,
                        output=result if ok else "0x", setup=setup, reply=result)
        nested, = check_call(child, "STATICCALL", index_probe, oracle, tags["count"], result, not reverted)
        leaf, = check_call(nested, "STATICCALL", oracle, index_probe, tags["cash"], "0x"+word(3))
        assert not check_call(leaf, "STATICCALL", index_probe, token, tags["balanceOf"]+word(index_probe),
                              "0x"+word(3))
        state(index_probe, oracle, token, 0)
    balances()
    # A failed second deposit must undo the first. A successful pair
    # requires releasing the lock within the same transaction.
    router = create(rpc, f.deployer, relay(token, client, dict(tags, collect=tags["deposit"])))
    f.fund(router, 20)
    for n, ok in ((16, False), (6, True)):
        events = [f.event("Approval", router, client, 20), f.event("Transfer", router, client, 5),
                  f.event("Transfer", router, client, n)]
        approval, a, b = f.send(user, router, "0x"+encode((5, n)), ok=ok, logs=events if ok else [])
        assert not check_call(approval, "CALL", router, token, tags["approve"]+encode((client, 20)), TRUE)
        for frame, amount, success in ((a, 5, True), (b, n, ok)):
            child, = check_call(frame, "CALL", router, client, tags["deposit"]+word(amount), ok=success)
            reply = TRUE if success else tags["ERC20InsufficientAllowance"]+encode((client, 15, n))
            assert not check_call(child, "CALL", client, token, tags["transferFrom"]+encode((router, client, amount)),
                                  reply, success)
        state(client, counter, token, n if ok else last)
        rpc.check([("eth_call", [dict(to=token, data=tags[k]+encode(a)), "latest"], "0x"+word(v))
                   for k, a, v in (("balanceOf", (router,), 9 if ok else 20),
                                   ("balanceOf", (client,), held+(11 if ok else 0)),
                                   ("allowance", (router, client), 9 if ok else 0))], "paired deposits")
    return dict(client=client, deploy=paid, deploy_args=args.hex(), accepts_extra_constructor_byte=extra[0],
                mock_addresses=[peer, probe, oracle, index_probe, router], gas=gas,
                before_first_sload_or_tstore=entry, transient=transient), cases


def compare(rpc, path):
    f = Peers(rpc)
    builds = {tuple(hexfile(path/f"{k}.hex") for k in ("creation", "runtime")): ["fixed"]}
    expected = {s: f.tags[s.split("(")[0]][2:] for s in PROFILE.abi}
    for label, (init, rt, ids) in toolchain.builds("Portfolio", SOURCES, check_abi=surface):
        assert ids == expected, ids
        builds.setdefault((bytes.fromhex(init), bytes.fromhex(rt)), []).append(label)
    assert len({s for labels in builds.values() for s in labels}) == 18
    rows = []
    for (init, rt), labels in builds.items():
        print(" ".join(labels), flush=True)
        with isolated(rpc):
            row, cases = measure(f, init, rt)
        if not rows:
            history = cases
        else:
            assert cases == history and all(row[k] == rows[0][k] for k in ("client", "mock_addresses", "deploy_args"))
        rows.append(dict(labels=labels, init_bytes=len(init), runtime_bytes=len(rt),
                         init_sha256=digest(init), runtime_sha256=digest(rt), **row))
    return dict(users=rpc.call("eth_accounts")[:3], tags=f.tags, cases=history, counter=f.count_info,
                token=f.token_info, mock_runtime_sha256=[digest(token_callback(f.tags)),
                                                         digest(counter_callback(f.tags["cash"]))],
                measurements=rows, references={ext: digest((SOURCES/f"Portfolio.{ext}").read_bytes())
                                               for ext in ("sol", "lithe")})


if __name__ == "__main__":
    suite("Portfolio", ("deposit", "index", "cash"), surface, compare)
