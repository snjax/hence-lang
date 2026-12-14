"""Replay both complete V1 markets from CREATE on a fresh Cancun Anvil."""
import argparse
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import sys

from v1_exchange import QUOTES, REVERT, SUPPLY, VIEWS, event
from inventory import raw
from v1_lp import EXCHANGE, METADATA, STATES, WRITES, Ledger, address, calldata, operation_list, storage_keys
from run import MAX, chain, check_gas_schedule, hexfile, isolated, toolchain, word

sys.path.insert(0, str(toolchain.ROOT / "backend"))
from exchange_price import quote
from generate import Image, push
from lp import creation


OUT = Path(__file__).resolve().parent / "results/v1-market"
FUTURE = 1 << 40
ETH = 10**18
UNIT = 10**15
OK = True, "0x"
ROUTES = ("tokenToToken", "tokenToExchange")


def init(runtime):
    return creation({"slots": [], "initial": []}, {}, runtime)


def factory(selectors, tokens, pools):
    """Immutable two-entry lookup and a setup(address) forwarder to the matching pool."""
    a, b = tokens
    x, y = pools
    image = Image()
    image.emit("36 SIZE EQ ISZERO VALUE OR @fail JUMPI")
    image.emit(f"0 LOAD 224 SHR 4 LOAD DUP1 {a} EQ {x} MUL SWAP1 {b} EQ {y} MUL OR SWAP1")
    image.emit(f"DUP1 {selectors['getExchange']} EQ @reply JUMPI")
    image.emit(f"{selectors['setup']} EQ ISZERO @fail JUMPI DUP1 ISZERO @fail JUMPI")
    image.emit("0 LOAD 0 STORE 4 LOAD 4 STORE 0 0 36 0 0 DUP6 GAS CALL ISZERO @fail JUMPI STOP")
    image.emit("reply: DEST POP 0 STORE 32 0 RETURN fail: DEST 0 0 REVERT")
    rt = image.link()
    return init(rt), rt


def images(rpc):
    upstream = EXCHANGE / "upstream"
    origin = json.loads((EXCHANGE / "results.json").read_text())["upstream"]
    for name, digest in origin["sha256"].items():
        assert hashlib.sha256((upstream / name).read_bytes()).hexdigest() == digest, name
    abi = json.loads((upstream / "uniswap_exchange.json").read_text())
    selectors = {}
    named, events = [], []
    for item in abi:
        key = item["name"]
        assert key not in selectors
        sig = key + "(" + ",".join(x["type"] for x in item["inputs"]) + ")"
        digest = rpc.keccak(sig.encode())
        if item["type"] == "event":
            indexed = [x["indexed"] for x in item["inputs"]]
            assert indexed == [True, True, key not in ("Transfer", "Approval")] and not item["anonymous"]
            events.append(key)
            selectors[key] = digest
        elif key == "__default__":
            assert item["payable"] and not item["inputs"] and not item["outputs"]
        else:
            assert item["type"] == "function"
            assert item["payable"] == (key.startswith("ethToToken") or key == "addLiquidity")
            assert item["constant"] == (key in VIEWS + QUOTES + ("balanceOf", "allowance"))
            outputs = {
                "setup": [], "removeLiquidity": ["uint256", "uint256"],
                "name": ["bytes32"], "symbol": ["bytes32"],
                "factoryAddress": ["address"], "tokenAddress": ["address"],
            }
            assert [x["type"] for x in item["outputs"]] == outputs.get(
                key, ["bool" if key in WRITES else "uint256"])
            named.append(key)
            selectors[key] = digest[:10]
    assert (len(named), len(events), len(abi), len(set(selectors.values()))) == (34, 6, 41, 40)
    selectors.update(receive="0x", getExchange=rpc.keccak(b"getExchange(address)")[:10])
    v1 = hexfile(upstream / "exchange.txt"), hexfile(EXCHANGE / "original.hex")
    token = tuple(hexfile(toolchain.ROOT / f"backend/token.{stage}.hex") for stage in ("creation", "runtime"))
    return v1, token, dict(origin=origin, selectors=selectors, methods=named, events=events)


def proposal():
    import market
    code, _, _ = market.runtime()
    pair = init(code), code
    for stage, actual in zip(("creation", "runtime"), pair, strict=True):
        path = toolchain.ROOT / f"backend/market.{stage}.hex"
        if path.exists():
            assert hexfile(path) == actual, path
    return pair


def balance(rpc, owner):
    return int(rpc.call("eth_getBalance", address(owner), "latest"), 16)


def deployed(rpc, creator, info, label, image):
    boot, rt = image
    tx = {"from": address(creator), "data": "0x"+boot.hex(), "gas": hex(6_000_000)}
    assert rpc.query(tx) == (True, "0x"+rt.hex())
    receipt = rpc.send(tx)
    addr = receipt["contractAddress"]
    assert receipt["status"] == "0x1" and rpc.call("eth_getCode", addr, "latest") == "0x"+rt.hex()
    logs = []
    if label.startswith("token"):
        logs = [event(addr, info["selectors"]["Transfer"], 0, creator, SUPPLY)]
    assert chain.logs(receipt) == logs
    info["deployed"][label] = dict(address=addr, gas=int(receipt["gasUsed"], 16),
        creationBytes=len(boot), runtimeBytes=len(rt), creationSHA256=hashlib.sha256(boot).hexdigest(),
        runtimeSHA256=hashlib.sha256(rt).hexdigest())
    return int(addr, 16)


def result(*values):
    return True, "0x" + "".join(word(n).hex() for n in values)


def children(trace):
    """Normalize the complete nested call tree, excluding gas fields for comparison."""
    for sub in trace.get("calls", ()):
        assert sub["from"] == trace["to"]
        yield (sub["type"], sub["from"], sub["to"], sub.get("input", "0x"),
               int(sub.get("value", "0x0"), 16), sub.get("error"), sub.get("output", "0x"))
        yield from children(sub)


def error(expected):
    return None if expected[0] else "execution reverted"


class Market:
    def __init__(self, rpc, info, token, exchange):
        self.rpc, self.s, self.info = rpc, info["selectors"], info
        self.users = a, b, c = [int(x, 16) for x in info["users"]]
        info["deployed"] = {}
        self.t, self.p = [[deployed(rpc, a, info, prefix+tag, pair) for tag in "AB"]
                          for prefix, pair in (("token", token), ("pool", exchange))]
        self.f = deployed(rpc, a, info, "registry", factory(self.s, self.t, self.p))
        self.eth = {x: balance(rpc, x) for x in (a, b, c, self.f, *self.p, *self.t)}
        assert len(self.eth) == 8 and not any(self.eth[x] for x in (self.f, *self.p, *self.t))
        assert int(rpc.call("eth_getTransactionCount", address(a), "latest"), 16) == 5
        self.erc = [{x: SUPPLY if a == x else 0 for x in self.eth} for _ in self.t]
        self.allowance = [{(x, y): 0 for x in self.users for y in self.p} for _ in self.t]
        self.lp = [Ledger(STATES["empty"], dict(alice=a, bob=b, carol=c, zero=0, pool=p)) for p in self.p]
        self.ready = [False, False]
        self.rows, self.logs, self.calls, self.events = [], [], [], set()
        self.evidence, self.probes = [], {}
        abi = json.loads((EXCHANGE / "upstream/uniswap_exchange.json").read_text())
        self.methods = {m["name"]: m for m in abi if m["name"] in info["methods"]}
        self.token_slots = {("balanceOf", (x,)): rpc.keccak(word(x)+word(0)) for x in self.eth}
        for owner in self.users:
            root = bytes.fromhex(rpc.keccak(word(owner)+word(1))[2:])
            for spender in self.p:
                self.token_slots["allowance", (owner, spender)] = rpc.keccak(word(spender)+root)
        assert len(set(self.token_slots.values())) == len(self.token_slots)

    def verify(self, case):
        reads = [("eth_getBalance", [address(owner), "latest"], hex(n)) for owner, n in self.eth.items()]

        def view(target, name, args, expected):
            tx = {"to": address(target), "data": calldata(self.s, name, args)}
            reads.append(("eth_call", [tx, "latest"], raw(expected)))
            slot = self.slots.get(target, {}).get((name, args))
            if slot is not None:
                reads.append(("eth_getStorageAt", [address(target), slot, "latest"], raw(expected)))

        view(self.f, "getExchange", (0,), 0)
        for i, p in enumerate(self.p):
            t = self.t[i]
            assert sum(self.erc[i].values()) == SUPPLY
            assert sum(self.lp[i].bal.values()) == self.lp[i].supply
            view(self.f, "getExchange", (t,), p)
            view(t, "totalSupply", (), SUPPLY)
            for key, n in self.erc[i].items():
                view(t, "balanceOf", (key,), n)
            for pair, n in self.allowance[i].items():
                view(t, "allowance", pair, n)
            view(p, "factoryAddress", (), self.f if self.ready[i] else 0)
            view(p, "tokenAddress", (), t if self.ready[i] else 0)
            for name, args, n in self.lp[i].reads():
                view(p, name, args, n if self.ready[i] or name not in METADATA else 0)
        self.rpc.check(reads, case)

    def sub(self, src, dst, method, args, expected, value=0, *, static=False):
        self.calls.append(("STATICCALL" if static else "CALL", address(src), address(dst),
                           calldata(self.s, method, args), value, error(expected), expected[1]))

    def probe(self, name, tx, expected):
        """Vary one successful call per selector with no persisted changes."""
        m = self.methods[name]
        data = tx["data"]
        assert len(data) == 10 + 64*len(m["inputs"])
        assert len(expected[1]) == 2 + 64*len(m["outputs"])
        observations = self.probes[name] = {}
        observations["trailing"] = self.rpc.query(dict(tx, data=data+"abff"))
        assert observations["trailing"] == expected
        observations["short"] = self.rpc.query(dict(tx, data=data[:-2]))
        if not self.historical:
            assert observations["short"] == REVERT, (name, observations)
        if not m["payable"]:
            observations["value"] = self.rpc.query(dict(tx, value="0x1"))
            assert observations["value"] == REVERT
        for pos, ty in enumerate(m["inputs"]):
            if ty["type"] == "address":
                k = 10+64*pos
                dirty = data[:k]+"1"+data[k+1:]
                assert data[k] == "0"
                observations[f"dirty-{pos}"] = self.rpc.query(dict(tx, data=dirty))
                assert observations[f"dirty-{pos}"] == REVERT, (name, pos)
        if m["constant"]:
            # A constructor eth_call can issue an actual STATICCALL without
            # installing code or changing the caller's account.
            bs = bytes.fromhex(data[2:])
            wrap = b"".join(push(int.from_bytes(bs[k:k+32].ljust(32, b"\0"), "big"))+push(k)+b"\x52"
                            for k in range(0, len(bs), 32))
            wrap += push(32)+push(0)+push(len(bs))+push(0)+push(int(tx["to"], 16))
            wrap += bytes.fromhex("5a fa 50 00")
            trace = self.rpc.call("debug_traceCall", {"from": tx["from"], "data": "0x"+wrap.hex(),
                                  "gas": hex(1_000_000)}, "latest", {"tracer": "callTracer"})
            child, = trace["calls"]
            assert child["type"] == "STATICCALL" and child["to"] == tx["to"] and child["input"] == data
            observations["static"] = child.get("error") is None, child.get("output", "0x")
            assert observations["static"] == expected

    def tx(self, group, name, case, sender, to, args, expected, value=0, *, extra="", payload=None):
        data = calldata(self.s, name, args)+extra if payload is None else payload
        tx = dict(to=address(to), data=data, value=hex(value), gas=hex(1_000_000))
        tx["from"] = address(sender)
        key = group, name, case
        if expected[0] and group != "fixture" and name in self.methods and name not in self.probes:
            self.probe(name, dict(tx, to=address(self.p[0])) if name == "setup" else tx, expected)
        observed = self.rpc.query(tx)
        assert observed == expected, (key, tx, expected, observed)
        receipt = self.rpc.send(tx)
        assert receipt["status"] == hex(int(expected[0])), (key, receipt)
        assert chain.logs(receipt) == self.logs, (key, chain.logs(receipt), self.logs)
        trace = self.rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        assert trace.get("output", "0x") == expected[1] and trace.get("error") == error(expected), (key, trace)
        nested = list(children(trace))
        assert nested == self.calls, (key, nested, self.calls)
        gas = int(receipt["gasUsed"], 16)
        self.eth[sender] -= gas * int(receipt["effectiveGasPrice"], 16)
        self.verify(key)
        out = expected[1][2:]
        words = [str(int(out[k:k+64], 16)) for k in range(0, len(out), 64)]
        response = ",".join(words) or ("ok" if expected[0] else "revert")
        emitted = [next(k for k in self.info["events"] if self.s[k] == log["topics"][0]) for log in self.logs]
        self.events.update(emitted)
        self.evidence.append((tx, observed, self.logs.copy(), nested))
        self.rows.append((*key, response, ",".join(emitted) or "-", len(nested), gas))
        self.logs.clear()
        self.calls.clear()

    def tokens(self, i, src, dst, n, *, nested=True):
        p, t = self.p[i], self.t[i]
        self.erc[i][src] -= n
        self.erc[i][dst] += n
        assert self.erc[i][src] >= 0
        self.logs.append(event(address(t), self.s["Transfer"], src, dst, n))
        if nested:
            if src == p:
                self.sub(p, t, "transfer", (dst, n), result(1))
            else:
                assert dst == p and n <= self.allowance[i][src, p]
                if self.allowance[i][src, p] != MAX:
                    self.allowance[i][src, p] -= n
                self.sub(p, t, "transferFrom", (src, p, n), result(1))

    def pay(self, src, dst, value, *, send=True):
        self.eth[src] -= value
        self.eth[dst] += value
        if send:
            self.sub(src, dst, "receive", (), OK, value)

    def log(self, i, event_name, *topics):
        self.logs.append(dict(address=address(self.p[i]), data="0x", topics=[self.s[event_name], *map(raw, topics)]))

    def reserve(self, i):
        p = self.p[i]
        n = self.erc[i][p]
        self.sub(p, self.t[i], "balanceOf", (p,), result(n), static=True)
        return n

    def setup(self, i):
        a, b, _ = self.users
        p, t = self.p[i], self.t[i]
        for name in VIEWS:
            self.tx("setup", name, f"fresh-{i}", a, p, (), result(0))
        self.tx("setup", "setup", f"zero-{i}", a, p, (0,), REVERT)
        self.ready[i] = True
        self.sub(self.f, p, "setup", (t,), OK)
        self.tx("setup", "setup", f"factory-{i}", a, self.f, (t,), OK)
        self.tx("setup", "setup", f"repeat-{i}", b, p, (t,), REVERT)
        self.tx("setup", "tokenAddress", f"asset-{i}", b, p, (), result(t))
        self.tx("setup", "factoryAddress", f"registry-{i}", b, p, (), result(self.f))
        self.tokens(i, a, b, 10**21, nested=False)
        self.tx("fixture", "transfer", f"fund-{i}", a, t, (b, 10**21), result(1))
        for sender, cap in ((a, MAX), (b, 10**21)):
            self.allowance[i][sender, p] = cap
            self.logs.append(event(address(t), self.s["Approval"], sender, p, cap))
            self.tx("fixture", "approve", f"{'finite' if sender == b else 'unlimited'}-{i}",
                    sender, t, (p, cap), result(1))

    def add(self, i, case, sender, value, minimum, maximum, deadline=FUTURE):
        p, t, lp = self.p[i], self.t[i], self.lp[i]
        amount, minted = maximum, value+self.eth[p]
        ok = bool(deadline and maximum and value)
        if ok and not lp.supply:
            ok = value >= 10**9
            if ok:
                self.sub(p, self.f, "getExchange", (t,), result(p), static=True)
        elif ok:
            ok = minimum > 0
            if ok:
                amount = value*self.reserve(i)//self.eth[p]+1
                minted = value*lp.supply//self.eth[p]
                ok = amount <= maximum and minted >= minimum
        if ok:
            self.pay(sender, p, value, send=False)
            self.tokens(i, sender, p, amount)
            self.log(i, "AddLiquidity", sender, value, amount)
            self.logs.append(event(address(p), self.s["Transfer"], 0, sender, minted))
            lp.supply += minted
            lp.bal[sender] += minted
        self.tx("liquidity", "addLiquidity", case, sender, p, (minimum, maximum, deadline),
                result(minted) if ok else REVERT, value)

    def remove(self, i, case, sender, units, min_eth=1, min_tokens=1, deadline=FUTURE):
        p, lp = self.p[i], self.lp[i]
        expected = REVERT
        if all((units, deadline, min_eth, min_tokens, lp.supply)):
            tokens = self.reserve(i)
            e, t = units*self.eth[p]//lp.supply, units*tokens//lp.supply
            if e >= min_eth and t >= min_tokens and units <= lp.bal[sender]:
                self.pay(p, sender, e)
                self.tokens(i, p, sender, t)
                self.log(i, "RemoveLiquidity", sender, e, t)
                self.logs.append(event(address(p), self.s["Transfer"], sender, 0, units))
                lp.supply -= units
                lp.bal[sender] -= units
                expected = result(e, t)
        self.tx("liquidity", "removeLiquidity", case, sender, p, (units, min_eth, min_tokens, deadline), expected)

    def prices(self, i, tag, n):
        p = self.p[i]
        for name in QUOTES:
            expected = REVERT
            if n:
                x, y = self.eth[p], self.reserve(i)
                if "TokenToEth" in name:
                    x, y = y, x
                price = quote("Output" in name, x, y, n)
                if price is not None:
                    expected = result(price)
            self.tx("prices", name, tag, self.users[2], p, (n,), expected,
                    extra="123456" if tag == "trailing" else "")

    def direct(self, name, case, *, extra="", group="swap"):
        p, t = self.p[0], self.t[0]
        _, b, c = self.users
        caller = c if case == "no-approval" else b
        dst = c if "Transfer" in name else caller
        dst = {"self": p, "zero-address": 0, "denied": self.f}.get(case, dst)
        deadline = 0 if case == "expired" else FUTURE
        rx = name == "receive"
        buy, output = rx or name.startswith("eth"), "Output" in name
        x, y = self.eth[p], self.erc[0][p]
        n = 0 if case == "zero" else UNIT
        if not buy:
            x, y = y, x
        price = quote(output, x, y, n) if n else 0
        sold, bought = (price, n) if output else (n, price)
        limit = (sold if output else bought) + ((-1 if output else 1) if case == "limit" else 0)
        if output and buy and case == "refund":
            limit += 12345
        value = (limit if output else sold) if buy else 0
        args = ((n if output else limit), deadline) if buy else (n, limit, deadline)
        args = () if rx else args+(dst,) if "Transfer" in name else args
        expected = REVERT
        if deadline and dst not in (0, p) and n:
            self.reserve(0)
            if case == "denied":
                self.sub(p, dst, "receive", (), REVERT, bought)
            elif case == "no-approval":
                self.sub(p, dst, "receive", (), OK, bought)
                reason = "0xfb8f41b2"+result(p, 0, sold)[1][2:]
                self.sub(p, t, "transferFrom", (caller, p, sold), (False, reason))
            elif case != "limit":
                if buy:
                    self.pay(caller, p, value, send=False)
                    if value > sold:
                        self.pay(p, caller, value-sold)
                    self.tokens(0, p, dst, bought)
                else:
                    self.pay(p, dst, bought)
                    self.tokens(0, caller, p, sold)
                self.log(0, "TokenPurchase" if buy else "EthPurchase", caller, sold, bought)
                expected = OK if rx else result(price)
        self.tx(group, name, case, caller, p, args, expected, value, extra=extra)

    def route(self, name, case):
        p, q = self.p
        t, u = self.t
        _, b, c = self.users
        recipient = c if "Transfer" in name else b
        output = "Output" in name
        lookup = name.startswith("tokenToToken")
        dst = {"self": p, "unregistered": 0}.get(case, q)
        target = {p: t, q: u, 0: 0}[dst] if lookup else dst
        if lookup:
            self.sub(p, self.f, "getExchange", (target,), result(dst), static=True)
        x, y = self.erc[0][p], self.eth[p]
        r, s = self.eth[q], self.erc[1][q]
        if output:
            bought = UNIT
            eth = quote(True, r, s, bought)
            sold = quote(True, x, y, eth)
        else:
            sold = UNIT
            eth = quote(False, x, y, sold)
            bought = quote(False, r, s, eth)
        token_limit = (sold if output else bought) + ((-1 if output else 1) if case == "limit" else 0)
        eth_limit = eth + ((-1 if output else 1) if case == "eth-limit" else 0)
        args = (UNIT, token_limit, eth_limit, FUTURE)
        args += (recipient, target) if "Transfer" in name else (target,)
        expected = REVERT
        if dst == q:
            if output:
                self.sub(p, q, "getEthToTokenOutputPrice", (bought,), result(eth), static=True)
                self.reserve(1)
            self.reserve(0)
            if case == "limit" and not output:
                # The first token transfer executes, then the peer reverts it all.
                self.sub(p, t, "transferFrom", (b, p, sold), result(1))
                self.sub(p, q, "ethToTokenTransferInput", (token_limit, FUTURE, recipient), REVERT, eth)
                self.reserve(1)
            elif case not in ("limit", "eth-limit"):
                self.tokens(0, b, p, sold)
                peer = "ethToTokenTransferOutput" if output else "ethToTokenTransferInput"
                self.sub(p, q, peer, (bought, FUTURE, recipient), result(eth if output else bought), eth)
                self.reserve(1)
                self.pay(p, q, eth, send=False)
                self.tokens(1, q, recipient, bought)
                self.log(1, "TokenPurchase", p, eth, bought)
                self.log(0, "EthPurchase", b, sold, eth)
                expected = result(sold if output else bought)
        self.tx("route", name, case, b, p, args, expected)

    def legacy(self, historical):
        # Each decoder difference starts from exactly the same live state.
        for case, data in [("one-byte", "01"), ("three-bytes", "123456"), ("unknown", "ffffffff")]:
            with isolated(self.rpc):
                saved = deepcopy((self.eth, self.erc))
                if historical:
                    self.direct("receive", case, extra=data, group="decoder")
                else:
                    self.tx("decoder", "receive", case, self.users[1], self.p[0], (), REVERT, UNIT, extra=data)
                self.eth, self.erc = saved
        self.tx("decoder", "balanceOf", "missing-word", self.users[1], self.p[0], (),
                result(self.lp[0].bal[0]) if historical else REVERT)

    def run(self, historical):
        self.historical = historical
        self.slots = {t: self.token_slots for t in self.t}
        for p, lp in zip(self.p, self.lp, strict=True):
            keys = storage_keys(self.rpc, not historical, lp)
            keys["tokenAddress", ()] = 6 if historical else 0
            keys["factoryAddress", ()] = 7 if historical else 3 << 159
            assert len(set(keys.values())) == len(keys)
            self.slots[p] = {k: raw(slot) for k, slot in keys.items()}
        self.verify("deployment")
        a, b, c = self.users
        p = self.p[0]
        self.setup(0)
        self.setup(1)
        self.prices(0, "empty", UNIT)
        self.add(0, "too-small", a, 10**9-1, 0, ETH)
        self.add(0, "expired", a, 10**9, 0, ETH, 0)
        self.add(0, "first", a, 5*ETH, 0, 500*ETH)
        self.add(1, "second-pool", a, 10*ETH, 0, 200*ETH)
        self.add(0, "zero-value", b, 0, ETH, 101*ETH)
        self.add(0, "zero-maximum", b, ETH, ETH, 0)
        self.add(0, "zero-minimum", b, ETH, 0, 101*ETH)
        self.add(0, "rounded-token-limit", b, ETH, ETH, 100*ETH)
        self.add(0, "mint-limit", b, ETH, ETH+1, 101*ETH)
        self.add(0, "second-provider", b, ETH, ETH, 100*ETH+1)
        self.remove(0, "zero", b, 0)
        self.remove(0, "empty-owner", c, ETH//2)
        self.remove(0, "eth-limit", b, ETH//2, ETH)
        self.remove(0, "token-limit", b, ETH//2, 1, 100*ETH)
        self.remove(0, "partial", b, ETH//2)
        for name, case, sender, args in operation_list(a, b, c):
            expected, logs = self.lp[0].step(self.s, name, sender, args)
            for log in logs:
                log["address"] = address(p)
            self.logs.extend(logs)
            self.tx("lp", name, case, sender, p, args, expected)
        for tag, n in [("unit", UNIT), ("zero", 0), ("overflow", MAX), ("trailing", UNIT)]:
            self.prices(0, tag, n)
        self.direct("receive", "zero")
        self.direct("receive", "empty-calldata")
        for name in self.info["methods"]:
            if name.startswith(("ethToToken", "tokenToEth")):
                for case in ("expired", "limit", "exact"):
                    self.direct(name, case)
                if name.startswith("ethToToken") and "Output" in name:
                    self.direct(name, "refund")
                if "Transfer" in name:
                    self.direct(name, "self")
                    self.direct(name, "zero-address")
            if name.startswith(ROUTES):
                for case in ("self", "eth-limit", "limit", "exact"):
                    self.route(name, case)
        self.direct("tokenToEthSwapInput", "no-approval")
        self.direct("tokenToEthTransferOutput", "denied")
        self.route("tokenToTokenSwapInput", "unregistered")
        self.tx("abi", "ethToTokenTransferInput", "dirty", b, p, (1, FUTURE, c | (1 << 160)), REVERT, UNIT)
        self.tx("abi", "getTokenToEthInputPrice", "payable", b, p, (UNIT,), REVERT, 1)
        self.remove(0, "after-swaps", b, self.lp[0].bal[b])
        self.remove(1, "drain", a, self.lp[1].supply)
        self.add(1, "restart", a, 10**9, 0, 3*ETH)
        self.legacy(historical)
        success = {r[1] for r in self.rows if r[0] not in ("decoder", "fixture") and r[3] != "revert"}
        assert success == {*self.info["methods"], "receive"}, success
        assert self.events == set(self.info["events"])
        assert self.methods.keys() == self.probes.keys()
        return self.rows


def digest(entries):
    return hashlib.sha256(json.dumps(entries, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def compare():
    version = toolchain.activate()["anvil"]
    candidate = proposal()
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        original, token, common = images(rpc)
        common.update(anvil=version, hardfork="Cancun", users=rpc.call("eth_accounts")[:3])
        deployments, trials = {}, {}
        for label, pair in [("v1", original), ("market", candidate)]:
            with isolated(rpc):
                data = common.copy()
                nonce = rpc.call("eth_getTransactionCount", common["users"][0], "latest")
                assert int(nonce, 16) == 0
                trial = Market(rpc, data, token, pair)
                trial.run(label == "v1")
                trials[label] = trial
                deployments[label] = data["deployed"]
    gas = ["phase\tmethod\tcase\tresult\tlogs\tchildren\tmarket\tv1\tdelta"]
    diff = ["phase\tmethod\tcase\tprofile\tresult\tlogs\tchildren\tgas"]
    for name, new in deployments["market"].items():
        old = deployments["v1"][name]
        assert new["address"] == old["address"]
        if not name.startswith("pool"):
            assert old == new
        gas.append(f"create\t{name}\tdeployed\tok\t{'Transfer' if name.startswith('token') else '-'}"
                   f"\t0\t{new['gas']}\t{old['gas']}\t{new['gas']-old['gas']}")
    x, y = trials["market"], trials["v1"]
    for a, b, new, old in zip(x.rows, y.rows, x.evidence, y.evidence, strict=True):
        assert a[:3] == b[:3] and new[0] == old[0]
        if a[0] == "decoder":
            assert a[3] == "revert" and b[3] != "revert"
            for label, row in (("market", a), ("v1", b)):
                diff.append("\t".join(map(str, (*row[:3], label, *row[3:]))))
        else:
            assert a[:-1] == b[:-1] and new == old
            gas.append("\t".join(map(str, (*a, b[-1], a[-1]-b[-1]))))
    assert len(diff) == 9
    probes = ["method\tprobe\tmarket\tv1"]
    for method, cases in x.probes.items():
        for kind, new in cases.items():
            old = y.probes[method][kind]
            assert new == old or kind == "short"
            values = ["success" if item[0] else "revert" for item in (new, old)]
            probes.append("\t".join([method, kind, *values]))
    methods = ["method\tsuccesses\treverts\tsuccessDeltaMin\tsuccessDeltaMax\trevertDeltaMin\trevertDeltaMax"]
    for method in [*common["methods"], "receive"]:
        deltas = [[], []]
        for a, b in zip(x.rows, y.rows, strict=True):
            if a[0] not in ("decoder", "fixture") and a[1] == method:
                deltas[a[3] == "revert"].append(a[-1]-b[-1])
        assert deltas[0]
        bounds = [f(ds) if ds else "-" for ds in deltas for f in (min, max)]
        methods.append("\t".join(map(str, [method, *map(len, deltas), *bounds])))
    receipt, = [entry for row, entry in zip(x.rows, x.evidence, strict=True)
                if row[:3] == ("swap", "receive", "empty-calldata")]
    common["receive"] = dict(zip(("request", "response", "logs", "children"), receipt, strict=True))
    common.update(deployed=deployments, transactions=len(x.rows), evidenceSHA256={
        profile: digest([trial.evidence, trial.probes]) for profile, trial in trials.items()})
    return {"methods.tsv": "\n".join(methods)+"\n",
            "gas.tsv": "\n".join(gas)+"\n", "differences.tsv": "\n".join(diff)+"\n",
            "abi.tsv": "\n".join(probes)+"\n", "record.json": json.dumps(common, indent=2, sort_keys=True)+"\n"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("run without Python -O")
    for name, content in compare().items():
        if name.endswith(".tsv"):
            print(content, end="")
        path = OUT / name
        if args.check and path.read_bytes() != content.encode():
            raise SystemExit(f"{name} differs")
        if args.write:
            OUT.mkdir(parents=True, exist_ok=True)
            path.write_text(content)


if __name__ == "__main__":
    main()
