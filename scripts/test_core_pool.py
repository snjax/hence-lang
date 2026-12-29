#!/usr/bin/env python3
"""Contracts that call each other, lowered from their specifications.

The pools trade real Token contracts. Every transaction runs in
the specification interpreter, the IR interpreter and on Anvil. Trades that
fail after the first transfer must leave no trace.

The code is the one that `hence build` writes with the options of the proof, see
core_unproved.py. The three-coin pool runs a second time with the other layout of its
storage. With --packages the run stops if this is not the code of the verified packages there.
"""
import argparse
import json
import math
from pathlib import Path
import random
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT/"scripts"), str(ROOT/"tests/core/spec")]
import core
import core_unproved
import simulate
from simulate import Revert
import test_core_stock as single
from backend.core import chain, codegen, interp, ir, placement, stock
from backend.core.evm import selector

MAX = (1 << 256)-1


class Worlds:
    """Several contracts at the same addresses everywhere. `pair` runs the code."""
    def __init__(self, node, people, pair=chain.Pair):
        self.node, self.people = node, people
        self.pair, self.ref = pair(node, people), simulate.World()
        for p in people:
            self.ref.ether[p] = 10**24
        self.specs, self.fields, self.gas, self.count = {}, {}, {}, {True: 0, False: 0}

    def deploy(self, sender, spec, out, *args, value=0):
        nonce = int(self.node.rpc("eth_getTransactionCount", chain.address(sender), "latest"), 16)
        self.ref.next = interp.create_address(sender, nonce)-1
        self.ref.time = self.node.now+1
        fields = single.field_plan(spec, out)
        spec = dict(spec, split=fields[1], limbs=fields[2])
        b = self.ref.deploy(spec, sender, *args, value=value)
        a, r = self.pair.deploy(sender, out, interp.words(single.encoded(spec["constructor"]["inputs"], args)), value)
        assert a == b, "deployment differs"
        self.specs[a], self.fields[a] = spec, fields
        self.compare()
        return a

    def place(self, sender, out):
        """Deploy code without a specification, such as a library."""
        self.pair.deploy(sender, out)

    def fund(self, a):
        """Let the contract A send transactions of its own."""
        self.node.many([("anvil_impersonateAccount", chain.address(a)), ("anvil_setBalance", chain.address(a), hex(10**18))])
        self.pair.world.at(a).balance = self.ref.ether[a] = 10**18
        self.pair.world.at(a).nonce = int(self.node.rpc("eth_getTransactionCount", chain.address(a), "latest"), 16)

    def creates(self, spec, out):
        """Some contract here creates this one."""
        self.ref.plans[spec["name"]], self.pair.world.library[spec["name"]] = spec, out.program

    def child(self, a, spec, out):
        """The address of the next contract that A creates, which will be this one."""
        b = interp.create_address(a, self.pair.world.at(a).nonce)
        self.ref.next = b-1
        self.pair.places[b], self.specs[b], self.ref.at[b] = out.places, spec, simulate.Contract(spec)
        self.fields[b] = single.field_plan(spec, out)
        return b

    def compare(self):
        for a in self.specs:
            got = {single.table_key(f, k): v for (_, k, f), v in self.pair.world.at(a).storage.items() if v}
            gone, split, limbs = self.fields[a]
            want = {k: v for k, v in single.stored(self.specs[a], self.ref.at[a].state, split, limbs).items() if k[0] not in gone}
            assert got == want, f"state of {self.specs[a]['name']}: {got}, specification {want}"
            ether = int(self.node.rpc("eth_getBalance", chain.address(a), "latest"), 16)
            assert ether == self.pair.world.at(a).balance == self.ref.ether.get(a, 0), f"ether of {self.specs[a]['name']}"

    def call(self, sender, a, name, *args, value=0):
        spec = self.specs[a]
        m = next(m for m in spec["methods"] if m["name"] == name)
        shown = f"{spec['name']}.{name}{args} value {value}"
        self.ref.time = self.node.now+1
        self.ref.logs.clear()
        try:
            r = self.ref.call(sender, a, m["signature"], *args, value=value)
            want = single.answered(m, r)
            ok = True
        except Revert as e:
            # A caller answers with empty data when its callee fails, whatever the reason was.
            ok, want = False, single.refusal(spec, e.why)
        try:
            got, reply, gas = self.pair.call(sender, a, single.request(m, args), value)
        except AssertionError as e:
            raise AssertionError(f"{shown}: bytecode against IR: {e}") from None
        assert got == ok, f"{shown}: {'succeeds' if got else 'fails'}, the specification says otherwise"
        assert reply == want, f"{shown}: returns {reply.hex()}, not {want.hex()}"
        self.compare()
        if ok:
            logs = [x for item in self.ref.logs for x in single.logs(self.specs[item[0]], item[0], [item])]
            assert self.pair.world.logs == logs, f"{shown}: logs {self.pair.world.logs}, specification {logs}"
            self.gas.setdefault(f"{spec['name']}.{name}", []).append(gas)
            self.reply = reply
        else:
            self.failed = reply
        self.count[ok] += 1
        return ok

    def ether(self, sender, a, value):
        """A plain payment, which runs `receive`."""
        self.ref.time = self.node.now+1
        self.ref.logs.clear()
        try:
            self.ref.call(sender, a, "receive", value=value)
            ok = True
        except Revert:
            ok = False
        got, reply, gas = self.pair.call(sender, a, b"", value)
        assert got == ok, f"payment of {value}: {'succeeds' if got else 'fails'}, the specification says otherwise"
        self.compare()
        if ok:
            logs = [x for item in self.ref.logs for x in single.logs(self.specs[item[0]], item[0], [item])]
            assert self.pair.world.logs == logs, "logs of a payment"
            self.gas.setdefault(f"{self.specs[a]['name']}.receive", []).append(gas)
        self.count[ok] += 1

    def report(self, title, methods):
        """Successful calls and the gas of whole transactions."""
        # Each of these worlds has methods without a call to others, and the compiler knows what those need.
        assert self.pair.claimed, f"{title}: the compiler promises no gas"
        print(f"{title}: {self.count[True]} succeed, {self.count[False]} fail; mean gas " + ", ".join(
            f"{m.split('.')[1]} {sum(xs)//len(xs):,}" for m in methods if (xs := self.gas.get(m))) + f"; {self.pair.claimed} calls with exactly the promised gas")


PACKAGES = None  # The command sets this after parsing --packages.


def build(path, callees=(), **other):
    """The contract with the options of its proof. OTHER replaces some of them."""
    out, _, chosen = PACKAGES.build(ROOT/path, [ROOT/p for p in callees], **other)
    spec = single.export(ROOT/path)
    shown = [f"--clock {chosen['clock']}"]*bool(chosen["clock"])+["--apart"]*chosen["apart"]+["--no-estimates"]*(not chosen["estimates"])+["fields share a slot"]*core_unproved.shares(out)
    print(f"{spec['name']}: {len(out.runtime):,} B, sha256 {core_unproved.digest(out.runtime)[:16]}{''.join(', '+x for x in shown)}")
    return spec, out


def apart(w, sender, spec):
    """The same contract with its shared mathematics in a library, which is deployed first."""
    source, = (p for p in core_unproved.CASES if p.stem == spec["name"])
    nonce = int(w.node.rpc("eth_getTransactionCount", chain.address(sender), "latest"), 16)
    # Independent scenarios can run in forked workers. Never inherit an output directory.
    with core_unproved.Packages() as packages:
        out, other, _ = packages.build(source, address=interp.create_address(sender, nonce))
    w.place(sender, other)
    print(f"{spec['name']}: {len(out.runtime):,} B with a library of {len(other.runtime):,} B")
    return spec, out


def exchange(node, token, pool):
    """One trade contract, with drained reserves to force a failing second transfer."""
    rng, people, unit = random.Random(7), PEOPLE, [1, 10**12, 10**12]
    for scale in (10**18, 10**24, 10**29, 10**13):
        w = Worlds(node, people)
        coins = [w.deploy(people[0], *token, 10**40) for _ in range(3)]
        a = w.deploy(people[0], *pool, *coins, rng.choice([1, 85, 2000, 10**6]), 4*10**6, 5*10**9)
        for c in coins:
            for p in people[1:]:
                w.call(people[0], c, "transfer", p, 10**32)
            for p in people[:2]:                        # the third trader never approves
                w.call(p, c, "approve", a, MAX)
        assert not w.call(people[0], a, "exchange", 0, 1, 1000, 0), "an empty pool trades"
        assert w.call(people[0], a, "fund", *(max(1, scale*rng.randrange(1, 9)//u) for u in unit))
        for _ in range(60):
            who = rng.choice(people) if rng.random() < .3 else people[1]
            i, j = rng.randrange(3), rng.randrange(3)
            x = max(1, scale//unit[i])
            amount = rng.choice([0, 1, x//1000, x//10, x, 3*x, 10*x, rng.randrange(1, 2*x+1)])
            w.call(who, a, "exchange", i, j, amount, rng.choice([0, 0, 0, amount*unit[i]//unit[j], MAX]))
            if rng.random() < .2:
                w.call(who, a, rng.choice(["balances", "admin_balances"]), rng.randrange(3))
        drain(w, a, coins, scale, "exchange")
        w.report(f"Exchange at 10^{len(str(scale))-1}", ["Exchange.exchange"])


def drain(w, a, coins, amount, method):
    """The pool pays with coins it does not have: the first transfer must be undone."""
    held = lambda coin: w.ref.at[coin].state["Account.balance", (a,)]
    w.fund(a)
    assert w.call(a, coins[1], "transfer", PEOPLE[2], held(coins[1])), "the drain fails"
    before = held(coins[0])
    assert not w.call(PEOPLE[1], a, method, 0, 1, amount, 0), "a trade without funds succeeds"
    assert held(coins[0]) == before


def quote(w, a, amount):
    try:
        return w.ref.call(PEOPLE[1], a, "get_dy", 0, 1, amount)
    except Revert:
        return 0


def pool3(node, token, pool, shares, calls, scales=(10**18, 10**24, 10**28, 10**14), separate=False):
    """Every method of the three-coin pool in random order."""
    people, unit = PEOPLE, [1, 10**12, 10**12]
    for seed, scale in enumerate(scales):
        rng = random.Random(seed)
        w = Worlds(node, people)
        if separate:
            pool = apart(w, people[0], pool[0])
        coins = [w.deploy(people[0], *token, 10**40) for _ in range(3)]
        s = w.deploy(people[0], *shares, single.counted(b"Curve.fi DAI/USDC/USDT"), single.counted(b"3Crv"), 18, 0)
        a = w.deploy(people[0], *pool, people[0], *coins, s, rng.choice([2, 85, 2000, 10**6-1]),
                     rng.choice([0, 4*10**6, 5*10**9]), rng.choice([0, 5*10**9, 10**10]))
        assert w.call(people[0], s, "set_minter", a)
        text = lambda top: single.counted(rng.randbytes(rng.choice([0, 1, 31, 32, top, rng.randrange(top+1)])))
        for c in coins:
            for p in people[1:]:
                w.call(people[0], c, "transfer", p, 10**33)
            for p in people:
                w.call(p, c, "approve", a, MAX)
        assert w.call(people[0], a, "add_liquidity", *(max(1, scale*rng.randrange(1, 9)//u) for u in unit), 0)
        # Another pool may not mint its shares. They refuse after all coins have been paid.
        t = w.deploy(people[0], *shares, single.counted(b"Shares"), single.counted(b"S"), 18, 0)
        b = w.deploy(people[0], *pool, people[0], *coins, t, 100, 0, 0)
        for c in coins:
            assert w.call(people[0], c, "approve", b, MAX)
        assert not w.call(people[0], b, "add_liquidity", *(max(1, scale//u) for u in unit), 0), "a pool mints without the right to"
        name = {m["name"]: m for m in pool[0]["methods"]}
        rare = [n for n, m in name.items() if not m["view"] and n not in ("exchange", "add_liquidity")
                and "liquidity" not in n]
        views = [n for n, m in name.items() if m["view"]]
        for _ in range(calls):
            who = rng.choice(people)
            size = lambda k: rng.choice([0, 1, 1, rng.randrange(1, 100), *[max(1, rng.randrange(1, scale)//unit[k]) for _ in range(5)]])
            own = w.ref.at[s].state.get(("Provider.units", (who,)), 0)
            burn = rng.choice([0, 1, own, own//2, own//7, rng.randrange(own+2)])
            i, j = rng.sample(range(3), 2)
            low = rng.choice([0, 0, 0, scale])
            if rng.random() < .2:       # the shares have a life of their own
                peer, part = rng.choice(people), rng.choice([0, 1, own//3, own//50, own+1])
                n = rng.choice([m["name"] for m in shares[0]["methods"]])
                w.call(people[0] if n == "set_name" and rng.random() < .7 else who, s, n, *{
                    "set_name": (text(64), text(32)), "balanceOf": (who,), "allowance": (who, peer), "set_minter": (who,),
                    "transfer": (peer, part), "approve": (peer, rng.choice([part, MAX])), "transferFrom": (peer, who, 1),
                    "mint": (who, 1), "burnFrom": (who, 1)}.get(n, ()))
                continue
            kind = rng.random()
            if kind < .3:
                w.call(who, a, "exchange", i, j if rng.random() < .95 else i, size(i), rng.choice([0, 0, 0, MAX]))
            elif kind < .42:
                w.call(who, a, "add_liquidity", *(size(k) for k in range(3)), low)
            elif kind < .5:
                w.call(who, a, "remove_liquidity", burn, *(rng.choice([0, 0, 0, scale]) for _ in range(3)))
            elif kind < .58:
                w.call(who, a, "remove_liquidity_imbalance", *(size(k)//4 for k in range(3)), rng.choice([MAX, own, low]))
            elif kind < .66:
                w.call(who, a, "remove_liquidity_one_coin", burn//5, i, low)
            elif kind < .8:
                n = rng.choice(["get_dy", "calc_withdraw_one_coin", "get_virtual_price", "calc_token_amount", "A"])
                w.call(who, a, n, *{"get_dy": (i, j, size(i)), "calc_withdraw_one_coin": (burn, i),
                                    "calc_token_amount": (*(size(k) if rng.random() < .97 else MAX for k in range(3)),
                                                          rng.randrange(2))}.get(n, ()))
            else:
                n = rng.choice(rare if kind < .92 else views)
                if n == "kill_me" and rng.random() < .8:
                    continue
                args = []
                for x in name[n]["inputs"]:
                    if x["type"] == "address":
                        args.append(rng.choice(people))
                    elif isinstance(x["type"], list):
                        args.append(rng.randrange(3))
                    elif x["name"] == "until":
                        args.append(node.now+rng.choice([0, 86402, 200000]))
                    elif x["name"] == "target":
                        args.append(rng.choice([1, 50, 100, 1000, 10**6]))
                    else:
                        args += [rng.choice([0, 1, 4*10**6, 5*10**9])]*x.get("count", 1)
                w.call(people[0] if rng.random() < .9 else who, a, n, *args)
                if rng.random() < .3:
                    node.now += rng.choice([3600, 86400, 86400*3])
        if w.ref.at[a].state.get(("killed", ()), 0):
            w.call(people[0], a, "unkill_me")
        w.report(f"ThreePool at 10^{len(str(scale))-1}", ["ThreePool."+n for n in (
            "exchange", "add_liquidity", "remove_liquidity", "remove_liquidity_imbalance", "remove_liquidity_one_coin")]+["CurveLP.set_name"])
        amount = scale//100
        while amount and not quote(w, a, amount):
            amount = amount*10 if amount < scale*100 else 0
        if amount:
            drain(w, a, coins, amount, "exchange")
        else:
            print("  no trade pays, the failing transfer is not exercised here")


def withdrawals(node, token, pool, shares, calls, scales=(10**18, 10**24, 10**28, 10**14)):
    """Shares of uneven reserves. Whoever burns them gets each coin rounded down, and asking one unit more of any coin fails."""
    seen, unit = {"all coins": 0, "every share rounded": 0, "one unit too much": [0, 0, 0]}, [1, 10**12, 10**12]
    for seed, scale in enumerate(scales):
        rng, w, first = random.Random(1000+seed), Worlds(node, PEOPLE), PEOPLE[0]
        coins = [w.deploy(first, *token, 10**40) for _ in range(3)]
        s = w.deploy(first, *shares, single.counted(b"Three"), single.counted(b"3"), 18, 0)
        a = w.deploy(first, *pool, first, *coins, s, rng.choice([85, 2000]), 4*10**6, 5*10**9)
        assert w.call(first, s, "set_minter", a)
        for c in coins:
            for p in PEOPLE[1:]:
                w.call(first, c, "transfer", p, 10**33)
            for p in PEOPLE:
                w.call(p, c, "approve", a, MAX)
        size = lambda k: max(1, rng.randrange(scale//7, scale)//unit[k])
        held = lambda: [w.ref.at[a].state.get(("reserve", (k,)), 0) for k in range(3)]
        assert w.call(first, a, "add_liquidity", *map(size, range(3)), 0)
        for _ in range(calls):
            who, (i, j) = rng.choice(PEOPLE), rng.sample(range(3), 2)
            w.call(who, a, "exchange", i, j, size(i)//9+1, 0)
            w.call(who, a, "add_liquidity", *(size(k)//5+1 for k in range(3)), 0)
            units = {k: v for (name, k), v in w.ref.at[s].state.items() if name == "Provider.units"}
            own, supply, before = units.get((who,), 0), sum(units.values()), held()
            burn = min(own, max(1, rng.randrange(own+1)//rng.choice([1, 3, 1000])))
            if not burn:
                continue
            due = [x*burn//supply for x in before]
            for k in rng.sample(range(3), 3):
                assert not w.call(who, a, "remove_liquidity", burn, *(x+(n == k) for n, x in enumerate(due))), f"one unit more of coin {k} is paid"
                seen["one unit too much"][k] += 1
            assert w.call(who, a, "remove_liquidity", burn, *due), "a share of the reserves is refused"
            assert [x-y for x, y in zip(before, held())] == due, "another share leaves the pool"
            seen["all coins"] += all(due)
            seen["every share rounded"] += all(x*burn % supply for x in before)
    assert seen["all coins"] and seen["every share rounded"], f"these withdrawals show too little: {seen}"
    print(f"  withdrawals at the exact limit: {seen}")


def market(node, token, pool, factory, calls):
    """Markets created by their factory. Routes pass through two of them."""
    people, done = PEOPLE, set()
    for seed, scale in enumerate((10**18, 10**12, 10**20)):
        rng = random.Random(seed)
        w = Worlds(node, people)
        w.creates(*pool)
        coins = [w.deploy(people[0], *token, 10**40) for _ in range(3)]
        f = w.deploy(people[0], *factory)
        pools = []
        for c in coins[:2]:
            a = w.child(f, *pool)
            assert w.call(people[1], f, "createExchange", c), "the factory fails"
            assert int.from_bytes(w.reply, "big") == a
            code = bytearray.fromhex(w.node.rpc("eth_getCode", chain.address(a), "latest")[2:])
            for field, at, n, _ in core.engraved(pool[1].hints, len(pool[1].runtime)):
                assert int.from_bytes(code[at:at+n]) == {"token": c, "factory": f}[field], f"the child has another {field} in its code"
                code[at:at+n] = bytes(n)
            assert code == pool[1].runtime
            pools.append(a)
        assert not w.call(people[1], f, "createExchange", coins[0]), "a second market for one token"
        assert not w.call(people[1], f, "createExchange", 0)
        for c in coins:
            for p in people:
                if p != people[0]:
                    w.call(people[0], c, "transfer", p, 10**33)
                for a in pools:
                    w.call(p, c, "approve", a, MAX)
        soon = lambda: w.node.now+rng.choice([1, 2, 1000, 1000, 1000, 1000, 0])
        for a in pools:
            assert w.call(people[0], a, "addLiquidity", 0, 7*scale, w.node.now+100, value=scale)
        methods = {m["name"]: m for m in pool[0]["methods"]}
        trades = [n for n in methods if "To" in n and not methods[n]["view"]]
        views = [n for n in methods if methods[n]["view"]]

        def fair(name, other, owner, **given):
            """Arguments with which the method should succeed, but for those that are GIVEN."""
            args = []
            for x in methods[name]["inputs"]:
                n = x["name"]
                args.append(given[n] if n in given else soon()+100 if n == "deadline" else other if n == "peer" else coins[pools.index(other)] if n == "asset"
                            else rng.choice(people) if n in ("recipient", "to", "spender") else owner if x["type"] == "address"
                            else MAX if n.startswith("max") else 1 if n.startswith("min") else rng.randrange(1, scale//50))
            return args
        for turn in range(calls):
            who, a, other = rng.choice(people), *rng.sample(pools, 2)
            size = lambda: rng.choice([0, 1, 1000, *[rng.randrange(1, scale//5) for _ in range(6)]])
            kind = rng.random()
            if turn < 2*len(methods):       # every method gets calls that should succeed
                name, owner = list(methods)[turn % len(methods)], people[0]
                w.call(owner, a, "approve", who, scale)
                w.call(who, a, name, *fair(name, other, owner), value=scale//10 if methods[name]["payable"] else 0)
            elif kind < .1:
                w.call(who, a, "addLiquidity", rng.choice([0, 1, 1]), rng.choice([MAX, MAX, size()]), soon(), value=size())
            elif kind < .18:
                own = w.ref.at[a].state.get(("Provider.units", (who,)), 0)
                w.call(who, a, "removeLiquidity", rng.choice([own//3, own//50, own, 1, own+1]), 1, 1, soon())
            elif kind < .24:
                w.ether(who, a, size())
            elif kind < .32:
                n = rng.choice(views)
                args = [rng.choice([size(), 7*scale]) if x["type"] == "uint" else rng.choice([*people, *pools])
                        for x in methods[n]["inputs"]]
                w.call(who, a, n, *args)
            elif kind < .36:
                w.call(who, a, rng.choice(["transfer", "approve"]), rng.choice(people), size())
            else:
                n = rng.choice(trades)
                args = []
                for x in methods[n]["inputs"]:
                    args.append({"deadline": soon(), "peer": rng.choice([other]*8+[a, 0]),
                                 "asset": rng.choice([coins[pools.index(other)]]*8+coins),
                                 "recipient": rng.choice(people*3+[a, 0, other])}.get(x["name"], None))
                    if args[-1] is None:
                        args[-1] = rng.choice([MAX, MAX, MAX, size()]) if x["name"].startswith("max") else (
                            rng.choice([1, 1, 1, size()]) if x["name"].startswith("min") else size())
                w.call(who, a, n, *args, value=rng.choice([size(), size(), 0]) if methods[n]["payable"] else 0)
        # Now others refuse: a token that is not approved, a recipient that takes no ether, and the other market.
        who, (a, other) = people[1], pools
        pays = [n for n in methods if n.startswith("tokenTo") or n == "addLiquidity"]
        w.call(who, coins[0], "approve", a, 0)
        for n in pays:
            assert not w.call(who, a, n, *fair(n, other, who), value=scale//10 if methods[n]["payable"] else 0), f"{n} without an approval"
        w.call(who, coins[0], "approve", a, MAX)
        for n in pays:
            if n.startswith("tokenToEthTransfer"):
                assert not w.call(who, a, n, *fair(n, other, who, recipient=coins[0])), f"{n} to a token"
            elif not n.startswith("tokenToEth") and n != "addLiquidity":
                assert not w.call(who, a, n, *fair(n, other, who, minTokens=MAX, bought=10**60)), f"{n} beyond the other market"
                if "Transfer" in n:
                    assert not w.call(who, a, n, *fair(n, other, who, recipient=other)), f"{n} to the other market itself"
        # The third token has no use for ether either, neither for the rest of a payment nor for its part of the market.
        w.fund(coins[2])
        for n in ("ethToTokenSwapOutput", "ethToTokenTransferOutput"):
            assert not w.call(coins[2], a, n, *fair(n, other, who, bought=1000), value=scale//10**4), f"{n} gives change to a token"
        # After many random steps some have no part of the market any more.
        units = lambda who: w.ref.at[a].state.get(("Provider.units", (who,)), 0)
        assert w.call(max(people, key=units), a, "transfer", coins[2], 10**6)
        assert not w.call(coins[2], a, "removeLiquidity", 10**6, 1, 1, soon()+100), "a token takes its ether"
        w.report(f"Uniswap at 10^{len(str(scale))-1}", ["Exchange."+n for n in (
            "addLiquidity", "removeLiquidity", "receive", "ethToTokenSwapInput", "tokenToEthSwapInput",
            "tokenToTokenSwapInput", "tokenToTokenSwapOutput")])
        done |= {n for n in methods if f"Exchange.{n}" in w.gas}
    assert done == set(methods), f"never succeeded: {', '.join(sorted(set(methods)-done))}"


def lend(node, vault, client, thief, pool, calls):
    """Loans that let the borrower in through a window, and peers that call back uninvited."""
    people, rng = PEOPLE, random.Random(5)
    w = Worlds(node, people)
    v = w.deploy(people[0], *vault)
    c, t = w.deploy(people[0], *client, v), w.deploy(people[0], *thief)
    assert w.call(people[0], v, "deposit", value=10**18)
    # What a borrower may do meanwhile: repay and look at the debt, and nothing else.
    for mode, fine in enumerate((True, False, False, False, False, True, False)):
        assert w.call(people[0], t, "plan", mode)
        assert w.call(people[1], v, "borrow", t, 10**15) == fine, f"a borrower in mode {mode}"
        assert w.call(people[1], v, "unitsOf", people[0]), "the lock stays closed"
    # The pool declares no window, so even its views are closed during a transfer. It wants three different tokens.
    coins = [t, *(w.deploy(people[0], *thief) for _ in range(2))]
    a = w.deploy(people[0], *pool, *coins, 100, 4*10**6, 5*10**9)
    for mode, funds, trades in ((0, True, True), (1, False, False), (2, False, False), (3, True, False), (0, True, True)):
        for coin in coins:
            w.call(people[0], coin, "plan", mode)
        assert w.call(people[1], a, "fund", 10**20, 10**8, 10**8) == funds, f"funding with mode {mode}"
        assert w.call(people[1], a, "exchange", 0, 1, 10**18, 0) == trades, f"a trade with mode {mode}"
        assert w.call(people[1], a, "balances", 0)
    done = {n for n in w.gas}
    w.gas.clear()
    for _ in range(calls):
        who, size = rng.choice(people), rng.choice([0, 1, 10**9, rng.randrange(1, 10**17), 10**31])
        units = w.ref.at[v].state.get(("Account.units", (who,)), 0)
        kind = rng.random()
        if kind < .2:
            w.call(who, v, "deposit", value=min(size, 10**20))
        elif kind < .4:
            w.call(who, v, "withdraw", rng.choice([units, units//3, units//7, units+1, 0]))
        elif kind < .55:
            w.call(who, v, "give", rng.choice([*people, c, 0]), rng.choice([units, units//5, 0, units+1]))
        elif kind < .65:
            w.call(who, c, "plan", rng.choice([0, 0, 1, 10**6]), rng.random() < .8, rng.random() < .2)
        elif kind < .85:
            if rng.random() < .5:
                w.ether(who, c, 10**9)
            w.call(who, c, "start", rng.choice([size, 10**6, w.ref.at[v].state.get(("assets", ()), 0)]))
        elif kind < .9:
            w.call(who, v, "repay", value=rng.choice([0, 5]))
        else:
            x, y = (rng.choice([0, 1, 7, rng.randrange(1 << rng.randrange(1, 257)), MAX]) for _ in "ab")
            name = rng.choice(["root", "quotient", "afford", "owed", "unitsOf"])
            args = {"root": (x,), "quotient": (x*y & MAX, y), "afford": (x, y), "owed": (), "unitsOf": (who,)}[name]
            try:
                w.call(who, v, name, *args)
            except simulate.Stuck:
                pass        # no largest or no single answer
    w.report("Vault", ["Vault."+n for n in ("deposit", "withdraw", "give", "root", "afford")]+["Client.start"])
    done |= {n for n in w.gas}
    # No loan outlives its call, so nobody can repay from outside. Every loan above that succeeded was repaid within it.
    assert {m["name"] for m in vault[0]["methods"] if f"Vault.{m['name']}" not in done} == {"repay"}


def answers(node, caller):
    """What a caller makes of missing code, missing data and odd words, as `Abi.reply` in Lean says."""
    pair = chain.Pair(node, PEOPLE)
    a, _ = pair.deploy(PEOPLE[0], caller[1])

    def peer(name, flag, number):
        body = lambda kind, x: f"method {name_of[kind]}() returns ({kind}) {{ return {x} }}" if x is not None else (
            f"method {name_of[kind]}() {{ return }}")
        name_of = {"bool": "ok", "uint256": "n"}
        text = "\n".join([f"contract {name}", "method ping() { return }", body("bool", flag), body("uint256", number),
                          body("bool", flag).replace(" ok()", " maybe()")])
        return pair.deploy(PEOPLE[0], codegen.compile(ir.parse(text), codegen.Options(packing=False)))[0]
    #                                               a: nothing  b: bool  c: uint  d: bool?
    table = {0x123456: (False, False, False, False), peer("Silent", None, None): (True, False, False, True),
             peer("Fine", 1, 7): (True, True, True, True), peer("Refuses", 0, 0): (True, False, True, False),
             peer("Odd", 2, MAX >> 1): (True, False, True, False)}
    for target, expected in table.items():
        for method, want in zip("abcd", expected):
            ok, _, _ = pair.call(PEOPLE[1], a, chain.calldata(f"{method}(address)", target))
            assert ok == want, f"method {method} of peer {target:#x} {'succeeds' if ok else 'fails'}"
    print(f"  {len(table)} kinds of peers are understood correctly")


def twins(node, pot, calls):
    """One source with its mathematics inline and in a library: both contracts give the same answers."""
    w, rng = Worlds(node, PEOPLE), random.Random(7)
    both = [w.deploy(PEOPLE[0], *pot), w.deploy(PEOPLE[0], *apart(w, PEOPLE[0], pot[0]))]
    for _ in range(calls):
        who, name = rng.choice(PEOPLE), rng.choice(["add"]*3+["remove"]*2+["sizeOf", "amounts", "totalUnits", "unitsOf"])
        units = w.ref.at[both[0]].state.get(("Member.units", (who,)), 0)
        size = lambda: rng.choice([0, 1, 7, rng.randrange(1 << rng.randrange(1, 101)), 10**30, MAX])
        args = {"add": (size(), size()), "remove": (rng.choice([units, units//3, units+1, 1, 0]),), "unitsOf": (who,)}.get(name, ())
        same = {(w.call(who, a, name, *args), w.reply) for a in both}
        assert len(same) == 1, f"the two packages differ in {name}{args}"
    return w


def pots(node, pot, calls):
    """The two of `twins`, and libraries that do something else."""
    w = twins(node, pot, calls)
    # Nothing but the right library lets a computation through.
    options = codegen.Options(packing=False)
    program, _ = stock.lower(pot[0])
    _, asked = placement.split(program, 1)
    (f,) = [m.name for m in asked.methods]
    wrong = {"reverts": "{ revert }", "returns nothing": "{ return }",
             "returns two words": "returns (uint256, uint256) { return 0, 0 }"}
    bad = {"is missing": 0x123456} | {k: w.pair.deploy(PEOPLE[0], codegen.compile(ir.parse(
        f"contract Bad\nmethod {f}(uint256 a) {v}"), options))[0] for k, v in wrong.items()}
    for what, address in bad.items():
        a, _ = w.pair.deploy(PEOPLE[0], placement.compile(program, address, options)[0])
        for data in (chain.calldata("sizeOf()"), chain.calldata("add(uint256,uint256)", 5, 5)):
            ok, reply, _ = w.pair.call(PEOPLE[0], a, data)
            assert not ok and not reply, f"a library that {what} is trusted"
    print(f"  a library that {', '.join(bad)} is refused")
    # With less gas than claimed the library may run out of it. Then the whole call reverts.
    a, seen = w.deploy(PEOPLE[0], *apart(w, PEOPLE[0], pot[0])), set()
    assert w.call(PEOPLE[0], a, "add", 10**25+7, 10**29+3)
    size = interp.encode(math.isqrt((10**25+7)*(10**29+3)))
    row = {"to": chain.address(a), "data": "0x"+chain.calldata("sizeOf()").hex()}
    top = w.pair.limit(a, chain.calldata("sizeOf()"))
    # The first successful call can be exactly at the bound, between samples.
    for gas in (*range(21100, top, 41), top):
        try:
            out = node.rpc("eth_call", {**row, "gas": hex(gas)}, "latest")
        except RuntimeError as e:
            assert e.args[0]["message"].endswith("OutOfGas"), e
            out = chain.Reverted(b"")
        trace = node.rpc("debug_traceCall", {**row, "gas": hex(gas)}, "latest", {"tracer": "callTracer"})
        inner = [x.get("error") for x in trace.get("calls", [])]
        fails = isinstance(out, chain.Reverted)
        assert fails and not out.data or not fails and bytes.fromhex(out[2:]) == size, f"with {gas} gas: {out}"
        assert not any(inner) or fails, f"with {gas} gas the library fails and the method does not"
        if gas == top:
            assert not fails and inner == [None], (gas, out, inner)
        seen.add(("fails" if fails else "answers", len(inner), any(inner)))
    assert {("fails", 1, True), ("answers", 1, False)} <= seen, seen
    print("  a library that runs out of gas takes the whole call with it")
    # A constructor keeps the mathematics that it needs. No library has to be there yet.
    root = build("tests/core/small/SharedRoot.hence")
    apart_ = placement.compile(stock.lower(root[0])[0], 0x123456, options)[0]
    a, _ = w.pair.deploy(PEOPLE[0], apart_, (bad["is missing"],))
    assert int(node.rpc("eth_getStorageAt", chain.address(a), "0x1", "latest"), 16) == 10**6
    ok, reply, _ = w.pair.call(PEOPLE[0], a, chain.calldata("of(uint256)", 4))
    assert not ok and not reply
    print("  a constructor computes with its own copy")
    w.report("Pot", ["Pot."+n for n in ("add", "remove", "sizeOf")])


def pairs(node, wide):
    """Numbers of two words as arguments and results of a call."""
    w, rng = Worlds(node, PEOPLE), random.Random(3)
    a, b = w.deploy(PEOPLE[0], *wide), w.deploy(PEOPLE[1], *wide)
    fine = [w.call(rng.choice(PEOPLE), a, "through", b, x) for x in (
        0, 1, MAX, MAX+1, (1 << 511)-4, (1 << 511)-3, (1 << 512)-1, *(rng.randrange(1 << rng.randrange(1, 513)) for _ in range(30)))]
    assert fine[:7] == [True]*5+[False]*2, fine[:7]
    print(f"  {len(fine)} pairs of words went through a call, {fine.count(False)} were refused")


def rounds(node, token, feed):
    """The histories that independent authors wrote for contracts this compiler was not made for."""
    for name in ("Cellar", "Pledge"):
        contract = build(f"tests/core/round/{name}/{name}.hence")
        plan = json.loads((ROOT/f"tests/core/round/{name}/scenarios.json").read_text())
        steps = 0
        for title, history in plan["histories"].items():
            w = Worlds(node, PEOPLE)
            who = dict(zip(plan["accounts"], PEOPLE))
            for coin, amounts in plan["tokens"].items():
                who[coin] = w.deploy(PEOPLE[0], *token, 10**30)
                for p in PEOPLE[1:]:
                    assert w.call(PEOPLE[0], who[coin], "transfer", p, amounts.get(plan["accounts"][PEOPLE.index(p)], 0))
                rest = 10**30-sum(v for p, v in amounts.items() if who[p] != PEOPLE[0])-amounts.get(plan["accounts"][0], 0)
                assert w.call(PEOPLE[0], who[coin], "transfer", 0xdead, rest)
            named = lambda xs: [who.get(x, 0) if isinstance(x, str) else x for x in xs]

            def answer(rows):
                for source, table in rows.items():
                    assert len(table) < 2, "one answer is supported"
                    assert w.call(PEOPLE[0], who[source], "plan", len(table), table[0][2][0] if table else 0)
            for source in plan.get("contracts", {}):
                who[source] = w.deploy(PEOPLE[0], *feed)
            answer(plan.get("contracts", {}))
            a = who["this"] = w.deploy(who[plan["deploy"]["sender"]], *contract, *named(plan["deploy"]["args"]))
            begun = node.now
            for coin in plan["tokens"]:
                for p in PEOPLE:
                    assert w.call(p, who[coin], "approve", a, MAX)
            passed = 0
            for s in history:
                answer(s.get("set", {}))
                method = s["call"].split("(")[0]
                shown = f"{name}, {title}: {method}{tuple(s['args'])}"
                # Times count from the previous step, and preparation took some seconds here.
                passed += s.get("time", 0)
                node.now = max(node.now, begun+passed-1)
                ok = w.call(who[s["sender"]], a, method, *named(s["args"]), value=s.get("value", 0))
                assert ok == ("return" in s), f"{shown} {'succeeds' if ok else 'fails'}"
                if ok:
                    assert w.reply == interp.encode(*named(s["return"])), f"{shown}: returns {w.reply.hex()}"
                    mine = [e for at, e, *_ in w.ref.logs if at == a]
                    assert mine == [e[0] for e in s.get("events", mine)], f"{shown}: events {mine}"
                    got = [xs for at, _, *xs in w.ref.logs if at == a]
                    assert got == [named(e[1:]) for e in s.get("events", [])] or "events" not in s, f"{shown}: events {got}"
                elif s["error"]:
                    e = next(e for e in contract[0]["errors"] if e["name"] == s["error"][0])
                    assert w.failed[:4] == selector(e["signature"]).to_bytes(4, "big"), f"{shown}: reason {w.failed.hex()}"
                else:
                    assert w.failed == b"", f"{shown}: reason {w.failed.hex()}"
                for view, args, values in s.get("views", []):
                    assert w.call(PEOPLE[0], a, view.split("(")[0], *named(args)) and w.reply == interp.encode(*named(values)), (
                        f"{shown}: afterwards {view} is {w.reply.hex()}")
                for coin, balances in s.get("tokens", {}).items():
                    for p, v in balances.items():
                        assert w.call(PEOPLE[0], who[coin], "balanceOf", who[p])
                        assert int.from_bytes(w.reply, "big") == v, f"{shown}: {p} has {int.from_bytes(w.reply, 'big')} {coin}"
                steps += 1
        print(f"  {name}: {len(plan['histories'])} histories with {steps} calls as their author expected")


PEOPLE = [0xa11ce000+i for i in range(3)]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("tests", nargs="*", default=["exchange", "pool", "library", "market", "lend", "rounds", "answers"])
    ap.add_argument("--calls", type=int, default=150)
    ap.add_argument("--packages", type=Path, metavar="FOLDER", help="verified packages. Whichever contract is among them has to have the code there")
    a = ap.parse_args()
    global PACKAGES
    PACKAGES = core_unproved.Packages(a.packages)
    start = time.time()
    token = build("examples/fixed/Token.hence")
    with chain.anvil() as node:
        if "exchange" in a.tests:
            exchange(node, token, build("examples/core/Exchange.hence"))
        if "pool" in a.tests:
            shares, pool = build("examples/core/CurveLP.hence"), build("examples/core/ThreePool.hence")
            pool3(node, token, pool, shares, a.calls)
            withdrawals(node, token, pool, shares, 6)
            # The proof is about one of the two layouts. The other one is code of this compiler too.
            other = build("examples/core/ThreePool.hence", apart=core_unproved.shares(pool[1]))
            assert core_unproved.shares(other[1]) != core_unproved.shares(pool[1]), "both builds have the same layout, so the second shows nothing"
            pool3(node, token, other, shares, a.calls, (10**24, 10**14))
            withdrawals(node, token, other, shares, 6, (10**18, 10**28))
        if "library" in a.tests:
            pots(node, build("examples/core/Pot.hence"), a.calls)
            pool3(node, token, build("examples/core/ThreePool.hence"), build("examples/core/CurveLP.hence"), a.calls,
                  (10**18,), separate=True)
        if "market" in a.tests:
            pool = build("examples/core/uniswap/Exchange.hence")
            factory = build("examples/core/uniswap/Factory.hence", ["examples/core/uniswap/Exchange.hence"])
            market(node, token, pool, factory, a.calls)
        if "answers" in a.tests:
            answers(node, build("tests/core/Peers.hence"))
            pairs(node, build("tests/core/Wide.hence"))
        if "rounds" in a.tests:
            rounds(node, token, build("tests/core/Feed.hence"))
        if "lend" in a.tests:
            lend(node, *map(build, ("tests/core/spec/Vault.hence", "tests/core/spec/Client.hence", "tests/core/Thief.hence",
                                    "examples/core/Exchange.hence")), a.calls)
    if a.packages and not PACKAGES.same:
        raise SystemExit(f"none of these contracts is in {a.packages}")
    print(f"all three worlds agree; {time.time()-start:.0f} s"+(f"; the proved code of {', '.join(sorted(PACKAGES.same))}" if a.packages else ""))


if __name__ == "__main__":
    main()
