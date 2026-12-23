#!/usr/bin/env python3
"""Contracts that call each other, lowered from their specifications.

The pools trade real Token contracts. Every transaction runs in
the specification interpreter, the IR interpreter and on Anvil. Trades that
fail after the first transfer must leave no trace.
"""
import argparse
from pathlib import Path
import random
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT/"scripts"), str(ROOT/"tests/core/spec")]
import simulate
from simulate import Revert
import test_core_stock as single
from backend.core import chain, codegen, interp, stock

MAX = (1 << 256)-1


class Worlds:
    """Several contracts at the same addresses everywhere."""
    def __init__(self, node, people):
        self.node, self.people = node, people
        self.pair, self.ref = chain.Pair(node, people), simulate.World()
        for p in people:
            self.ref.ether[p] = 10**24
        self.specs, self.gas, self.count = {}, {}, {True: 0, False: 0}

    def deploy(self, sender, spec, out, *args, value=0):
        nonce = int(self.node.rpc("eth_getTransactionCount", chain.address(sender), "latest"), 16)
        self.ref.next = interp.create_address(sender, nonce)-1
        self.ref.time = self.node.now+1
        b = self.ref.deploy(spec, sender, *args, value=value)
        a, r = self.pair.deploy(sender, out, args, value)
        assert a == b, "deployment differs"
        self.specs[a] = spec
        self.compare()
        return a

    def compare(self):
        for a in self.specs:
            got = {(f, k): v for (_, k, f), v in self.pair.world.at(a).storage.items() if v}
            want = {k: v for k, v in self.ref.at[a].state.items() if v}
            assert got == want, f"state of {self.specs[a]['name']}: {got}, specification {want}"

    def call(self, sender, a, name, *args, value=0):
        spec = self.specs[a]
        m = next(m for m in spec["methods"] if m["name"] == name)
        shown = f"{spec['name']}.{name}{args}"
        self.ref.time = self.node.now+1
        self.ref.logs.clear()
        try:
            r = self.ref.call(sender, a, m["signature"], *args, value=value)
            want = interp.encode(*(r if isinstance(r, tuple) else (r,)))
            ok = True
        except Revert as e:
            ok, (want, whole) = False, single.failure(spec, str(e))
        try:
            got, reply, gas = self.pair.call(sender, a, chain.calldata(m["signature"], *args), value)
        except AssertionError as e:
            raise AssertionError(f"{shown}: bytecode against IR: {e}") from None
        assert got == ok, f"{shown}: {'succeeds' if got else 'fails'}, the specification says otherwise"
        assert reply == want or not ok and not whole, f"{shown}: returns {reply.hex()}, not {want.hex()}"
        self.compare()
        if ok:
            logs = [x for item in self.ref.logs for x in single.logs(self.specs[item[0]], item[0], [item])]
            assert self.pair.world.logs == logs, f"{shown}: logs {self.pair.world.logs}, specification {logs}"
            self.gas.setdefault(f"{spec['name']}.{name}", []).append(gas)
        self.count[ok] += 1
        return ok


    def report(self, title, methods):
        """Successful calls and the gas of whole transactions."""
        print(f"{title}: {self.count[True]} succeed, {self.count[False]} fail; mean gas " + ", ".join(
            f"{m.split('.')[1]} {sum(xs)//len(xs):,}" for m in methods if (xs := self.gas.get(m))))


def build(path):
    spec = single.export(ROOT/path)
    program, notes = stock.lower(spec)
    out = codegen.compile(program, codegen.Options(packing=False))
    print(f"{spec['name']}: {len(out.runtime):,} B")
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
    cell = ("Account", (a,), "Account.balance")
    held = w.pair.world.at(coins[1]).storage[cell]
    w.node.many([("anvil_impersonateAccount", chain.address(a)), ("anvil_setBalance", chain.address(a), hex(10**18))])
    w.pair.world.at(a).balance = w.ref.ether[a] = 10**18
    w.pair.world.at(a).nonce = int(w.node.rpc("eth_getTransactionCount", chain.address(a), "latest"), 16)
    assert w.call(a, coins[1], "transfer", PEOPLE[2], held), "the drain fails"
    before = w.pair.world.at(coins[0]).storage[cell]
    assert not w.call(PEOPLE[1], a, method, 0, 1, amount, 0), "a trade without funds succeeds"
    assert w.pair.world.at(coins[0]).storage[cell] == before


def quote(w, a, amount):
    try:
        return w.ref.call(PEOPLE[1], a, "get_dy", 0, 1, amount)
    except Revert:
        return 0


def pool3(node, token, pool, shares, calls):
    """Every method of the three-coin pool in random order."""
    people, unit = PEOPLE, [1, 10**12, 10**12]
    for seed, scale in enumerate((10**18, 10**24, 10**28, 10**14)):
        rng = random.Random(seed)
        w = Worlds(node, people)
        coins = [w.deploy(people[0], *token, 10**40) for _ in range(3)]
        nonce = int(node.rpc("eth_getTransactionCount", chain.address(people[0]), "latest"), 16)
        s = w.deploy(people[0], *shares, interp.create_address(people[0], nonce+1))
        a = w.deploy(people[0], *pool, people[0], *coins, s, rng.choice([2, 85, 2000, 10**6-1]),
                     rng.choice([0, 4*10**6, 5*10**9]), rng.choice([0, 5*10**9, 10**10]))
        for c in coins:
            for p in people[1:]:
                w.call(people[0], c, "transfer", p, 10**33)
            for p in people:
                w.call(p, c, "approve", a, MAX)
        assert w.call(people[0], a, "add_liquidity", *(max(1, scale*rng.randrange(1, 9)//u) for u in unit), 0)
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
            "exchange", "add_liquidity", "remove_liquidity", "remove_liquidity_imbalance", "remove_liquidity_one_coin")])
        amount = scale//100
        while amount and not quote(w, a, amount):
            amount = amount*10 if amount < scale*100 else 0
        if amount:
            drain(w, a, coins, amount, "exchange")
        else:
            print("  no trade pays, the failing transfer is not exercised here")


PEOPLE = [0xa11ce000+i for i in range(3)]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("tests", nargs="*", default=["exchange", "pool"])
    ap.add_argument("--calls", type=int, default=150)
    a = ap.parse_args()
    start = time.time()
    token = build("examples/fixed/Token.hence")
    with chain.anvil() as node:
        if "exchange" in a.tests:
            exchange(node, token, build("examples/core/Exchange.hence"))
        if "pool" in a.tests:
            pool3(node, token, build("examples/core/ThreePool.hence"), build("tests/core/ShareToken.hence"), a.calls)
    print(f"all three worlds agree; {time.time()-start:.0f} s")


if __name__ == "__main__":
    main()
