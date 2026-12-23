#!/usr/bin/env python3
"""Contracts that call each other, lowered from their specifications.

The three-coin exchange trades real Token contracts. Every transaction runs in
the specification interpreter, the IR interpreter and on Anvil. Trades that
fail after the first transfer must leave no trace.
"""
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


def build(path):
    spec = single.export(ROOT/path)
    program, notes = stock.lower(spec)
    return spec, codegen.compile(program, codegen.Options(packing=False))


def main():
    start, rng = time.time(), random.Random(7)
    people = [0xa11ce000+i for i in range(3)]
    token, pool = build("examples/fixed/Token.hence"), build("examples/core/Exchange.hence")
    print(f"Token {len(token[1].runtime)} B, Exchange {len(pool[1].runtime)} B")
    unit = [1, 10**12, 10**12]
    with chain.anvil() as node:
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
            # The pool pays with coins it does not have: the first transfer must be undone.
            i, j = 0, 1
            held = w.pair.world.at(coins[j]).storage[("Account", (a,), "Account.balance")]
            w.node.many([("anvil_impersonateAccount", chain.address(a)), ("anvil_setBalance", chain.address(a), hex(10**18))])
            for side in (w.pair.world.at(a), ):
                side.balance = 10**18
            w.ref.ether[a] = 10**18
            w.pair.world.at(a).nonce = int(node.rpc("eth_getTransactionCount", chain.address(a), "latest"), 16)
            assert w.call(a, coins[j], "transfer", people[2], held), "the drain fails"
            before = w.pair.world.at(coins[i]).storage[("Account", (a,), "Account.balance")]
            assert not w.call(people[1], a, "exchange", i, j, scale, 0), "a trade without funds succeeds"
            assert w.pair.world.at(coins[i]).storage[("Account", (a,), "Account.balance")] == before
            xs = w.gas["Exchange.exchange"]
            print(f"scale 10^{len(str(scale))-1}: {w.count[True]} succeed, {w.count[False]} fail, exchange "
                  f"{min(xs):,} to {max(xs):,} gas, mean {sum(xs)//len(xs):,}")
    print(f"all three worlds agree; {time.time()-start:.0f} s")


if __name__ == "__main__":
    main()
