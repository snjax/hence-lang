#!/usr/bin/env python3
"""Stock lowering against an independent interpreter of specifications.

Every specification of the corpus is exported, lowered and compiled. Random
calls then run three times: the specification itself (tests/core/spec/simulate.py),
the lowered IR and the bytecode on Anvil. Status, failure data, results, logs
and storage must agree. Unknown updates are judged by the integer solutions of
the invariants, which are linear in the unknown once all else is a number.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import random
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT/"tests/core/spec")]
import simulate
from simulate import Revert, Stuck
from backend.core import chain, codegen, interp, ir, stock
from backend.core.evm import MAX, selector

PEOPLE = [0xa11ce000+i for i in range(4)]
DOMAIN = 60001      # two unknown values are enumerated, so these examples keep them small


class Unjudged(Exception):
    """The reference cannot decide this call."""


class Run(simulate.Run):
    """The reference with a commit that covers several unknown values."""
    def rules(self, state, old, keys):
        """Every invariant instance as numbers (L, R) with the meaning L <= R."""
        out = []

        def compare(e, env):
            if isinstance(e, int):
                return [(1, e)]
            if e[0] == "ite" and e[3] == 0:
                return compare(e[1], env)+compare(e[2], env)
            if e[0] not in ("eq", "le", "lt"):
                return [(1, self.eval(e, env, state))]
            a, b = (self.eval(x, env, state) for x in e[1:])
            return {"eq": [(a, b), (b, a)], "le": [(a, b)], "lt": [(a+1, b)]}[e[0]]
        for i in self.c.spec["invariants"]:
            r = i["rule"]
            if r[0] == "holds":
                out += compare(r[1], [])
            elif r[0] == "every":
                for k in keys:
                    out += compare(r[2], [k]*len(r[1]))
            elif r[0] == "sum":
                a, b = sum(v for (t, _), v in state.items() if t == r[1]), self.eval(r[2], [], state)
                out += [(a, b), (b, a)]
            elif old is not None:
                n, d, n1, d1 = (self.eval(e, [], s) for s in (old, state) for e in r[1:])
                out.append((n*d1, n1*d))
        return out

    def commit(self, first):
        places = {}
        for table, keys, how, x in self.updates:
            places.setdefault((table, keys), []).append((how, x))
        state, unknown = dict(self.state), []
        for place, ds in places.items():
            kinds = [h for h, _ in ds]
            if "set" in kinds and len(ds) != 1:
                raise Stuck(f"two updates of {place}")
            total = {h: sum(x for k, x in ds if k == h) for h in ("add", "sub")}
            if total["sub"] > self.state.get(place, 0):
                raise Revert(f"uncovered debit of {place}")
            if "solve" in kinds:
                unknown.append((place, total["add"], next(x for h, x in ds if h == "solve")))
                state[place] = 0
            else:
                state[place] = ds[0][1] if kinds == ["set"] else self.state.get(place, 0)-total["sub"]+total["add"]
        keys = {k for (_, ks) in state for k in ks} | {0}
        old = None if first else self.state

        def gaps(*xs):
            trial = dict(state)
            trial.update(zip((p for p, _, _ in unknown), xs))
            return [r-l for l, r in self.rules(trial, old, keys)]
        if unknown:
            for (place, _, _), x in zip(unknown, self.solutions(gaps, unknown)):
                state[place] = x
        for (table, _), v in state.items():
            top = simulate.bound(self.c.types[table])
            if top is not None and v >= top:
                raise Revert(f"{table} leaves its type")
        if self.updates or first:
            if any(l > r for l, r in self.rules(state, old, keys)):
                raise Stuck("an invariant breaks")
            if any(v > MAX for v in state.values()):
                raise Stuck("a value has no representation")
        self.c.state = state

    @staticmethod
    def solutions(gaps, unknown):
        n = len(unknown)
        base = gaps(*[0]*n)
        slopes = [[b-a for a, b in zip(base, gaps(*[int(i == j) for i in range(n)]))] for j in range(n)]
        probe = [random.randrange(1000) for _ in range(n)]
        if gaps(*probe) != [a+sum(s[i]*x for s, x in zip(slopes, probe)) for i, a in enumerate(base)]:
            raise Unjudged("the invariants are not linear in the unknown values")

        def interval(c, s, least):
            lo, hi = least, None
            for a, k in zip(c, s):          # a + k*x >= 0
                if k > 0:
                    lo = max(lo, -(a//k))
                elif k < 0:
                    hi = a//-k if hi is None else min(hi, a//-k)
                elif a < 0:
                    return 1, 0
            return lo, hi
        if n == 1:
            (_, least, how), = unknown
            lo, hi = interval(base, slopes[0], least)
            if hi is not None and lo > hi:
                raise Revert("no value satisfies the invariants")
            if how == "greatest" and hi is None or how == "only" and lo != hi:
                raise Stuck("no single best value")
            return [hi if how == "greatest" else lo]
        if n != 2 or any(how != "only" for _, _, how in unknown):
            raise Unjudged("too many unknown values")
        found = []
        for x in range(unknown[0][1], DOMAIN):
            lo, hi = interval([a+k*x for a, k in zip(base, slopes[0])], slopes[1], unknown[1][1])
            if hi is None or hi > lo:
                raise Stuck("no single solution")
            if lo == hi:
                found.append([x, lo])
        if not found:
            raise Revert("no value satisfies the invariants")
        if len(found) > 1:
            raise Stuck("no single solution")
        return found[0]


simulate.Run = Run


def export(path):
    r = subprocess.run(["lake", "env", "lean", "--run", "scripts/core_spec.lean", str(path)], cwd=ROOT,
                       capture_output=True, text=True)
    return json.loads(r.stdout) if r.returncode == 0 and r.stdout else None


def number(rng, state):
    kind = rng.random()
    if kind < .3 and state:
        x = rng.choice(list(state.values()))
        return max(0, rng.choice([x, x+1, x-1, x//2, x//3, 2*x]))
    if kind < .8:
        return rng.randrange(rng.choice([2, 5, 20, 100, 1000, 10**5, 10**12]))
    return rng.choice([0, 1, MAX, MAX-1, 1 << 255, 1 << 128, rng.randrange(1 << 200)])


def arguments(rng, slots, state, places):
    out = []
    for s in slots:
        for _ in range(s.get("count", 1)):
            t = s["type"]
            if t == "address":
                out.append(rng.choice(places) if rng.random() < .97 else 1 << 160)
            elif t == "bool":
                out.append(rng.choice([0, 1, 0, 1, 0, 1, 2]))
            elif isinstance(t, list) and t[0] == "index":
                out.append(rng.randrange(t[1]) if rng.random() < .95 else rng.choice([t[1], MAX]))
            else:
                out.append(min(number(rng, state), MAX))
    return out


def answered(m, result):
    """The return data of a method. The reference counts strings: "", "\\0", "\\1" and so on."""
    values = list(result) if isinstance(result, tuple) else [result]
    if [s["abi"] for s in m["outputs"]] != ["string"]:
        assert all(s["abi"] != "string" for s in m["outputs"]), "a string among other results"
        return interp.encode(*values)
    n, size = values[0], 0
    while n >= 256**size:
        n, size = n-256**size, size+1
    return interp.encode(32, size)+n.to_bytes(size, "big")+bytes(-size % 32)


def failure(spec, message):
    """What the failure returns, as far as the reference tells."""
    m = re.match(r"line \d+: (.*)", message, re.S)
    if not m or m[1] == "require":
        return b"", True
    e = next((e for e in spec["errors"] if e["name"] == m[1]), None)
    if e:
        return selector(e["signature"]).to_bytes(4, "big"), False
    return interp.reason(m[1]), True


def logs(spec, address, items):
    out = []
    for _, name, *xs in items:
        e = next(e for e in spec["events"] if e["name"] == name)
        flags = [s["indexed"] for s in e["inputs"] for _ in range(s.get("count", 1))]
        out.append((address, (ir.Event(name, tuple(stock.abi_type(s) for s in e["inputs"]), ()).topic,
                              *(x for x, i in zip(xs, flags) if i)),
                    interp.encode(*(x for x, i in zip(xs, flags) if not i))))
    return out


def check(node, name, spec, out, calls, seed):
    rng = random.Random(seed)
    pair, ref = chain.Pair(node, PEOPLE[:3]), simulate.World()
    for p in PEOPLE[:3]:
        ref.ether[p] = 10**24
    stats = {"ok": 0, "reverted": 0, "stuck": 0, "unjudged": 0, "gas": 0}

    def same_state(a, b):
        got = {(f, k): v for (_, k, f), v in pair.world.at(a).storage.items() if v}
        want = {k: v for k, v in ref.at[b].state.items() if v}
        assert got == want, f"state {got}, specification {want}"
    for _ in range(60):
        args = arguments(rng, spec["constructor"]["inputs"], {}, PEOPLE)
        ref.time = node.now+1
        # Both worlds use the same address.
        ref.next = interp.create_address(PEOPLE[0], int(node.rpc(
            "eth_getTransactionCount", chain.address(PEOPLE[0]), "latest"), 16))-1
        try:
            b = ref.deploy(spec, PEOPLE[0], *args)
            break
        except (Revert, Stuck):
            continue
    else:
        return None
    a, _ = pair.deploy(PEOPLE[0], out, args)
    assert a == b, f"deployment with {args} reverted"
    same_state(a, b)
    ref.logs.clear()
    methods = [m for m in spec["methods"]]
    for _ in range(calls):
        m = rng.choice([m for m in methods if not m["view"]] or methods) if rng.random() < .8 else rng.choice(methods)
        args = arguments(rng, m["inputs"], ref.at[b].state, PEOPLE+[0, a])
        sender = rng.choice(PEOPLE[:3])
        value = rng.choice([0]*20+[1]) if not m["payable"] else rng.choice([0, 1, 10**9])
        shown = f"{m['name']}{tuple(args)} from {sender:#x}"
        ref.time = node.now+1
        ref.logs.clear()
        saved = dict(ref.at[b].state)
        try:
            result = ref.call(sender, b, m["signature"], *args, value=value)
            want = True, answered(m, result), True
        except Revert as e:
            want = False, *failure(spec, str(e))
        except Stuck:
            stats["stuck"] += 1
            ref.at[b].state = saved
            continue
        except Unjudged:
            stats["unjudged"] += 1
            ref.at[b].state = saved
            continue
        try:
            ok, reply, gas = pair.call(sender, a, chain.calldata(m["signature"], *args), value)
        except AssertionError as e:
            raise AssertionError(f"{shown}: bytecode against IR: {e}") from None
        assert ok == want[0], f"{shown}: {'succeeds' if ok else 'fails'}, the specification says otherwise"
        assert reply == want[1] if want[2] else reply[:4] == want[1], f"{shown}: returns {reply.hex()}, not {want[1].hex()}"
        if ok:
            same_state(a, b)
            assert pair.world.logs == logs(spec, a, ref.logs), f"{shown}: logs"
        stats["ok" if ok else "reverted"] += 1
        stats["gas"] += pair.claimed
        pair.claimed = 0
    return stats


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("files", nargs="*")
    ap.add_argument("--calls", type=int, default=60)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--keep", action="store_true", help="continue after a failure")
    a = ap.parse_args()
    files = [Path(f) for f in a.files] or [ROOT/"examples/fixed/Token.hence", *sorted(ROOT.glob("tests/core/*.hence"))]+[
        f for d in ("examples/auto", "examples/core/migrated", "tests/core/round") for f in sorted(ROOT.glob(d+"/**/*.hence"))]
    start, total, failed, refused = time.time(), {}, [], []
    with ThreadPoolExecutor(4) as pool:
        specs = list(pool.map(export, files))
    done = 0
    with chain.anvil() as node:
        for f, spec in zip(files, specs):
            name = f.stem
            if spec is None:
                refused.append(f"{name}: not in the Core language")
                continue
            try:
                program, _ = stock.lower(spec)
                out = codegen.compile(program, codegen.Options(packing=False))
            except ir.IRError as e:
                refused.append(f"{name}: {e}")
                continue
            try:
                s = check(node, name, spec, out, a.calls, a.seed)
            except (AssertionError, interp.Broken) as e:
                failed.append(f"{name}: {e}")
                print("FAIL", failed[-1][:600])
                if not a.keep:
                    sys.exit(1)
                continue
            if s is None:
                refused.append(f"{name}: no constructor arguments found")
                continue
            done += 1
            if a.files:
                print(name, len(out.runtime), "B", s)
            for k, v in s.items():
                total[k] = total.get(k, 0)+v
    for r in refused:
        print("not covered:", r)
    print(f"{done} specifications agree, {len(failed)} fail, {len(refused)} not covered; {total}; {time.time()-start:.0f} s")
    sys.exit(bool(failed))
