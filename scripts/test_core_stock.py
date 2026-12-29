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
from dataclasses import replace
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
import random
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT/"tests/core/spec")]
import simulate
from core_corpus import CORPUS
from simulate import Revert, Stuck
from backend.core import chain, codegen, computed, interp, ir, solve, stock
from backend.core.evm import MAX, selector

PEOPLE = [0xa11ce000+i for i in range(4)]
# Constructor arguments and calls that have to succeed, given the time of the deployment. Random calls of
# these sources hardly ever get past the conditions on times.
PLANS = {"tests/core/small/Ramp.hence": [
    lambda now: ([1000, 5000, 2*now], [("move()", [])]*2),
    lambda now: ([5000, 1000, 2*now], [("move()", [])]*2)]}
# Updates that meet in one entry: all three sides are the same, or two of them.
MEETING = [(a, b, c, n, m) for a in range(3) for b in range(3) for c in range(3) for n, m in ((100, 0), (400, 500), (1, 899))
           if len({a, b, c}) == 1 or a == c != b and m <= 100 or b == c != a and n <= 100]
DOMAIN = 60001      # two unknown values are enumerated, so these examples keep them small


class Unjudged(Exception):
    """The reference cannot decide this call."""


class Large(Stuck):
    """A number of the state outgrows its word. The engine has no place for it."""


class Run(simulate.Run):
    """The reference with a commit that covers several unknown values."""
    def rules(self, state, old, keys, without=()):
        """Every invariant instance as numbers (L, R) with the meaning L <= R, except for the rules about the fields WITHOUT."""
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
            if without and without.intersection([*computed.tables_of(r), *([r[1]] if r[0] == "sum" else [])]):
                continue
            if r[0] == "holds":
                out += compare(r[1], [])
            elif r[0] == "every":
                for k in keys:
                    out += compare(r[2], [k]*len(r[1]))
            elif r[0] == "sum":
                a, b = sum(v for (t, _), v in state.items() if t == r[1]), self.eval(r[2], [], state)
                out += [(a, b), (b, a)]
            elif r[0] == "adds":
                for gap in self.gaps(r, state):
                    out += [(gap, 0), (0, gap)]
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
            if any(l > r for l, r in self.rules(state, old, keys, {t for (t, _), _, _ in unknown})):
                raise Unjudged("a rule without the unknown values breaks. The source is wrong, and the code does not test it")
            for (place, _, _), x in zip(unknown, self.solutions(gaps, unknown)):
                state[place] = x
        for (table, _), v in state.items():
            top = simulate.bound(self.c.types[table])
            if top is not None and v >= top:
                raise Revert(f"{table} leaves its type")
        if self.updates or first:
            if any(l > r for l, r in self.rules(state, old, keys)):
                raise Stuck("an invariant breaks")
            if any(v > MAX for v in stored(self.c.spec, state).values()):
                raise Large("a value has no representation")
        self.c.state = state

    @staticmethod
    def solutions(gaps, unknown):
        n = len(unknown)
        base = gaps(*[0]*n)
        slopes = [[b-a for a, b in zip(base, gaps(*[int(i == j) for i in range(n)]))] for j in range(n)]
        probe = [random.randrange(1000) for _ in range(n)]
        linear = [a+sum(s[i]*x for s, x in zip(slopes, probe)) == g for i, (a, g) in enumerate(zip(base, gaps(*probe)))]
        if not all(linear):
            # One value may follow from the linear rules alone. The others then accept or refuse it.
            if n != 1 or unknown[0][2] != "only":
                raise Unjudged("the invariants are not linear in the unknown values")
            base, slopes = [a for a, k in zip(base, linear) if k], [[a for a, k in zip(slopes[0], linear) if k]]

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
                raise (Stuck if all(linear) else Unjudged)("no single best value")
            if min(gaps(lo)) < 0 and not all(linear):
                raise Revert("no value satisfies the invariants")
            return [hi if how == "greatest" else lo]
        if n != 2 or any(how != "only" for _, _, how in unknown):
            raise Unjudged("too many unknown values")
        rows = [*zip(base, *slopes)]
        equations = [r for r in rows if tuple(-x for x in r) in rows]
        for (a, b, c), (d, e, f) in combinations(equations, 2):
            if det := b*f-c*e:
                x, y = Fraction(c*d-a*f, det), Fraction(a*e-b*d, det)
                if x.denominator != 1 or y.denominator != 1 or x < unknown[0][1] or y < unknown[1][1] or min(gaps(int(x), int(y))) < 0:
                    raise Revert("no value satisfies the invariants")
                return [int(x), int(y)]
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


# The corpus sources that this test cannot run, with the start of the reason. Any other set is a failure.
BEYOND = {
    # This test has no other contract that they could create or that creates them, and no arguments fit them by chance.
    "tests/core/small/Maker.hence": "Maker creates Box",
    "tests/core/small/MakerOfClocked.hence": "MakerOfClocked creates Clocked",
    "tests/core/small/MakerOfRoot.hence": "MakerOfRoot creates RootOf",
    "tests/core/small/Appointed.hence": "no constructor arguments found",
    "tests/core/small/FixedCreator.hence": "no constructor arguments found",
    "tests/core/small/RootOfArgument.hence": "line 10: a constructor does not support a search for a root yet",
}


def export(path):
    r = subprocess.run(["lake", "env", "lean", "--run", "scripts/core_spec.lean", str(path)], cwd=ROOT,
                       capture_output=True, text=True)
    return json.loads(r.stdout) if r.returncode == 0 and r.stdout else r.stderr.strip().removeprefix(f"{path}: ")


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
            elif isinstance(t, list) and t[0] == "text":
                n = rng.choice([0, 1, 31, 32, 33, t[1]-1, t[1], rng.randrange(t[1]+1)])
                out.append(counted(bytes(rng.choice([0, 32, 65, 255]) for _ in range(min(n, t[1])))))
            elif s["abi"].startswith("("):
                out.append(rng.choice([min(number(rng, state), MAX), min(number(rng, state), MAX), rng.randrange(1 << 512)]))
            else:
                out.append(min(number(rng, state), MAX))
    return out


def spelled(n):
    """The bytes of a string. The reference counts them: "", "\\0", "\\1" and so on."""
    size = 0
    while n >= 256**size:
        n, size = n-256**size, size+1
    return n.to_bytes(size, "big")


def counted(text):
    return int.from_bytes(text, "big")+sum(256**k for k in range(len(text)))


def placed(abi, x):
    """The word of one value. A number that is no `bytes4` gets a word that no contract accepts."""
    if not abi.startswith("bytes") or abi == "bytes32":
        return x
    bits = 8*int(abi[5:])
    return x << 256-bits if x < 1 << bits else x << 256-bits & MAX | 1


def encoded(slots, values):
    """The standard encoding of the reference's values, written apart from the compiler."""
    flat = [s["abi"].split("[")[0] for s in slots for _ in range(s.get("count", 1))]
    size = sum(64 if t == "(uint256,uint256)" else 32 for t in flat)
    head, tail = b"", b""
    for t, x in zip(flat, values, strict=True):
        if t == "string":
            text = spelled(x)
            head += interp.encode(size+len(tail))
            tail += interp.encode(len(text))+text+bytes(-len(text) % 32)
        else:
            head += placed(t, x).to_bytes(64 if t == "(uint256,uint256)" else 32, "big")
    return head+tail


def request(m, args):
    return selector(m["signature"]).to_bytes(4, "big")+encoded(m["inputs"], args)


def decoded(slots, data):
    """The values of any encoding that Solidity accepts, or None. Ranges of numbers are judged elsewhere."""
    flat = [s for s in slots for _ in range(s.get("count", 1))]
    at, out = 0, []
    word = lambda k: int.from_bytes(data[k:k+32], "big")
    if len(data) < sum(64 if s["abi"].startswith("(") else 32 for s in flat):
        return None
    for s in flat:
        abi = s["abi"].split("[")[0]
        if abi == "string":
            start = word(at)
            if start >= 1 << 64 or start+32 > len(data):
                return None
            size = word(start)
            if size > s["type"][1] or start+32+size > len(data):
                return None
            out.append(counted(data[start+32:start+32+size]))
        elif abi.startswith("("):
            out.append(word(at) << 256 | word(at+32))
            at += 32
        elif abi.startswith("bytes") and abi != "bytes32":
            behind = 256-8*int(abi[5:])
            out.append(MAX if word(at) % (1 << behind) else word(at) >> behind)
        else:
            out.append(word(at))
        at += 32
    return out


def damaged(rng, slots, data):
    """Another encoding, often a wrong one: moved, cut, extended, or with odd bytes."""
    flat = [s for s in slots for _ in range(s.get("count", 1))]
    head = rng.choice([32*i for i, s in enumerate(flat) if s["abi"] == "string"])
    start = int.from_bytes(data[head:head+32], "big")
    put = lambda at, x: data[:at]+x.to_bytes(32, "big")+data[at+32:]
    match rng.randrange(6):
        case 0:
            return put(head, rng.choice([0, 1, start+1, start-1, start+32, start-32, len(data), len(data)-31, len(data)-32,
                                         (1 << 64)-1, 1 << 64, MAX, MAX-31, MAX-35, (1 << 256)-start]) & MAX)
        case 1:
            size = int.from_bytes(data[start:start+32], "big")
            return put(start, rng.choice([size+1, max(size-1, 0), len(data)-start-32, len(data)-start-31, 1 << 64, MAX, MAX-31, 0]))
        case 2:
            return data[:rng.randrange(len(data)+1)]
        case 3:
            return data[:len(data)-rng.randrange(1, 34)]
        case 4:
            return data+rng.randbytes(rng.choice([1, 31, 32, 65]))
        case _:
            at = rng.randrange(start, len(data))
            return data[:at]+rng.randbytes(len(data)-at)


def answered(m, result):
    return encoded(m["outputs"], result if isinstance(result, tuple) else (result,) if m["outputs"] else ())


def stored(spec, state, split=None, limbs=None):
    """Reference values as physical words, including escaped times and constructor constants."""
    if split is None:
        split = spec.get("split", ())
    if limbs is None:
        limbs = spec.get("limbs", ())
    kinds, out = {t["name"]: t["value"] for t in spec["tables"]}, {}
    for (table, keys), v in state.items():
        if kinds[table][0] == "text":
            text = spelled(v)
            out[table+".length", keys] = len(text)
            for i in range(0, len(text), 32):
                out[f"{table}.{i//32}", keys] = int.from_bytes(text[i:i+32].ljust(32, b"\0"), "big")
        elif table in limbs:
            out[table+".hi", keys], out[table+".lo", keys] = divmod(v, 1 << 256)
        elif table in split:
            escape = (1 << 65) - 1
            out[table+".low", keys] = min(v, escape)
            out[table+".spill", keys] = v if v >= escape else 0
        else:
            out[table, keys] = v
    return {k: v for k, v in out.items() if v}


def refusal(spec, why):
    """The exact data of a failure. An error without a value for one of its arguments returns nothing."""
    if why is None:
        return b""
    if why[0] == "text":
        return interp.reason(why[1])
    e = next(e for e in spec["errors"] if e["name"] == why[1])
    return selector(e["signature"]).to_bytes(4, "big")+encoded(e["inputs"], why[2])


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
        flags = [s["indexed"] and s["abi"] for s in e["inputs"] for _ in range(s.get("count", 1))]
        out.append((address, (ir.Event(name, tuple(stock.abi_type(s) for s in e["inputs"]), ()).topic,
                              *(placed(i, x) for x, i in zip(xs, flags) if i)),
                    encoded([s for s in e["inputs"] if not s["indexed"]], [x for x, i in zip(xs, flags) if not i])))
    return out


def pieces(places):
    """Identify logical fields represented by two physical pieces."""
    split = {k.removesuffix(".low") for k, p in places.items() if p.get("part") == "compact"}
    assert {k for k, p in places.items() if p.get("part") == "spill"} == {k+".spill" for k in split}
    limbs = {k.removesuffix(".lo") for k, p in places.items() if p.get("part") == "limbLow"}
    assert {k for k, p in places.items() if p.get("part") == "limbHigh"} == {k+".hi" for k in limbs}
    assert not limbs & split
    return split, limbs


def table_key(field, keys):
    """Reassemble the original table index of a fixed slice for differential tests."""
    table, marker, index = field.rpartition(".@")
    if marker:
        assert not keys
        return table, (int(index),)
    return field, keys


def field_plan(spec, out):
    """Identify computed values and check that each compact value has both pieces."""
    split, limbs = pieces(out.hints["places"])
    there = {f.name for p in out.places.values() for f in p.fields} | {field for _, _, (_, field, _) in out.holes}
    assert {k+suffix for k in split for suffix in (".low", ".spill")} <= there
    assert {k+suffix for k in limbs for suffix in (".lo", ".hi")} <= there
    there |= {table_key(f, ())[0] for f in there if ".@" in f}
    gone = {t["name"] for t in spec["tables"] if t["value"][0] != "text"}-there-split-limbs
    assert gone <= {t for t, *_ in computed.candidates(spec, {})}, f"no slot for {gone}"
    return gone, split, limbs


def check(node, name, spec, out, calls, seed, plan=None, pair=chain.Pair):
    """Compares random calls, or those of a plan, which must succeed. `pair` runs the code."""
    rng = random.Random(seed)
    first, planned = plan(node.now) if plan else (None, [()]*calls)
    pair, ref = pair(node, PEOPLE[:3]), simulate.World()
    for p in PEOPLE[:3]:
        ref.ether[p] = 10**24
    gone, split, limbs = field_plan(spec, out)
    spec = dict(spec, split=split, limbs=limbs)
    stats = {"ok": 0, "reverted": 0, "stuck": 0, "large": 0, "unjudged": 0, "gas": 0}

    def same_state(a, b):
        got = {table_key(f, k): v for (_, k, f), v in pair.world.at(a).storage.items() if v}
        want = {k: v for k, v in stored(spec, ref.at[b].state, split, limbs).items() if k[0] not in gone}
        assert got == want, f"state {got}, specification {want}"
    for _ in range(60):
        args = first or arguments(rng, spec["constructor"]["inputs"], {}, PEOPLE)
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
    a, _ = pair.deploy(PEOPLE[0], out, interp.words(encoded(spec["constructor"]["inputs"], args)))
    assert a == b, f"deployment with {args} reverted"
    same_state(a, b)
    ref.logs.clear()
    methods = spec["methods"]
    for call in planned if methods else ():
        m = rng.choice([m for m in methods if not m["view"]] or methods) if rng.random() < .8 else rng.choice(methods)
        args = arguments(rng, m["inputs"], ref.at[b].state, PEOPLE+[0, a])
        sender = rng.choice(PEOPLE[:3])
        value = rng.choice([0]*20+[1]) if not m["payable"] else rng.choice([0, 1, 10**9])
        if call:
            m, args, value = next(m for m in methods if m["signature"] == call[0]), call[1], 0
        data = encoded(m["inputs"], args)
        if any(s["abi"] == "string" for s in m["inputs"]) and rng.random() < .5:
            data = damaged(rng, m["inputs"], data)
            args = decoded(m["inputs"], data)
            stats["damaged" if args is None else "unusual"] = stats.get("damaged" if args is None else "unusual", 0)+1
        shown = f"{m['name']}{data.hex() if args is None else tuple(args)} from {sender:#x}"
        ref.time = node.now+1
        ref.logs.clear()
        saved = dict(ref.at[b].state), dict(ref.ether)
        try:
            if args is None:
                raise Revert("bad encoding")
            result = ref.call(sender, b, m["signature"], *args, value=value)
            want = True, answered(m, result)
        except Revert as e:
            if not m["view"] and str(e) == "no such method or reentry":
                # A transaction asked a view of its own contract. The reference refuses that. `Walk.shut` in
                # Lean also allows the answer while nothing has changed.
                stats["unjudged"] += 1
                continue
            want = False, refusal(spec, e.why)
        except Stuck as e:
            stats["large" if isinstance(e, Large) else "stuck"] += 1
            ref.at[b].state, ref.ether = saved
            continue
        except Unjudged:
            stats["unjudged"] += 1
            ref.at[b].state, ref.ether = saved
            continue
        try:
            ok, reply, gas = pair.call(sender, a, selector(m["signature"]).to_bytes(4, "big")+data, value)
        except AssertionError as e:
            raise AssertionError(f"{shown}: bytecode against IR: {e}") from None
        assert ok == want[0], f"{shown}: {'succeeds' if ok else 'fails'}, the specification says otherwise"
        assert reply == want[1], f"{shown}: returns {reply.hex()}, not {want[1].hex()}"
        if ok:
            same_state(a, b)
            assert pair.world.logs == logs(spec, a, ref.logs), f"{shown}: logs"
        assert ok or not call, f"{shown}: a planned call fails"
        stats["ok" if ok else "reverted"] += 1
        stats["gas"] += pair.claimed
        pair.claimed = 0
    return stats


def shared_words(node):
    """Fields that share a word do what the specification says if several updates meet in one entry."""
    moves = [(a, a, n) for a in range(3) for n in (1, 500, 900)] + [(a, b, n) for a in range(3) for b in range(3) if a != b for n in (1, 100)]
    for stem, full, plans in (("MeetingUpdates", (900, 900), dict(join=MEETING)),
                              ("MeetingMoves", (900, 900, 900), dict(move=moves, join=MEETING, all=moves)),
                              ("MeetingLast", (900, 900), dict(join=MEETING))):
        f = ROOT/f"tests/core/small/{stem}.hence"
        for packing in (False, True):
            spec, options = export(f), codegen.Options(packing=packing)
            names = {m["name"]: m["signature"] for m in spec["methods"]}
            out = codegen.compile(stock.lower(spec)[0], options)
            assert any(len(x.fields) > 1 for x in out.program.families.values()) == packing, f"{stem}: no field shares a word, so this shows nothing" if packing else stem
            for name, rows in plans.items():
                for i in range(0, len(rows), 9):
                    plan = [x for m in rows[i:i+9] for x in (*((names["put"], [k, *full]) for k in range(3)), (names[name], [*m]))]
                    s = check(node, stem, spec, out, 0, 1, lambda now: ([], plan))
                    assert s and s["ok"] == len(plan), f"{stem}: {s}, but every planned call has to be judged"


def short_reply():
    """Forwarding a missing word through a shared block is safe until a consumer inspects it."""
    body = [ir.Node("return", args=("x",))]
    forward = ir.Function("forward", ("x",), 1, body, shared=True)
    program = ir.Program("Short", functions={"forward": forward})
    frame = interp.Frame(interp.World(), program, ir.Method("read"), 1, 2, 0, False, ())
    env = {"missing": interp.Poison}
    frame.block([ir.Node("invoke", ("v",), ("missing",), {"function": "forward"})], env, {})
    assert env["v"] is interp.Poison
    for node in (ir.Node("return", args=("v",)), ir.Node("iszero", ("flag",), ("v",))):
        try:
            frame.node(node, env, {})
        except interp.Broken as exc:
            assert "was not returned" in str(exc)
        else:
            raise AssertionError("used a missing reply word")


def same_before(options):
    """A condition inside a choice must cost no more than the same condition in a `let` before it."""
    source = (ROOT/"tests/core/small/RampedRoot.hence").read_text()
    factor = re.search(r"\((if .*? else high)\)", source)[1]
    before = source.replace(f"({factor})", "factor").replace("    let side", f"    let factor = {factor}\n    let side")
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/"RampedRoot.hence"
        path.write_text(before)
        codes = [codegen.compile(stock.lower(export(f))[0], options).runtime for f in (ROOT/"tests/core/small/RampedRoot.hence", path)]
    assert codes[0] == codes[1], f"RampedRoot: {len(codes[0])} bytes with the condition inside the choice, {len(codes[1])} before it"


def one_formula(options):
    """A formula in three places is compiled once, also if its costly part is only computed from its result."""
    out = codegen.compile(stock.lower(export(ROOT/"tests/core/small/SharedPrice.hence"))[0], options)
    divisions = len(out.hints["loops"])
    assert divisions == 1, f"SharedPrice: the division of its price stands in {divisions} places"


def one_return(options):
    """Each return of a shared function multiplies the paths of its callers, so the sides of a choice before it go on as one.
    In AveragePrice only the statement about the result needs one of the words, and the code has to keep it."""
    for name, function in (("small/SharedPrice", "receives"), ("unseen/third/AveragePrice", "swap")):
        out = codegen.compile(stock.lower(export(ROOT/f"tests/core/{name}.hence"))[0], options)
        joined = [c["id"] for c in out.hints["cuts"] if "split" in c and function in c["id"]]
        assert joined, f"{name}: no paths of {function} go on as one"


def unused_result(options):
    """A result that nobody uses may be wider than any value of the code."""
    source = """contract Unused {
  transition ninth(a: UInt) { return a^9 }
  external first(a: UInt) { let _ = ninth(a) return a }
  external second(a: UInt) { let _ = ninth(a) return a }
}
"""
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/"Unused.hence"
        path.write_text(source)
        codegen.compile(stock.lower(export(path))[0], options)


def constructor_limbs():
    """An unbounded cutoff can pass the last timestamp. It must not wrap."""
    spec = export(ROOT/"bench/studies/Epoch.hence")
    delta = 60 * 86400
    for clock in (None, 64):
        top = MAX if clock is None else (1 << clock)-1
        prog, _ = stock.lower(spec, clock=clock)
        assert prog.limbs == ({"cutoff"} if clock is None else set())
        out = codegen.compile(prog)
        if prog.limbs:
            assert {field for _, _, (_, field, _) in out.holes} == {"cutoff.hi", "cutoff.lo"}
            assert {w for _, w, (_, f, _) in out.holes if f == "cutoff.hi"} == {1}
            # If the prover retries with either digit in storage, move both.
            for f in ("cutoff.lo", "cutoff.hi"):
                retry = codegen.compile(prog, codegen.Options(stored=((f, f),)))
                assert not retry.holes
                field_plan(spec, retry)
        data = selector("active()").to_bytes(4, "big")
        for start in (0, 1, top-delta-1, top-delta, top-delta+1, top):
            world = interp.World(start)
            address, why = world.deploy(123, out.program)
            assert address, why
            for now in (start, min(start+delta-1, top), min(start+delta, top), top):
                world.timestamp = now
                ok, body = world.transact(123, address, data)
                assert ok and body == int(now < start+delta).to_bytes(32, "big"), (clock, start, now, body)


def wide_constants(node):
    """Exercise carries across the word boundary and a three-byte high piece on the EVM."""
    with TemporaryDirectory() as folder:
        path = Path(folder) / "Scale.hence"
        path.write_text("""contract Scale {
  state x: UInt
  constructor(v: UInt) { x = v * 65537 }
  external compare(v: UInt) { return v < x }
}
""")
        spec = export(path)
    for fixed in (True, False):
        out = codegen.compile(stock.lower(spec)[0], codegen.Options(fixed=fixed))
        assert {w for _, w, (_, f, _) in out.holes if f == "x.hi"} == ({3} if fixed else set())
        for n in (0, 1, MAX // 65537, MAX // 65537 + 1, MAX):
            limit = min(MAX, n * 65537)
            values = [0, max(0, limit - 1), limit, MAX]
            plan = lambda now: ([n], [("compare(uint256)", [v]) for v in values])
            run = check(node, "Scale", spec, out, 0, 1, plan)
            assert run and run["ok"] == len(values), (n, fixed, run)


def start_of_search():
    """With a limit of block times, a stored time without one hardly ever fits the facts of a sample. The search still
    gets its start from above, the sum of the balances, and not zero, which costs twice as many rounds."""
    source = """contract RampedLevel {
  state a, b, c, low, high, start, end: UInt
  const cap = 10^30
  invariant a <= cap && b <= cap && c <= cap
  invariant 0 < low && low < 10^6 && 0 < high && high < 10^6
  constructor() { low = 100 high = 100 }
  function factor() =
    if now < end then
      if low < high then low + (high - low) * (now - start) / (end - start)
      else low - (low - high) * (now - start) / (end - start)
    else high
  curve level(x, y, z, A) = D {
    let Q = 27 * x * y * z
    D^4 + 3*A*D*Q >= (3*A*(x + y + z) + D) * Q
  }
  external total() {
    let D = max ? { level(a, b, c, factor()) >= D }
    return D
  }
}
"""
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/"RampedLevel.hence"
        path.write_text(source)
        spec = export(path)
    assert not isinstance(spec, str), spec      # the message of a refusal
    real = solve.candidate
    for clock in (None, 64):
        found = []
        with mock.patch.object(solve, "candidate", lambda *a: found.append(real(*a)) or found[-1]):
            stock.lower(spec, clock=clock)
        assert found and None not in found, f"clock {clock}: a search without its start"


def closed_arm(options):
    """An arm whose own last choice fails on both ways goes nowhere, although it does not end with a failure itself."""
    source = """contract Closed {
  state a: uint256
  error Bad(UInt)
  external go(q: UInt, w: bool) {
    let half = q / 2
    if w { if !w { a = 1 } else { require !w else Bad(half * half)  a -= q } }
  }
}
"""
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/"Closed.hence"
        path.write_text(source)
        codegen.compile(stock.lower(export(path))[0], options)


def merged_arm(options):
    """Two conditions on `w` are merged. The value `g + q` then stands inside a copy, in an arm that alone goes on, and later
    code uses it."""
    source = """contract Merged {
  entity Box(owner: address) { n: uint256 }
  state a, g: uint256
  state o: address
  error Bad(UInt, UInt)
  external go(p: UInt, q: UInt, k: address, w: bool) {
    if !w { Box(caller).n += Box(o).n }
    if !w {
      if q * q < p { require p < 1 else Bad(p / (p + 1), a) } else { Box(k).n -= g + q }
    }
  }
}
"""
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/"Merged.hence"
        path.write_text(source)
        codegen.compile(stock.lower(export(path))[0], options)


def unplaced(hints):
    """Words in the annotations of loops that the checker cannot find: it would refuse the whole package."""
    cuts, out = {c["id"]: c for c in hints["cuts"]}, []
    for loop in hints["loops"]:
        known = {v["name"] for v in cuts[loop["cut"]]["vars"]} | {"?n"}

        def names(e):
            if isinstance(e, str):
                return set() if e.startswith("0x") else {e}
            if isinstance(e, dict):
                return names(["+", *e.values()])
            if not isinstance(e, list):
                return set()
            return set().union(*map(names, e[1:] if e and isinstance(e[0], str) else e))
        out += sorted({(loop["cut"], x) for k in ("invariant", "measure", "constraint", "test") if k in loop
                       for x in names(loop[k])-known})
    return out


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("files", nargs="*")
    ap.add_argument("--calls", type=int, default=60)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--runs", type=int, help="search for the best code for so many calls")
    ap.add_argument("--keep", action="store_true", help="continue after a failure")
    a = ap.parse_args()
    options = codegen.Options(packing=False) if a.runs is None else codegen.Options(packing=False, runs=a.runs, search=True)
    files = [Path(f) for f in a.files] or [*CORPUS, *sorted(ROOT.glob("tests/core/*.hence")), *sorted(ROOT.glob("tests/core/round/**/*.hence")),
                                              # A refused one cannot do what it says.
                                              *(f for f in sorted(ROOT.glob("tests/core/small/*.hence")) if not f.read_text().startswith("// REFUSED"))]
    start, total, failed, refused = time.time(), {}, [], []
    with ThreadPoolExecutor(4) as pool:
        specs = list(pool.map(export, files))
    done = shared = 0
    if not a.files:
        short_reply()
        same_before(options)
        one_formula(options)
        one_return(options)
        unused_result(options)
        constructor_limbs()
        start_of_search()
        closed_arm(options)
        merged_arm(options)
    with chain.anvil() as node:
        if not a.files:
            shared_words(node)
            wide_constants(node)
        for f, plans in PLANS.items() if not a.files else ():
            spec = export(ROOT/f)
            out = codegen.compile(stock.lower(spec)[0], options)
            for plan in plans:
                s = check(node, f, spec, out, 0, a.seed, plan)
                assert s and s["ok"] == len(plan(node.now)[1]), f"{f}: {s}, but every planned call has to be judged"
        for f, spec in zip(files, specs):
            name = f.stem
            if isinstance(spec, str):
                refused.append((f, spec))
                continue
            try:
                program, _ = stock.lower(spec)
                out = codegen.compile(program, options)
            except ir.IRError as e:
                refused.append((f, str(e)))
                continue
            try:
                assert not unplaced(out.hints), f"no place for {unplaced(out.hints)}"
                s = check(node, name, spec, out, a.calls, a.seed)
                # The driver keeps this layout wherever its proof succeeds.
                both = codegen.compile(stock.lower(spec)[0], replace(options, packing=True))
                if s is not None and any(p.get("shift") for p in both.hints["places"].values()):
                    assert not unplaced(both.hints), f"no place for {unplaced(both.hints)}"
                    assert (t := check(node, name, spec, both, a.calls, a.seed)) is not None, "no constructor arguments found"
                    s, shared = {k: s.get(k, 0)+t.get(k, 0) for k in {**s, **t}}, shared+1
            except (AssertionError, interp.Broken) as e:
                failed.append(f"{name}: {e}")
                print("FAIL", failed[-1][:600])
                if not a.keep:
                    sys.exit(1)
                continue
            if s is None:
                refused.append((f, "no constructor arguments found"))
                continue
            done += 1
            if a.files:
                print(name, len(out.runtime), "B", s)
            for k, v in s.items():
                total[k] = total.get(k, 0)+v
    refused = {str(f).removeprefix(f"{ROOT}/"): why for f, why in refused}
    for f, why in refused.items():
        print(f"not covered: {f}: {why}")
    changed = sorted(f for f in {*refused, *BEYOND} if f not in refused or not refused[f].startswith(BEYOND.get(f, "?")))
    if not a.files and changed:
        failed.append("coverage")
        print("FAIL the uncovered sources differ from the expected list:", ", ".join(changed))
    # Only a method that calls others or has a loop without a bound has no promise.
    judged = total.get("ok", 0) + total.get("reverted", 0)
    if not a.files and 4*total.get("gas", 0) < 3*judged:
        failed.append("gas")
        print(f"FAIL the compiler promises gas for only {total.get('gas', 0)} of {judged} calls")
    print(f"{done} specifications agree, {shared} of them also with fields that share a slot, {len(failed)} fail, {len(refused)} not covered; {total}; {time.time()-start:.0f} s")
    sys.exit(bool(failed))
