#!/usr/bin/env python3
"""Verification conditions of the solver loops that backend/core emits, as Lean examples.

    python3 scripts/solver_conditions.py [--shared] [NAME ...]              prints them
    python3 scripts/solver_conditions.py --check [--shared] [NAME ...]      proves each, with its time

The conditions are made from the present code of the compiler, so they are not kept in a file.
Lean must have built Hence.Core.Tactic. Every example has the word operations of one path between two cut points in its context, one
equation per operation. The goals are the loop rules of Hence/Core/Tactic/Loop.lean.
"""
import argparse
import os
import re
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent.parent
ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument("--backend", type=Path, default=ROOT)
ap.add_argument("--shared", action="store_true", help="solvers as functions that know the sizes of operands only")
ap.add_argument("--check", action="store_true", help="run Lean on every condition")
ap.add_argument("--effort", type=int, default=1000000, help="maxHeartbeats for one condition")
ap.add_argument("--time", type=int, default=120, help="seconds for one condition")
ap.add_argument("--jobs", type=int, default=4)
ap.add_argument("names", nargs="*")
opts = ap.parse_args()
sys.path.insert(0, str(opts.backend))
from backend.core import nat, opt, solve                                # noqa: E402
from backend.core.nat import add, compare, div, lit, mul, power, sub, value, word        # noqa: E402

MAX = 2**256-1


class Once(dict):
    """Every solver has one use, so its code stands where it is used."""
    def get(self, key, default=None):
        return 1


class Gen:
    """The part of the stock lowering that the solver uses."""
    def __init__(self, shared=False):
        self.count = 0
        self.uses, self.solvers, self.functions = {}, {}, []
        self.once = None if shared else ({}, Once())

    def guess(self):
        return None

    def function(self, base, params, results, body):
        self.functions.append((params, results, body))
        return base

    def fresh(self, base="v"):
        self.count += 1
        return f"{base}{self.count}"

    def version(self):
        return self.fresh("?")

    def note(self, p, text):
        pass

    def oblige(self, p, obls):
        for o in obls:
            if o[0] == "need":
                c = p.simplify(o[1])
                if value(c) != 1:
                    p.demand(c)

    def long_division(self, *a):
        raise SystemExit("long division is not supported here")


def name(v):
    return re.sub(r"\W", "_", v)


def atom(a):
    return str(a) if isinstance(a, int) else name(a)


def machine(op, a):
    """One IR operation in the form of `Bin.eval`."""
    x, y, z = [*map(atom, a), "", "", ""][:3]
    return {"add": f"({x} + {y}) % modulus", "sub": f"({x} + modulus - {y}) % modulus",
            "mul": f"({x} * {y}) % modulus", "div": f"{x} / {y}", "mod": f"if {y} = 0 then 0 else {x} % {y}",
            "mulmod": f"if {z} = 0 then 0 else {x} * {y} % {z}",
            "lt": f"flag ({x} < {y})", "gt": f"flag ({x} > {y})", "eq": f"flag ({x} = {y})",
            "le": f"flag (flag ({x} > {y}) = 0)", "ge": f"flag (flag ({x} < {y}) = 0)",
            "ne": f"flag (flag ({x} = {y}) = 0)", "iszero": f"flag ({x} = 0)",
            "and": f"{x} &&& {y}", "or": f"{x} ||| {y}", "xor": f"{x} ^^^ {y}", "not": f"(modulus - 1) ^^^ {x}",
            "shl": f"if {x} < 256 then ({y} <<< {x}) % modulus else 0", "shr": f"{y} >>> {x}",
            "copy": x}[op]


def math(t):
    """A mathematical term over the words that hold its parts."""
    if t.op == "lit":
        return str(t.args[0])
    if t.op == "word":
        ws = [atom(w) for w in t.args[0]]
        return ws[0] if len(ws) == 1 else "(" + " + ".join(f"modulus^{i}*{w}" if i else w for i, w in enumerate(ws)) + ")"
    if t.op == "ite":
        c = t.args[0]
        return f"(if {math(c)}{'' if c.op in ('le', 'lt', 'eq') else ' ≠ 0'} then {math(t.args[1])} else {math(t.args[2])})"
    ops = {"add": "+", "sub": "-", "mul": "*", "div": "/", "mod": "%", "le": "≤", "lt": "<", "eq": "="}
    return "(" + f" {ops[t.op]} ".join(math(a) for a in t.args) + ")"


class Route:
    """A path between two cut points."""
    def __init__(self, facts=(), names=()):
        self.facts, self.names = list(facts), list(names)

    def copy(self):
        return Route(self.facts, self.names)

    def define(self, v, e):
        self.names.append(name(v))
        self.facts.append(f"{name(v)} = {e}")


def walk(nodes, r, frames=()):
    """All ways to the next cut point: (route, node, what follows). A loop ends a route."""
    r = r.copy()
    for i, n in enumerate(nodes):
        if n.op == "if":
            f = atom(n.args[0])
            for side in (0, 1):
                q = r.copy()
                q.facts.append(f"{f} ≠ 0" if side == 0 else f"{f} = 0")
                yield from walk(n.blocks[side], q, ((n.out, nodes[i+1:]), *frames))
            return
        if n.op == "yield":
            (outs, rest), *frames = frames
            for v, a in zip(outs, n.args):
                r.define(v, atom(a))
            yield from walk(rest, r, tuple(frames))
            return
        if n.op in ("break", "continue", "revert", "return"):
            yield r, n, frames
            return
        if n.op == "loop":
            yield r, n, ((n.out, nodes[i+1:]), *frames)
            return
        r.define(n.out[0], machine(n.op, n.args))
    yield r, None, frames


def show(title, r, extra, goal):
    names = " ".join(dict.fromkeys(r.names))
    hyps = "".join(f"\n    (h{i} : {h})" for i, h in enumerate([*r.facts, *extra]))
    return f"/-- {title} -/\nexample ({names} : Nat){hyps} :\n    {goal} := by core_arith\n"


def number(ws):
    ws = [atom(w) for w in ws]
    return ws[0] if len(ws) == 1 else "(" + " + ".join(f"modulus^{i}*{w}" if i else w for i, w in enumerate(ws)) + ")"


def conditions(title, inputs, choice, test, spec):
    """`inputs` maps words to bounds, `test` builds the condition from them and the unknown."""
    g = Gen(opts.shared)
    p = nat.Path(g)
    ws = {v: word((v,), b) for v, (_, b) in inputs.items()}
    for v, (low, _) in inputs.items():
        p.floor(ws[v], low)
    seen = []
    search = solve.search

    def spy(gen, q, P, M, E, given, violates, monotone):
        seen.append((q, P, M, E, given, violates, monotone))
        return search(gen, q, P, M, E, given, violates, monotone)
    solve.search = spy
    unknown = nat.term("word", ("?n",), nat.INF)
    out = solve.solve(g, p, choice, solve.conjuncts(p.simplify(test(ws, unknown))), unknown)
    solve.search = search
    text = []
    if opts.shared:
        for i, ((names, _, body), (q, P, M, E, given, violates, monotone)) in enumerate(zip(g.functions, seen)):
            f = convex(P, M)
            base = Route([f"{v} < modulus" for v in names], names)
            for t in (*P, *M, *([given] if given is not None else [])):
                if value(t) is None:
                    base.facts += ([f"{q.lo(t)} ≤ {math(t)}"] if q.lo(t) else []) + [f"{math(t)} ≤ {q.hi(t)}"]
            # What the caller owes: a solution exists, it has at most E bits, and the kind of the shape.
            base.facts += [f"{f}.Below 0", f"¬ {f}.Below (2^{E})"]
            if violates:
                base.facts.append(f"¬ {f}.Below {math(given)}")
            if monotone:
                base.facts.append(f"{math(solve.at(M, 1))} ≤ {math(solve.at(P, 1))}")
            routes(f"{title}{f' {i}' if i else ''} (shared)", opt.lower(body, {}, opt.Names()), base, f,
                   lambda a: f"IsMax {f}.Below {a}", None, text)
        return text
    base = Route([f"{lo} ≤ {v}" for v, (lo, _) in inputs.items() if lo] + [f"{v} ≤ {hi}" for v, (_, hi) in inputs.items()],
                 list(inputs))
    result = lambda a: f"IsM{'ax' if choice == 'greatest' else 'in'} (fun n => {spec}) {a}"
    routes(title, opt.lower(p.out, {}, opt.Names()), base, convex(*seen[0][1:3]) if seen else None, result, out, text)
    return text


def convex(P, M):
    return f"(⟨[{', '.join(math(a) for a in P)}], {math(solve.at(M, 1))}, {math(solve.at(M, 0))}⟩ : Convex)"


def routes(title, nodes, base, f, result, out, text):
    """The conditions of all routes between the cut points."""
    single = f is None

    def visit(ways, facts):
        for s, end, frames in ways:
            if end is None or end.op == "return":
                value_ = math(out) if end is None else number(end.args)
                text.append(show(f"{title}: result", s, facts, result(value_)))
                continue
            if end.op == "revert":
                text.append(show(f"{title}: no revert", s, facts, "False"))
                continue
            loop, body = end, end.blocks[0]
            vs = [name(v) for v in loop.attrs["vars"]]
            rule = loop.attrs["solver"].split()[0]
            inner = s.copy()
            inner.names += vs
            word_facts = []
            if rule == "octave":
                init = [atom(a) for a in loop.args]
                inv = lambda a, b: f"Octave.Inv {f}.Below {init[1]} {a} {b}"
                start = inv(*init)
                step = lambda args: f"{inv(*map(atom, args))} ∧ clog ({atom(args[1])} - {atom(args[0])}) < clog ({vs[1]} - {vs[0]})"
                fact = inv(*vs)
            elif rule == "newton":
                d = dict(x.split("=") for x in loop.attrs["solver"].split()[1:])
                top_of = f"2^{int(d['bits'])-1}"
                left = lambda x: f"Newton.left {f} {d['degree']} {d['order']} {d['precision']} {x}"
                top = lambda x: f"Top {f}.Below {x}"
                x0, x = number(loop.args), number(loop.attrs["vars"])
                start = f"({top(x0)} ∧ {left(x0)} ≤ {d['rounds']}+1) ∧ {x0} ≤ {top_of}"
                step = lambda args: f"({top(number(args))} ∧ {left(number(args))} < {left(x)}) ∧ {number(args)} ≤ {top_of}"
                fact = f"{top(x)} ∧ {x} ≤ {top_of}"
                word_facts = [f"{v} < modulus" for v in vs] if len(vs) > 1 else []
            else:
                raise SystemExit(f"unknown rule {rule}")
            text.append(show(f"{title}: {rule}, start", s, facts, start))
            known = [*facts, *word_facts, fact]
            k = 0
            for t, last, _ in walk(body, inner):
                if last is not None and last.op == "continue":
                    k += 1
                    text.append(show(f"{title}: {rule}, round {k}", t, known, step(last.args)))
                elif last is not None and last.op == "break":
                    u = t.copy()
                    (outs, rest), *more = frames
                    for v, a in zip(outs, last.args):
                        u.define(v, atom(a))
                    visit(walk(rest, u, tuple(more)), known)
                elif last is not None and last.op == "revert":
                    text.append(show(f"{title}: no revert", t, known, "False"))
    before = len(text)
    visit(walk(nodes, base), [])
    if single:
        text[before:] = [t.replace(": result -/", f": result, path {i} -/", 1) for i, t in enumerate(text[before:])]


def level(ws, d, coins):
    """The two sides of the StableSwap curve in the form of ThreePool.hence."""
    n = len(coins)
    s, q = coins[0], coins[0]
    for c in coins[1:]:
        s, q = add(s, c), mul(q, c)
    q, a = mul(lit(n**n), q), mul(lit(n), ws["A"])
    return add(power(d, n+1), mul(mul(a, d), q)), mul(add(mul(a, s), d), q)


def pool(ws, n):
    return level(ws, n, [ws[v] for v in "xyz"])


E30, E12 = "10^30", 10**30
CASES = {
    "pool-level": (
        {**{v: (1, E12) for v in "xyz"}, "A": (1, 10**6)}, "least",
        lambda w, n: compare("le", pool(w, n)[1], pool(w, n)[0]),
        "(3*A*(x+y+z) + n)*(27*(x*y*z)) ≤ n^4 + 3*A*n*(27*(x*y*z))"),
    "pool-balance": (
        {**{v: (1, E12) for v in "xy"}, "A": (1, 10**6), "D": (1, 3*E12)}, "least",
        lambda w, n: compare("le", *level(w, w["D"], [w["x"], w["y"], n])),
        "D^4 + 3*A*D*(27*(x*y*n)) ≤ (3*A*(x+y+n) + D)*(27*(x*y*n))"),
    "geometric-mean": (
        {v: (0, 2**112-1) for v in "xy"}, "greatest",
        lambda w, n: compare("le", power(n, 2), mul(w["x"], w["y"])), "n^2 ≤ x*y"),
    "cube-root": (
        {"x": (0, MAX)}, "greatest", lambda w, n: compare("le", power(n, 3), w["x"]), "n^3 ≤ x"),
    "loan": (       # the largest debt whose fee, growing with its square, is still covered
        {"c": (0, 2**128-1), "r": (1, 10**18)}, "greatest",
        lambda w, n: compare("le", add(mul(w["r"], power(n, 2)), mul(lit(10**18), n)), mul(lit(10**18), w["c"])),
        "r*n^2 + 10^18*n ≤ 10^18*c"),
    "swap-out": (
        {"x": (1, 2**112-1), "y": (1, 2**112-1), "s": (1, 2**112-1)}, "greatest",
        lambda w, n: compare("le", mul(n, add(mul(lit(1000), w["x"]), mul(lit(997), w["s"]))),
                             mul(mul(lit(997), w["s"]), w["y"])),
        "n*(1000*x + 997*s) ≤ 997*s*y"),
    "swap-out-words": (
        {"x": (1, 2**240), "y": (1, 2**240), "s": (1, 2**240)}, "greatest",
        lambda w, n: compare("le", mul(n, add(mul(lit(1000), w["x"]), mul(lit(997), w["s"]))),
                             mul(mul(lit(997), w["s"]), w["y"])),
        "n*(1000*x + 997*s) ≤ 997*s*y"),
    "burn": (       # shares to burn for a drop of the level, rounded up
        {"S": (1, 2**128-1), "a": (0, 2**100), "b": (2**100, 2**104)}, "least",
        lambda w, n: compare("le", mul(w["S"], sub(w["b"], w["a"])), mul(n, w["b"])),
        "S*(b - a) ≤ n*b"),
}

HEAD = """import Hence.Core.Tactic

/-! Conditions of solver loops, generated by scripts/solver_conditions.py from the code of the
Core backend. Do not edit. -/
open Hence.EVM Hence.Core.Math
set_option linter.unusedVariables false
set_option maxRecDepth 20000
namespace Hence.Core.Tactic.Loops
"""
TAIL = "end Hence.Core.Tactic.Loops"


def prove(job):
    i, text, folder = job
    path = Path(folder)/f"c{i}.lean"
    path.write_text(f"{HEAD}\n{text}\n{TAIL}\n")
    start = time.monotonic()
    # Lean is started directly and stops with this program, however that ends.
    try:
        r = subprocess.run(["setpriv", "--pdeathsig", "KILL", "lean", f"-DmaxHeartbeats={opts.effort}", str(path)],
                           cwd=ROOT, capture_output=True, text=True, timeout=opts.time, env=paths)
        state, said = "ok" if r.returncode == 0 else "FAIL", r.stdout+r.stderr
    except subprocess.TimeoutExpired:
        state, said = "TIME", ""
    return state, time.monotonic()-start, text.split("\n")[0][4:-3], said


unknown_names = set(opts.names)-set(CASES)
if unknown_names:
    sys.exit(f"unknown: {', '.join(sorted(unknown_names))}; known: {', '.join(CASES)}")
texts = [t for n, case in CASES.items() if not opts.names or n in opts.names for t in conditions(n, *case)]
if not opts.check:
    print("\n".join([HEAD, *texts, TAIL]))
else:
    bad = 0
    # What `lake env` sets, without its process in between.
    paths = dict(line.split("=", 1) for line in subprocess.run(
        ["lake", "env", "printenv"], cwd=ROOT, capture_output=True, text=True, check=True).stdout.splitlines() if "=" in line)
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(opts.jobs) as pool:
        for state, took, title, said in pool.map(prove, [(i, t, folder) for i, t in enumerate(texts)]):
            print(f"{state:5}{took:6.1f}s  {title}", flush=True)
            if state != "ok":
                bad += 1
                print(said[:3000])
    print(f"{len(texts)-bad} of {len(texts)} proved")
    sys.exit(bad > 0)
