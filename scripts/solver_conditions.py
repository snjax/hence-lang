#!/usr/bin/env python3
"""Verification conditions of the solver loops that backend/core emits, as Lean examples.

    python3 scripts/solver_conditions.py [--backend DIR] [NAME ...] > tests/CoreLoops.lean

Every example has the word operations of one path between two cut points in its context, one
equation per operation. The goals are the loop rules of Hence/Core/Tactic/Loop.lean.
"""
import argparse
import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True
ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument("--backend", type=Path, default=Path(__file__).resolve().parent.parent)
ap.add_argument("names", nargs="*")
opts = ap.parse_args()
sys.path.insert(0, str(opts.backend))
from backend.core import nat, opt, solve                                # noqa: E402
from backend.core.nat import add, compare, div, lit, mul, power, sub, value, word        # noqa: E402

MAX = 2**256-1


class Gen:
    """The part of the stock lowering that the solver uses."""
    def __init__(self):
        self.count = 0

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


def walk(nodes, r, loops):
    """All ways through straight code and branches: (route, last node). Loops end a route."""
    r = r.copy()
    for i, n in enumerate(nodes):
        if n.op == "if":
            for side in (0, 1):
                q = r.copy()
                f = atom(n.args[0])
                q.facts.append(f"{f} ≠ 0" if side == 0 else f"{f} = 0")
                for s, end in walk(n.blocks[side], q, loops):
                    if end is not None and end.op == "yield":
                        for v, a in zip(n.out, end.args):
                            s.define(v, atom(a))
                        yield from walk(nodes[i+1:], s, loops)
                    else:
                        yield s, end
            return
        if n.op in ("yield", "break", "continue", "revert"):
            yield r, n
            return
        if n.op == "loop":
            yield r, n
            return
        r.define(n.out[0], machine(n.op, n.args))
    yield r, None


def after(nodes, loop):
    return nodes[nodes.index(loop)+1:]


def show(title, r, extra, goal):
    names = " ".join(dict.fromkeys(r.names))
    hyps = "".join(f"\n    (h{i} : {h})" for i, h in enumerate([*r.facts, *extra]))
    return f"/-- {title} -/\nexample ({names} : Nat){hyps} :\n    {goal} := by core_arith\n"


def conditions(title, inputs, choice, test, spec):
    """`inputs` maps words to bounds, `test` builds the condition from them and the unknown."""
    g = Gen()
    p = nat.Path(g)
    ws = {v: word((v,), b) for v, (_, b) in inputs.items()}
    for v, (low, _) in inputs.items():
        p.floor(ws[v], low)
    seen = {}
    newton = solve.newton

    def spy(gen, q, P, M, nm):
        seen.setdefault("P", P)
        seen.setdefault("M", M)
        return newton(gen, q, P, M, nm)
    solve.newton = spy
    unknown = nat.term("word", ("?n",), nat.INF)
    out = solve.solve(g, p, choice, solve.conjuncts(p.simplify(test(ws, unknown))), unknown)
    solve.newton = newton
    nodes = opt.lower(p.out, {}, opt.Names())
    base = Route([f"{lo} ≤ {v}" for v, (lo, _) in inputs.items() if lo] + [f"{v} ≤ {hi}" for v, (_, hi) in inputs.items()],
                 list(inputs))
    result = f"IsM{'ax' if choice == 'greatest' else 'in'} (fun n => {spec}) "
    text = []
    if "P" not in seen:
        for i, (r, end) in enumerate(walk(nodes, base, None)):
            if end is None:
                text.append(show(f"{title}: result, path {i}", r, [], result + math(out)))
        return text
    P, M = seen["P"], seen["M"]
    f = (f"(⟨[{', '.join(math(a) for a in P)}], {math(solve.at(M, 1))}, {math(solve.at(M, 0))}⟩ : Convex)")

    def visit(rest, r, facts):
        for s, end in walk(rest, r, None):
            if end is None:
                text.append(show(f"{title}: result", s, facts, result + math(out)))
                continue
            if end.op != "loop":
                continue
            loop, body = end, end.blocks[0]
            vs = [name(v) for v in loop.attrs["vars"]]
            rule = loop.attrs["solver"].split()[0]
            init = [atom(a) for a in loop.args]
            inner = s.copy()
            inner.names += vs
            if rule == "octave":
                inv = lambda a, b: f"Octave.Inv {f}.Below {init[1]} {a} {b}"
                goals = inv(*init), lambda a, b: f"{inv(a, b)} ∧ clog ({b} - {a}) < clog ({vs[1]} - {vs[0]})"
                fact = inv(*vs)
            elif rule == "newton":
                d = dict(x.split("=") for x in loop.attrs["solver"].split()[1:])
                top_of = f"2^{int(d['bits'])-1}"
                left = lambda x: f"Newton.left {f} {d['degree']} {d['order']} {d['precision']} {x}"
                top = lambda x: f"Top {f}.Below {x}"
                goals = (f"({top(init[0])} ∧ {left(init[0])} ≤ {d['rounds']}+1) ∧ {init[0]} ≤ {top_of}",
                         lambda x: f"({top(x)} ∧ {left(x)} < {left(vs[0])}) ∧ {x} ≤ {top_of}")
                fact = f"{top(vs[0])} ∧ {vs[0]} ≤ {top_of}"
            else:
                raise SystemExit(f"unknown rule {rule}")
            text.append(show(f"{title}: {rule}, start", s, facts, goals[0]))
            k = 0
            for t, last in walk(body, inner, None):
                if last is not None and last.op == "continue":
                    k += 1
                    text.append(show(f"{title}: {rule}, round {k}", t, [*facts, fact], goals[1](*map(atom, last.args))))
                elif last is not None and last.op == "break":
                    u = t.copy()
                    u.define(loop.out[0], atom(last.args[0]))
                    visit(rest[rest.index(loop)+1:], u, [*facts, fact])
    visit(nodes, base, [])
    return text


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
        {**{v: (E12//2**20, E12) for v in "xy"}, "A": (1, 10**6), "D": (1, 3*E12)}, "least",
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

print("""import Hence.Core.Tactic

/-! Conditions of solver loops, generated by scripts/solver_conditions.py from the code of the
Core backend. Do not edit. -/
open Hence.EVM Hence.Core.Math
set_option linter.unusedVariables false
set_option maxRecDepth 20000
namespace Hence.Core.Tactic.Loops
""")
for n, case in CASES.items():
    if not opts.names or n in opts.names:
        print("\n".join(conditions(n, *case)))
print("end Hence.Core.Tactic.Loops")
