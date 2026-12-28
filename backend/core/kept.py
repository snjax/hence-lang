"""Invariants that say nothing about the unknown of a method, and that a call could break.

`y = min ?` is solved from the invariants about y. The others have to hold because of the conditions of the method and
the state before it, as they do in a method without an unknown. The code does not test them: such a test would turn
a condition that the author forgot into calls that fail without a reason. So the build asks for a proof here.

A solver gives the proof, or numbers that speak against it. The numbers count only if the compiled program accepts the
call and leaves a state that breaks an invariant, after one that breaks none. If there is no answer, nothing is
refused: the certificate decides, and the condition is noted for the reader of a failure.
"""
from functools import lru_cache, reduce
from itertools import product
from math import prod
import os
from pathlib import Path
from random import Random
import subprocess
import sys

from .evm import MAX, selector
from .excess import show
from .interp import Broken, World, encode
from .ir import IRError
from .nat import INF, ONE, ZERO, add, compare, ite, lit, mul, term, value, word

TRIES, CLOCK = 3000, 30
SPARE = 0x5afe          # an account that holds what the others lack in a sum
SIGNS = {"add": "+", "sub": "-", "mul": "*", "div": "/", "mod": "%", "pow": "^", "eq": "==", "lt": "<", "le": "<="}


# The conditions

def tables_of(e):
    if not isinstance(e, list):
        return set()
    return ({e[1]} if e and e[0] == "read" else set()).union(*map(tables_of, e))


def duties(gen, p, st, names):
    """Record what has to follow at the end of a method. `st` has no unknown updates any more, `names` had them."""
    from .solve import After, balances, difference, monomials
    from .stock import Path as Point, State, bound_of
    changed = {u.table for u in st.updates}-names
    concerns = lambda e: tables_of(e) & changed and not tables_of(e) & names
    q = Point(gen, p)       # what is learned here must not change the code
    after, old, goals = After(gen, q, st, {}), State([], base=st.base), []
    for u in st.updates:        # otherwise the call fails
        fits = compare("le", after.read(u.table, u.keys), lit(gen.table_bound(u.table)))
        if u.kind == "sub":
            fits = ite(compare("le", u.amount, gen.current(q, st, u.table, u.keys)), fits, ZERO)
        q.assume(fits if u.cond is None else ite(u.cond, fits, ONE))
    for i in gen.spec["invariants"]:
        kind, table, *total = i["rule"]
        if kind == "sum" and table in changed and not gen.first and (all_ := objects(gen, table)):
            rest = [gen.expr(q, old, ["read", table, list(k)])[0] for k in all_]
            q.assume(compare("eq", reduce(add, rest), gen.expr(q, old, total[0])[0]))
    for i in gen.spec["invariants"]:
        rule, found = i["rule"], []
        if rule[0] == "holds":
            found = [(c, *after.expr(c)) for c in gen.conjuncts(rule[1]) if concerns(c)]
        elif rule[0] == "every":
            for c in gen.conjuncts(rule[2]):
                if not concerns(c):
                    continue
                places = {tuple(None for _ in rule[1])} if any(not gen.tables[t]["keys"] for t in tables_of(c) & changed) else set()
                for u in st.updates:
                    for pattern in gen.patterns(c, u.table):
                        env = [None]*len(rule[1])
                        for k, x in zip(pattern, u.keys):
                            if isinstance(k, list) and k[0] == "var":
                                env[k[1]] = x
                        places.add(tuple(env))
                for env in places:
                    env = [word((f"?{j}",), MAX if bound_of(t) is None else bound_of(t)) if x is None else x
                           for j, (x, t) in enumerate(zip(env, rule[1]))]
                    found.append((c, *after.expr(c, env)))
        elif rule[0] == "grows" and not gen.first and concerns(rule[1:]):
            (n1, o1), (d1, o2) = (after.expr(e) for e in rule[1:])
            (n0, _), (d0, _) = (gen.expr(q, old, e) for e in rule[1:])
            found = [(rule, compare("le", mul(n0, d1), mul(n1, d0)), o1+o2)]
        elif rule[0] == "sum" and concerns([["read", rule[1], []], rule[2]]):
            ms = {}
            before = ZERO if gen.first else gen.expr(q, old, rule[2])[0]
            parts = [(1, after.expr(rule[2])[0]), (-1, before)]
            for u in st.updates:
                if u.table == rule[1]:
                    changes = [(1 if u.kind == "sub" else -1, u.amount)]+[(1, gen.current(q, st, u.table, u.keys))]*(u.kind == "set")
                    parts += [(sign, t if u.cond is None else term("ite", u.cond, t, ZERO)) for sign, t in changes]
            for sign, t in parts:
                for m, c in monomials(t).items():
                    ms[m] = ms.get(m, 0)+sign*c
            found = [(rule, compare("eq", *difference({m: c for m, c in ms.items() if c})), [])]
        elif rule[0] == "adds" and concerns(rule[3:]):
            found = [(rule, compare("eq", *difference(ms)), needs) for needs, ms in balances(gen, q, st, after, rule)]
        for c, t, needs in found:
            for g in [t, *flat(needs)]:
                g = q.simplify(g)
                if value(g) or g.op == "le" and q.leq(*g.args):
                    continue
                goals.append((i["line"], spoken(c), g))
    for line, text, g in goals:
        (easy, _), (full, atoms) = Question(q, True).ask(g), Question(q).ask(g)
        gen.duties.append((gen.where, gen.entry, p.line, line, text, sorted(names), (easy, full), atoms))


def objects(gen, table):
    """All keys of a table with few of them, such as the members of an enum. The sum is then the sum of all entries."""
    from .stock import bound_of
    tops = [bound_of(t) for t in gen.tables[table]["keys"]]
    return [] if None in tops or prod(b+1 for b in tops) > 8 else list(product(*(range(b+1) for b in tops)))


def flat(needs, under=ONE):
    """Conditions as terms. One that is only needed in a case is an implication."""
    out = []
    for o in needs:
        if o[0] == "need":
            out.append(o[1] if under is ONE else ite(under, o[1], ONE))
        else:
            out += flat(o[2], ite(under, o[1], ZERO))+flat(o[3], ite(under, ite(o[1], ZERO, ONE), ZERO))
    return out


def spoken(e):
    """An expression of an invariant for a message."""
    if not isinstance(e, list):
        return show(e)
    op, *a = e
    if op == "read":
        return a[0]+"".join(f"[{spoken(k)}]" for k in a[1])
    if op == "var":
        return "abcdefgh"[a[0] % 8]
    if op == "grows":
        return f"nondecreasing({spoken(a[0])} / {spoken(a[1])})"
    if op == "sum":
        return f"sum({a[0]}) == {spoken(a[1])}"
    if op == "adds":
        return f"(sum of {spoken(a[2])}) == {spoken(a[3])}"
    if op == "ite":
        return f"(if {spoken(a[0])} then {spoken(a[1])} else {spoken(a[2])})"
    if op in SIGNS:
        text = f"{spoken(a[0])} {SIGNS[op]} {spoken(a[1])}"
        return text if op in ("eq", "lt", "le") else f"({text})"
    return op


# The question

class Question:
    """What a program point knows, as SMT-LIB over whole numbers. If it is to be `linear`, products and quotients of
    unknowns are any numbers with their bounds. That suffices for most proofs, but such numbers are no example."""
    def __init__(self, p, linear=False):
        self.linear = linear
        self.p, self.names, self.lines, self.atoms = p, {}, [], []

    def number(self, t):
        if t.id in self.names:
            return self.names[t.id]
        op, a = t.op, t.args
        lo, hi = self.p.bounds(t)
        if op == "lit":
            return str(a[0])
        if op in ("eq", "lt", "le"):
            body = f"(ite {self.truth(t)} 1 0)"
        elif op == "ite":
            body = f"(ite {self.truth(a[0])} {self.number(a[1])} {self.number(a[2])})"
        elif op in ("add", "mul"):
            body = f"({'+' if op == 'add' else '*'} {self.number(a[0])} {self.number(a[1])})"
        elif op in ("sub", "div", "mod"):
            x, y = map(self.number, a)
            body = {"sub": f"(ite (<= {y} {x}) (- {x} {y}) 0)", "div": f"(ite (= {y} 0) 0 (div {x} {y}))",
                    "mod": f"(ite (= {y} 0) {x} (mod {x} {y}))"}[op]
        elif op == "sat":
            x, y = map(self.number, a)
            body = f"(ite (<= {x} {y}) {x} (+ {y} 1))"
        else:
            body = None
            for x in a[1] if op == "read" else ():
                self.number(x)
        name = self.names[t.id] = f"t{len(self.names)}"
        if body is None:
            self.atoms.append((name, t, lo, hi))
        limit = None
        if self.linear and (op == "mul" and value(a[0]) is None and value(a[1]) is None
                            or op in ("div", "mod") and value(a[1]) is None):
            body, limit = None, self.number(a[0]) if op != "mul" else None
        self.lines.append(f"(declare-const {name} Int)")
        if body is not None:
            self.lines.append(f"(assert (= {name} {body}))")
        if limit:
            self.lines.append(f"(assert (<= {name} {limit}))")
        self.lines.append(f"(assert (<= {lo} {name}))")
        if hi < INF:
            self.lines.append(f"(assert (<= {name} {hi}))")
        return name

    def truth(self, t):
        if t.op in ("eq", "lt", "le"):
            x, y = map(self.number, t.args)
            return f"({ {'eq': '=', 'lt': '<', 'le': '<='}[t.op]} {x} {y})"
        if value(t) is not None:
            return "true" if value(t) else "false"
        return f"(not (= {self.number(t)} 0))"

    def ask(self, goal):
        for f, holds in list(self.p.truths.items()):
            said = self.truth(f)
            self.lines.append(f"(assert {said if holds else f'(not {said})'})")
        self.lines.append(f"(assert (not {self.truth(goal)}))")
        return "\n".join(self.lines), self.atoms


ASK = """
import sys, z3
for text in sys.stdin.read().split(";;"):
    s = z3.Solver()
    s.set("rlimit", 20000000)
    s.set("timeout", 10000)
    s.from_string(text)
    said = s.check()
    if said == z3.unsat:
        break
print(said)
if said == z3.sat:
    m = s.model()
    for d in m.decls():
        print(d.name(), m[d])
"""


@lru_cache(None)
def solver():
    """The Python of the engine's solvers, or None."""
    folder = str(Path(__file__).resolve().parents[2] / "scripts")
    if folder not in sys.path:
        sys.path.append(folder)
    try:
        import core_solvers
        return core_solvers.find()
    except (ImportError, SystemExit, OSError):
        return None


@lru_cache(None)
def answer(question):
    """What the solver says about the linear question and the full one: "unsat", None without an answer, or numbers for the names."""
    if not solver():
        return None
    try:
        run = subprocess.run([solver(), "-I", "-c", ASK], input=";;".join(question), text=True, capture_output=True, timeout=CLOCK)
    except subprocess.TimeoutExpired:
        return None
    said, *rows = run.stdout.splitlines() or ["unknown"]
    if said == "sat":
        return {k: int(v) for k, v in (r.split() for r in rows if len(r.split()) == 2) if v.isdigit()}
    return "unsat" if said == "unsat" else None


# The example

class Trial:
    """Runs the compiled program on numbers for the unknowns of a question."""
    def __init__(self, gen, program, where, entry=None):
        self.gen, self.spec, self.program = gen, gen.spec, program
        first = where == "constructor"
        self.m = program.constructor if first else program.receive if where == "receive" else next(
            m for m in program.methods if m.signature == entry)
        self.first, self.where = first, where

    def value(self, t, known):
        """A key under these numbers. None if it is not known."""
        return known.get(t, value(t))

    def run(self, known):
        """The arguments, the state before and the state after, if the call succeeds from a valid state and breaks a rule."""
        args, storage, sender, paid, now = {}, {}, 0xa11ce000, 0, 1
        for t, x in known.items():
            if t.op == "word":
                args |= {n: x >> 256*i & MAX for i, n in enumerate(t.args[0])}
            elif t.op == "ctx":
                sender, paid, now = (x if t.args[0] == n else d for n, d in (("sender", sender), ("value", paid), ("time", now)))
            elif t.op == "read" and t.args[2] == 0 and t.args[0] not in self.gen.gone:
                keys = tuple(self.value(k, known) for k in t.args[1])
                if None in keys:
                    return None
                place = self.place(t.args[0], keys)
                if storage.setdefault(place, x) != x:
                    return None
        words = [args.get(n, 0) for _, n in self.m.words()]
        w, me = World(timestamp=now), 0xc0de
        w.at(sender).balance = paid
        if self.first:
            before = {}
        else:
            before = self.filled(storage)
            if not self.valid(before, {sender, *words}):
                return None
            w.at(me).program, w.at(me).storage = self.program, self.physical(before)
        try:
            if self.first:
                me, _ = w.deploy(sender, self.program, words, paid)
                ok = me
            else:
                data = b"" if self.where == "receive" else selector(self.m.signature).to_bytes(4, "big")+encode(*words)
                ok, _ = w.transact(sender, me, data, paid)
        except Broken:
            return None
        after = self.logical(w.at(me).storage) if ok else None
        if not ok or self.valid(after, {sender, *words}) and (self.first or self.grown(before, after)):
            return None
        return words, before, after, paid

    def place(self, table, keys):
        return self.gen.tables[table]["group"], keys, table

    def physical(self, storage):
        """Split each wide scalar for the IR interpreter."""
        out = dict(storage)
        for t in self.gen.limbs:
            x = out.pop(self.place(t, ()), 0)
            for field, v in zip((t+".lo", t+".hi"), (x & MAX, x >> 256)):
                out[field, (), field] = v
        return out

    def logical(self, storage):
        """Reassemble scalars before evaluating a source invariant."""
        if not self.gen.limbs:
            return storage
        out = dict(storage)
        for t in self.gen.limbs:
            lo, hi = (out.pop((f, (), f), 0) for f in (t+".lo", t+".hi"))
            out[self.place(t, ())] = lo + (hi << 256)
        return out

    def filled(self, storage):
        """The rest of each sum belongs to somebody else. A sum counts only keys of the right type, so with few of them it is
        the first one without an entry. If each has one, the numbers are no example."""
        from .stock import bound_of
        out = dict(storage)
        for i in self.spec["invariants"]:
            if i["rule"][0] == "sum":
                _, table, total = i["rule"]
                rest = (self.eval(total, out) or 0)-sum(x for (_, _, t), x in out.items() if t == table)
                if rest > 0:
                    tops = [bound_of(t) for t in self.gen.tables[table]["keys"]]
                    keys = product(*([SPARE] if b is None or b >= SPARE else range(min(b, 15)+1) for b in tops))
                    free = next((x for x in (self.place(table, k) for k in keys) if x not in out), None)
                    if free is not None:
                        out[free] = rest
        return out

    def valid(self, storage, people):
        for name, t in self.gen.tables.items():
            top = self.gen.table_bound(name)
            if any(x > top for (_, _, n), x in storage.items() if n == name):
                return False
        for i in self.spec["invariants"]:
            kind, *a = i["rule"]
            if kind == "holds" and self.eval(a[0], storage) != 1:
                return False
            if kind == "sum" and self.eval(a[1], storage) != sum(x for (_, _, t), x in storage.items() if t == a[0]):
                return False
            if kind == "adds" and not self.balanced(a, storage, people):
                return False
            if kind == "every":
                envs = self.records(a[0], storage, people)
                if envs is None or any(self.eval(a[1], storage, env) != 1 for env in envs):
                    return False
        return True

    def balanced(self, rule, storage, people):
        """A sum over a part of the records, at the outer keys that occur. A record that nobody has written to counts nothing."""
        from .solve import named
        outer, types, part, total = rule
        inner = {tuple(env[len(outer):]) for (_, ks, t) in storage for k in self.gen.patterns(part, t)
                 if None not in (env := named(k, ks, len(outer)+len(types)))[len(outer):]}
        envs = self.records(outer, storage, people)
        return envs is not None and len(inner) < 50 and all(
            None not in (xs := [self.eval(part, storage, (*env, *x)) for x in inner]) and sum(xs) == self.eval(total, storage, env) for env in envs)

    def records(self, types, storage, people=frozenset()):
        """The keys that a rule for every record is tried with, or None if there are too many."""
        from .stock import bound_of
        seen = {k for _, ks, _ in storage for k in ks} | people | {0, 1}
        tops = map(bound_of, types)
        sets = [range(b+1) if b is not None and b < 16 else [k for k in seen if b is None or k <= b] for b in tops]
        return None if prod(map(len, sets)) > 5000 else product(*sets)

    def breaks(self, table, storage):
        """The first condition of an invariant that reads this field and does not hold, with its line."""
        storage = self.logical(storage)
        for i in self.spec["invariants"]:
            kind, *a = i["rule"]
            if kind not in ("holds", "every"):
                continue
            envs = [()] if kind == "holds" else self.records(a[0], storage) or ()
            conditions = [c for c in self.gen.conjuncts(a[-1]) if table in tables_of(c)]
            for env in envs:
                for c in conditions:
                    if self.eval(c, storage, env) == 0:
                        return i["line"], spoken(c)
        return None

    def grown(self, before, after):
        for i in self.spec["invariants"]:
            if i["rule"][0] == "grows":
                (n0, d0), (n1, d1) = ([self.eval(e, s) for e in i["rule"][1:]] for s in (before, after))
                if None in (n0, d0, n1, d1) or n0*d1 > n1*d0:
                    return False
        return True

    def eval(self, e, storage, env=()):
        """The value of an expression, or None if it has none."""
        if isinstance(e, int):
            return int(e)
        op, *a = e
        if op == "var":
            return env[a[0]]
        if op == "ite":
            c = self.eval(a[0], storage, env)
            return None if c is None else self.eval(a[1] if c else a[2], storage, env)
        if op == "sum":
            return sum(x for (_, _, t), x in storage.items() if t == a[0])
        if op == "read":
            if a[0] in self.gen.gone:
                plus, minus = ([self.eval(x, storage, env) for x in xs] for xs in self.gen.gone[a[0]])
                return None if None in plus+minus or sum(plus) < sum(minus) else sum(plus)-sum(minus)
            keys = tuple(self.eval(k, storage, env) for k in a[1])
            return None if None in keys else storage.get(self.place(a[0], keys), 0)
        if len(a) != 2:
            return None
        x, y = (self.eval(b, storage, env) for b in a)
        if x is None or y is None or op == "sub" and x < y or op in ("div", "mod") and not y or op == "pow" and (
                x > 1 and x.bit_length()*y > 8192):
            return None
        return {"add": lambda: x+y, "sub": lambda: x-y, "mul": lambda: x*y, "div": lambda: x//y, "mod": lambda: x % y,
                "pow": lambda: x**y, "eq": lambda: int(x == y), "lt": lambda: int(x < y), "le": lambda: int(x <= y)}[op]()


def guesses(atoms, seed=0):
    """Numbers at the ends of the ranges, where conditions change."""
    rng = Random(seed)
    ends = sorted({n for _, _, lo, hi in atoms for n in (lo, hi) if n < INF} | {0, 1, 2, 5, 100})
    for _ in range(TRIES):
        out = {}
        for _, t, lo, hi in atoms:
            x = rng.choice([lo, lo, lo+1, hi, hi-1, hi//2, hi-rng.randrange(16), rng.choice(ends), rng.choice(ends)+rng.randrange(8),
                            rng.randrange(1 << rng.randrange(1, max(2, min(hi, MAX).bit_length())))])
            out[t] = max(lo, min(x, hi, MAX))
        yield out


def check(gen, program):
    """Raise an error for a rule that a call can break, and note what stays open."""
    done = {}
    for where, entry, line, rule, text, unknown, question, atoms in gen.duties:
        said = answer(question)
        if said == "unsat":
            continue
        trial = Trial(gen, program, where, entry)
        first = [{t: said.get(n, lo) for n, t, lo, _ in atoms}] if said else []
        found = None
        for known in [*first, *guesses(atoms)]:
            if found := trial.run(known):
                break
        name = " and ".join(unknown)
        if not found:
            entry = f"{where}, line {line}: nothing in the method limits this call so far that `{text}` in line {rule} is known to hold after it. The invariant does not mention {name}, so the code does not test it"
            entry += "" if solver() else ". No solver was asked, since none is installed"
            if entry not in gen.notes:
                gen.notes.append(entry)
            continue
        raise IRError(f"line {line}: a call can break the invariant `{text}`.\n{example(gen, trial, *found)}\n"
                      f"line {rule}: this invariant does not mention {name}, so it determines nothing here and the code does not test it. "
                      f"Add a condition to `where` or `require` of {where} that keeps it")


def example(gen, trial, words, before, after, paid):
    shown = lambda s, only: ", ".join(f"{t}{''.join(f'[{k:#x}]' for k in ks)} = {s.get((g, ks, t), 0)}" for g, ks, t in sorted(only, key=str))
    call = f"{trial.where}({', '.join(map(str, words))})"+(f" with {paid} wei" if paid else "")
    kept = "" if trial.first else f"From {shown(before, before)}, which every invariant allows, "
    diff = [k for k in after if after[k] != before.get(k, 0)]
    return f"{kept}{call} succeeds and leaves {shown(after, diff)}."
