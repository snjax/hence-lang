"""Finds what the loops of compiled code keep: an invariant, a measure and a bound for each head.

Code of others says nothing about its loops. This looks for it in three steps:

1. Run. The tree of a method is run with numbers that pass its checks. Each arrival at a head gives one point.
2. Guess. What holds at all points is a guess: equations between products of the words, bounds that a guard gives, and the
   test of a `max ?` or `min ?` of the specification with a word of the loop as its solution.
3. Keep. A guess stays only if every start gives it and every round keeps it, as far as Z3 can tell.

The result is `cuts` and `loops` in the form of design/CoreHints.md. Nobody has to trust it: Lean proves every word, and a
wrong guess leaves a condition open.

Two kinds of expressions occur. A term of term.py is a word of the machine, modulo 2^256. An exact expression is a number:
an integer, a term, or a tuple with one of + - * / % ^ in front. A law compares exact expressions.
"""
import collections
import hashlib
import itertools
import json
import random
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path

from . import files, term, walk
from .files import nodes

EXACT = "+", "-", "*", "/", "%", "^"
COMPARE = {"<=": lambda a, b: a <= b, "<": lambda a, b: a < b, "=": lambda a, b: a == b}
PRIME = 2**521 - 1      # equations are found modulo this number
POINTS = 700            # at each head
TRIES = 4000            # inputs
ROUNDS = 400            # of one run
DEGREE = 3
WORDS = 7               # in one equation
SECONDS = 0.4           # for one question to Z3
SEARCH = 60             # seconds for all loops of one method
FEW = 8                 # a loop that copies a text may have so many rounds
SMALL = 4096            # a loop with a bound up to this is no reason to look for a better measure


# --- Numbers --------------------------------------------------------------

def atoms(t, out):
    """The parts of a term that the machine does not compute from others."""
    if isinstance(t, int):
        return out
    if t[0] == "sum":
        for x, _ in t[2]:
            atoms(x, out)
    elif t[0] in walk.PLAIN:
        for x in t[1:]:
            atoms(x, out)
    elif t[0] in EXACT or t[0] in COMPARE or t[0] in ("and", "or", "not"):
        for x in t[1:]:
            atoms(x, out)
    else:
        out[t] = True
    return out


def value(t, env):
    """The word that a term is."""
    if isinstance(t, int):
        return t
    if t[0] == "sum":
        return (t[1] + sum(k*value(x, env) for x, k in t[2])) % term.WORD
    if t in env:
        return env[t]
    if t[0] in walk.PLAIN:
        return term.op(t[0], *(value(x, env) for x in t[1:]))
    raise KeyError(t)


def exact(t):
    """The expression without the limit of a word, as people read the code."""
    if isinstance(t, int):
        return t
    if t[0] == "sum":
        plus, minus = [], []
        for x, k in t[2]:
            (plus if term.signed(k) > 0 else minus).append(times(abs(term.signed(k)), exact(x)))
        c = term.signed(t[1])
        if c:
            (plus if c > 0 else minus).append(abs(c))
        a = total(plus)
        return ("-", a, total(minus)) if minus else a
    match t:
        case ("mul", a, b):
            return "*", exact(a), exact(b)
        case ("shr", int(k), a):
            return "/", exact(a), 1 << k
        case ("shl", int(k), a):
            return times(1 << k, exact(a))
        case ("shl", a, b):
            return times(exact(b), ("^", 2, exact(a)))
        case ("div", a, b):
            return "/", exact(a), exact(b)
        case ("mod", a, b):
            return "%", exact(a), exact(b)
        case ("exp", a, b):
            return "^", exact(a), exact(b)
        case ("and", int(m), a) if term.low(m):
            return "%", exact(a), m+1
    return t


def total(xs):
    return 0 if not xs else xs[0] if len(xs) == 1 else ("+", *xs)


def times(*xs):
    k, rest = 1, []
    for x in xs:
        if isinstance(x, int):
            k *= x
        else:
            rest.append(x)
    if not k or not rest:
        return k
    xs = [k, *rest] if k != 1 else rest
    return xs[0] if len(xs) == 1 else ("*", *xs)


def parts(t):
    """The term and all terms in it."""
    if isinstance(t, tuple):
        if t and isinstance(t[0], str):
            yield t
        for x in t:
            yield from parts(x)


class Big(Exception):
    pass


def number(e, env):
    if isinstance(e, int):
        return e
    if e[0] not in EXACT:
        return value(e, env)
    a = [number(x, env) for x in e[1:]]
    match e[0]:
        case "+":
            return sum(a)
        case "*":
            out = 1
            for x in a:
                out *= x
            return out
        case "-":
            return max(0, a[0]-a[1])
        case "/":
            return a[0]//a[1] if a[1] else 0
        case "%":
            return a[0] % a[1] if a[1] else a[0]
    if a[0] > 1 and a[1]*a[0].bit_length() > 8192:
        raise Big
    return a[0]**a[1]


def true(law, env):
    match law[0]:
        case "and":
            return all(true(x, env) for x in law[1:])
        case "or":
            return any(true(x, env) for x in law[1:])
        case "not":
            return not true(law[1], env)
    a, b = side(law[1], env), side(law[2], env)
    if a == b == float("inf"):
        raise Big
    return COMPARE[law[0]](a, b)


def side(e, env):
    """The number of one side of a comparison. A power that nobody would write down is above every other number."""
    try:
        return number(e, env)
    except Big:
        def grows(e):
            return isinstance(e, int) or e[0] not in EXACT or e[0] in ("+", "*", "^") and all(map(grows, e[1:]))
        if grows(e) and all(number(x, env) for x in atoms(e, {}) if e[0] == "*"):
            return float("inf")
        raise


# --- What a tree says about a loop ------------------------------------------

@dataclass
class Way:
    """A path to a head: the conditions, each with its truth, and the new values."""
    conditions: tuple
    values: tuple


@dataclass
class Loop:
    head: walk.Head
    body: walk.Block
    starts: list = field(default_factory=list)      # (Way, Arrival)
    rounds: list = field(default_factory=list)      # Way
    inside: list = field(default_factory=list)      # the conditions of each round alone
    outer: tuple = ()                               # the heads around it
    points: list = field(default_factory=list)
    most: int = 0                                   # rounds in one run
    laws: list = field(default_factory=list)
    said: str = ""                                  # why something is missing
    idle: set = field(default_factory=set)          # words that change but that nobody reads

    @property
    def vars(self):
        return [self.head.name(p) for p in self.head.places]


def loops(tree):
    """The loops of a method by their number, the outer ones first."""
    out = {}

    def go(b, conditions, around):
        e = b.end
        if e[0] == "if":
            go(e[2], (*conditions, (e[1], True)), around)
            go(e[3], (*conditions, (e[1], False)), around)
        elif e[0] == "loop":
            l = out.setdefault(e[1].number, Loop(e[1], e[2]))
            l.starts.append((Way(conditions, e[3].values), e[3]))
            l.outer = tuple(n for n, _ in around)
            go(e[2], conditions, (*around, (e[1].number, len(conditions))))
        elif e[0] == "join":
            go(e[1], conditions, around)
        elif e[0] == "again":
            begun = dict(around)[e[1].number]
            l = out[e[1].number]
            l.rounds.append(Way(conditions, e[2]))
            l.inside.append(conditions[begun:])
    go(tree, (), ())
    return out


# --- Running the tree -------------------------------------------------------

def interesting(conditions):
    """Numbers near the constants of the conditions, and small ones."""
    found = {}

    def look(t):
        if isinstance(t, int):
            found.update({x: True for x in (t-1, t, t+1) if 0 <= x < term.WORD})
        elif isinstance(t, tuple):
            for x in t[1:]:
                look(x)
    for c in conditions:
        look(c)
    return [*range(12), *found]


def run(tree, env, found):
    """Follows the tree with the numbers in ENV and adds the points at each head to FOUND."""
    env, bodies, rounds, b = dict(env), {}, {}, tree
    trail = []
    while True:
        e = b.end
        if e[0] == "if":
            b = e[2] if value(e[1], env) else e[3]
        elif e[0] == "join":
            b = e[1]
        elif e[0] in ("loop", "again"):
            head = e[1]
            new = [value(x, env) for x in (e[3].values if e[0] == "loop" else e[2])]
            env.update(zip([head.name(p) for p in head.places], new))
            if e[0] == "loop":
                bodies[head.number], rounds[head.number] = e[2], 0
            else:
                rounds[head.number] += 1
                found[head.number].most = max(found[head.number].most, rounds[head.number])
            trail.append((head.number, dict(env)))
            if len(trail) > ROUNDS:
                break
            b = bodies[head.number]
        else:
            break
    # The first and the last points say most. Of the others some are enough.
    for n in found:
        own = [p for m, p in trail if m == n]
        found[n].points += own if len(own) <= 12 else own[:5] + own[-5:] + random.Random(len(own)).sample(own[5:-5], 2)
    return bool(trail)


def sample(tree, found, rng):
    """Inputs that reach the loops, and the points there."""
    conditions = {c for b in nodes(tree) if b.end[0] == "if" for c in [b.end[1]]}
    names = {}
    for b in nodes(tree):
        e = b.end
        for t in {"if": lambda: e[1:2], "again": lambda: e[2], "loop": lambda: (*e[3].values, *e[3].stack)}.get(e[0], tuple)():
            atoms(t, names)
    names = [n for n in names if n[0] != "phi"]
    near = interesting(conditions)

    def draw(name):
        x = rng.random()
        if x < 0.45:
            n = rng.choice(near)
        elif x < 0.75:
            n = rng.randrange(1 << rng.choice((3, 5, 8, 16)))
        else:
            n = rng.randrange(1 << rng.choice((32, 64, 128, 256)))
        return n % (1 << term.bits(name))
    hits = 0
    for _ in range(TRIES):
        env = {n: 0 if n == ("callvalue",) else draw(n) for n in names}
        if ("calldatasize",) in env:
            env["calldatasize",] = 4 + 32*32
        hits += run(tree, env, found)
        if hits >= 60 and all(len(l.points) >= POINTS for l in found.values()):
            break
    for l in found.values():
        seen = {}
        for p in l.points:
            seen.setdefault(tuple(sorted(p.items(), key=repr)), p)
        l.points = list(seen.values())
        rng.shuffle(l.points)


# --- Equations ----------------------------------------------------------------

def equations(points, words, degree):
    """Equations between products of the WORDS that hold at all points: [(coefficient, monomial)...] with sum zero. A monomial
    is a tuple of indices. Products of what an earlier equation gives are left out."""
    rows = [[number(w, p) for w in words] for p in points]
    columns, found, given = [()], [], []
    basis = []                      # reduced rows over the columns that are independent so far, as column vectors
    pivots = []
    order = [m for d in range(1, degree+1) for m in itertools.combinations_with_replacement(range(len(words)), d)]

    def column(m):
        out = []
        for r in rows:
            x = 1
            for i in m:
                x *= r[i]
            out.append(x % PRIME)
        return out

    def reduce(c):
        """C without its part along the basis, and the coefficients of that part."""
        part = []
        for (b, _), at in zip(basis, pivots):
            k = c[at]
            part.append(k)
            if k:
                c = [(x - k*y) % PRIME for x, y in zip(c, b)]
        return c, part
    names = []

    def insert(c, m):
        rest, part = reduce(c)
        at = next((i for i, x in enumerate(rest) if x), None)
        if at is None:
            # C is the sum of part[i] * basis[i], and each basis vector is known in terms of the columns before it.
            sums = {}
            for k, (_, combo) in zip(part, basis):
                for n, x in combo.items():
                    sums[n] = (sums.get(n, 0) + k*x) % PRIME
            return {n: x for n, x in sums.items() if x}
        inverse = pow(rest[at], -1, PRIME)
        combo = {m: inverse}
        for k, (_, old) in zip(part, basis):
            for n, x in old.items():
                combo[n] = (combo.get(n, 0) - k*x*inverse) % PRIME
        basis.append(([x*inverse % PRIME for x in rest], combo))
        pivots.append(at)
        names.append(m)
        return None
    insert(column(()), ())
    for m in order:
        if any(all(m.count(i) >= g.count(i) for i in g) for g in given):
            continue
        if len(names) >= len(rows) - 5:
            break
        sums = insert(column(m), m)
        if sums is None:
            continue
        given.append(m)
        fractions = {n: rational(x) for n, x in sums.items()}
        if None in fractions.values():
            continue
        scale = 1
        for _, d in fractions.values():
            scale = scale*d//gcd(scale, d)
        found.append([(scale, m), *((-n*scale//d, k) for k, (n, d) in fractions.items())])
    return found


def gcd(a, b):
    while b:
        a, b = b, a % b
    return a


def rational(x):
    """The fraction with a small numerator and denominator that is X modulo the prime."""
    limit = 1 << 259
    a, b, u, v = PRIME, x, 0, 1
    while b > limit:
        q = a//b
        a, b, u, v = b, a-q*b, v, u-q*v
    if abs(v) > limit or v == 0:
        return None
    return (b, v) if v > 0 else (-b, -v)


def equation(parts, words):
    """An equation as a law without subtraction."""
    left = [times(k, *(words[i] for i in m)) for k, m in parts if k > 0]
    right = [times(-k, *(words[i] for i in m)) for k, m in parts if k < 0]
    return "=", total(left), total(right)


# --- Solver -------------------------------------------------------------------

class Solver:
    """Questions to Z3 about words and exact numbers. No answer in time counts as unknown. With PLAIN a product of two words
    is a number that nothing is known about, and so is a power."""

    def __init__(self, plain=False):
        self.plain, self.products = plain, {}
        import z3
        self.z3, self.words, self.sides, self.powers = z3, {}, [], []

    def word(self, t):
        """The number of a word of the machine. Sums and products that can leave the word are taken modulo 2^256."""
        z3 = self.z3
        if isinstance(t, int):
            return z3.IntVal(t)
        if t in self.words:
            return self.words[t]
        if t[0] == "sum":
            x = z3.IntVal(term.signed(t[1])) + sum(term.signed(k)*self.word(y) for y, k in t[2])
            low = term.signed(t[1]) >= 0 and all(term.signed(k) > 0 for _, k in t[2])
            out = self.fold(x, 0 if low else None)
        elif t[0] == "mul":
            out = self.fold(self.word(t[1])*self.word(t[2]), 0)
        elif t[0] in ("div", "mod"):
            a, b = self.word(t[1]), self.word(t[2])
            out = z3.If(b == 0, 0, a/b if t[0] == "div" else a % b)
        elif t[0] == "shr" and isinstance(t[1], int):
            out = self.word(t[2])/(1 << t[1])
        elif t[0] == "and" and term.low(t[1]):
            out = self.word(t[2]) % (t[1]+1)
        elif t[0] in ("lt", "eq", "iszero"):
            out = z3.If(self.truth(t), 1, 0)
        else:
            out = z3.Int(f"w{len(self.words)}")
            self.sides += [0 <= out, out < 1 << term.bits(t)]
        self.words[t] = out
        return out

    def fold(self, x, low=None):
        z3 = self.z3
        if self.holds(z3.And(x < term.WORD) if low == 0 else z3.And(0 <= x, x < term.WORD)) is True:
            return x
        return x % term.WORD

    def truth(self, t):
        z3 = self.z3
        if isinstance(t, int):
            return z3.BoolVal(t != 0)
        match t[0]:
            case "lt":
                return self.word(t[1]) < self.word(t[2])
            case "eq":
                return self.word(t[1]) == self.word(t[2])
            case "iszero":
                return z3.Not(self.truth(t[1]))
            case "and" | "or" if term.bits(t) == 1:
                return (z3.And if t[0] == "and" else z3.Or)(self.truth(t[1]), self.truth(t[2]))
        return self.word(t) != 0

    def number(self, e):
        if isinstance(e, int):
            return self.z3.IntVal(e)
        if e[0] not in EXACT:
            return self.word(e)
        a = [self.number(x) for x in e[1:]]
        match e[0]:
            case "+":
                return sum(a[1:], a[0])
            case "*":
                out = a[0]
                for x in a[1:]:
                    out = out*x
                if self.plain and sum(not isinstance(x, int) for x in e[1:]) > 1:
                    k, rest = next((x for x in e[1:] if isinstance(x, int)), 1), tuple(sorted((x for x in e[1:] if not isinstance(x, int)), key=repr))
                    return k*self.products.setdefault(rest, self.z3.Int(f"product{len(self.products)}"))
                return out
            case "-":
                return self.z3.If(a[0] >= a[1], a[0]-a[1], 0)
            case "/":
                return a[0]/a[1]
            case "%":
                return a[0] % a[1]
        return self.power(*a)

    def power(self, a, b):
        """Z3 knows no powers. What is said here is how each one goes together with those that occurred before."""
        z3 = self.z3
        for c, d, x in self.powers:
            if c.eq(a) and d.eq(b):
                return x
        x = z3.Int(f"power{len(self.powers)}")
        if self.plain:
            self.powers.append((a, b, x))
            return x
        self.sides += [x >= 0, z3.Implies(a >= 1, x >= 1), z3.Implies(b == 0, x == 1), z3.Implies(b == 1, x == a)]
        if z3.is_int_value(a) and a.as_long() > 1:
            self.sides += [z3.Implies(b <= k, x <= a.as_long()**k) for k in (4, 8, 16, 32, 64, 96, 128, 192, 255)]
            self.sides += [z3.Implies(b >= k, x >= a.as_long()**k) for k in (4, 8, 16, 32, 64, 96, 128, 192, 255, 256)]
        for c, d, y in self.powers:
            if c.eq(a):
                self.sides += [z3.Implies(b == d, x == y), z3.Implies(b == d+1, x == a*y), z3.Implies(d == b+1, y == a*x)]
            else:       # by squares
                self.sides += [z3.Implies(z3.And(a == c, b == d), x == y)]
                for (e, m, u), (f, n, v) in (((a, b, x), (c, d, y)), ((c, d, y), (a, b, x))):
                    self.sides += [z3.Implies(z3.And(e == f*f, n == 2*m), u == v), z3.Implies(z3.And(e == f*f, n == 2*m+1), v == f*u)]
        self.powers.append((a, b, x))
        return x

    def law(self, l):
        z3 = self.z3
        match l[0]:
            case "and":
                return z3.And(*map(self.law, l[1:]))
            case "or":
                return z3.Or(*map(self.law, l[1:]))
            case "not":
                return z3.Not(self.law(l[1]))
        a, b = self.number(l[1]), self.number(l[2])
        return a <= b if l[0] == "<=" else a < b if l[0] == "<" else a == b

    def know(self, *facts):
        self.sides += facts

    def holds(self, goal):
        """True, False with an example, or None."""
        s = self.z3.SolverFor("QF_UFNIA")
        s.set("timeout", int(1000*SECONDS))
        s.add(*self.sides, self.z3.Not(goal))
        x = s.check()
        # About powers Z3 knows only what `power` says, so an example with one may be none.
        return True if x == self.z3.unsat else False if x == self.z3.sat and not self.powers else None


def replaced(e, new):
    """E with other terms for some of its words."""
    if isinstance(e, int):
        return e
    if e in new:
        return new[e]
    if e[0] == "sum":
        out = e[1]
        for x, k in e[2]:
            out = term.add(out, term.scale(replaced(x, new), k))
        return out
    if e[0] in walk.PLAIN and e[0] not in ("and", "or", "not") or e[0] in ("and", "or", "not") and not isinstance(e[1], tuple):
        return term.op(e[0], *(replaced(x, new) for x in e[1:]))
    if e[0] in EXACT or e[0] in COMPARE or e[0] in ("and", "or", "not"):
        return e[0], *(replaced(x, new) for x in e[1:])
    return e


# --- Guesses --------------------------------------------------------------------

class Guess:
    """The laws of the loops of one method. TESTS are those of the choices in its specification, as functions of the solution."""

    def __init__(self, tree, tests=(), seed=0):
        self.tree, self.tests, self.loops = tree, tests, loops(tree)
        self.rng = random.Random(seed)
        idle = self.dead() if self.loops else set()
        for l in self.loops.values():
            l.idle = idle & set(l.vars)

    def find(self):
        if not self.loops:
            return
        sample(self.tree, self.loops, self.rng)
        for l in self.loops.values():
            l.laws = self.guesses(l) if len(l.points) >= 20 else []
            if len(l.points) < 20:
                l.said = "no input was found that reaches it"
        self.keep()
        for l in self.loops.values():
            l.laws = self.few(l)
            self.measure(l)

    def words(self, l):
        """What an equation of the loop may speak about: the words that change, and what they are computed from."""
        used = {}
        for m in [l, *(m for m in self.loops.values() if l.head.number in m.outer)]:
            for v in (v for w in m.rounds for v in w.values):
                atoms(v, used)
            for c in (c for cs in m.inside for c, _ in cs):
                atoms(c, used)
        for w, _ in l.starts:
            for v in w.values:
                atoms(v, used)
        for n in l.outer:       # an outer loop decides what the inner one starts from
            used.update({w: True for w in self.words(self.loops[n]) if w[0] != "^"})
        own = l.vars
        gone = {v for n in l.outer for v in self.loops[n].vars if not self.placed(l, v)}
        own = [v for v in own if v not in l.idle]
        gone |= {v for m in self.loops.values() for v in m.idle}
        rest = [t for t in used if t not in l.vars and t not in gone and (t[0] != "phi" or self.placed(l, t)) and t != ("calldatasize",)]
        inner = {v for m in self.loops.values() if m is not l and l.head.number in m.outer for v in m.vars}
        rest = [t for t in rest if t not in inner]
        # A counter first: then an equation gives the other words by it.
        steps = [v for v in own if any(self.step(l, v))]
        return [*rest, *steps, *(v for v in own if v not in steps)][:WORDS] + self.powers(l, own)

    def step(self, l, v):
        """What each round adds to V, or 0 where it is no number."""
        i = l.vars.index(v)
        for w in l.rounds:
            d = term.add(w.values[i], v, -1)
            yield d if isinstance(d, int) else 0

    def powers(self, l, own):
        """Powers that the rounds build up, by a factor in each round or by squares."""
        out = []
        for i, v in enumerate(own):
            for w in l.rounds:
                new = w.values[i]
                factor = new[2][0][1] if isinstance(new, tuple) and new[0] == "sum" and new[1] == 0 and len(new[2]) == 1 and new[2][0][0] == v else (
                    next((x for x in new[1:] if x != v), None) if isinstance(new, tuple) and new[0] == "mul" and v in new[1:] else None)
                if factor is None and new == ("mul", v, v):
                    factor = v
                if factor is None or isinstance(factor, tuple) and factor in own and factor != v:
                    continue
                if factor == v:     # squares: some other word counts the halves
                    for j, n in enumerate(own):
                        if any(r.values[j] == term.op("shr", 1, n) for r in l.rounds):
                            out += [("^", v, n)] + [("^", exact(s.values[i]), exact(s.values[j])) for s, _ in l.starts]
                    continue
                for n, x in ((n, x) for n in own if n != v for x in self.step(l, n)):
                    if x in (1, term.MAX):
                        out.append(("^", factor, n))
        # Something is divided by a number in each round, such as the way between two ends, and a counter says how often.
        by = {1 << t[1] if t[0] == "shr" else t[2] for w in l.rounds for v in w.values for t in parts(v)
              if t[0] == "shr" and isinstance(t[1], int) or t[0] == "div" and isinstance(t[2], int) and t[2] > 1}
        for i, n in enumerate(own):
            if set(self.step(l, n)) == {1} and all(s.values[i] == 0 for s, _ in l.starts):
                for b in sorted(b for b in by if b < 1 << 32):
                    # `b^(k-n)` for a start that is `b^k`: a share of it is then a whole number as long as `n < k`
                    whole = [k for s, _ in l.starts for x in s.values if isinstance(x, int) and x > 1 for k in range(1, 256) if b**k == x]
                    out += [("^", b, ("-", k, n)) for k in dict.fromkeys(whole)] or [("^", b, n)]
        return list(dict.fromkeys(out))

    def dead(self):
        """The words of the loops that change and that nobody reads. Some compilers keep the last value of every variable of the
        body, and what a loop begins with counts only if it reads that."""
        own = {v for l in self.loops.values() for v in l.vars}
        read, given = set(), []

        def seen(x):
            if isinstance(x, tuple) and x in own:
                read.add(x)
            elif isinstance(x, (list, dict, tuple)):
                for y in x:
                    seen(y)
        for b in nodes(self.tree):
            if b.end[0] in ("loop", "again"):
                head, values = b.end[1], b.end[3].values if b.end[0] == "loop" else b.end[2]
                given += zip(map(head.name, head.places), values)
                seen(b.steps)
            else:
                seen([x for x in (*b.steps, *b.end) if not isinstance(x, walk.Block)])
        before = -1
        while before < len(read):
            before = len(read)
            for v, x in given:
                if v in read:
                    seen(x)
        return own - read

    @staticmethod
    def placed(l, t):
        """Whether the code keeps the word T somewhere while the loop runs."""
        return any(("stack", i) not in l.head.places and all(a.stack[i] == t for _, a in l.starts) for i in range(l.head.depth))

    def guesses(self, l):
        words, points = self.words(l), l.points
        good = []
        for p in points:
            try:
                for w in words:
                    number(w, p)
                good.append(p)
            except (Big, KeyError):
                pass
        words = [w for w in words if len({number(w, p) for p in good}) > 1 or w in l.vars]
        found = [equation(e, words) for e in equations(good, words, DEGREE)]
        changing = set(l.vars)
        out = [e for e in found if changing & atoms(e, {}).keys()]
        out += self.bounds(l, words, good) + self.solutions(l) + self.parts(l)
        out = [g for g in out if not l.idle & atoms(g, {}).keys() and self.fits(g, points)]
        return [g for g in out if g not in self.weaker(l, out)]

    def weaker(self, l, laws):
        """What a choice says about the next number, where it says the same about the number itself already."""
        return [("not", test(("+", v, 1))) for test in self.tests for v in l.vars if test(v) and ("not", test(v)) in laws]

    @staticmethod
    def fits(g, points):
        try:
            return all(true(g, p) for p in points)
        except KeyError:
            return False
        except Big:
            return True

    def bounds(self, l, words, points):
        """Comparisons of a word that changes with what the guards compare it with, and with where it began."""
        sides = {}
        for cs in l.inside:
            for c, _ in cs:
                if c[0] in ("lt", "eq"):
                    for x in c[1:]:
                        sides[exact(x)] = True
        begin = [exact(v) for w, _ in l.starts for v in w.values]
        own, inner = set(l.vars), {v for m in self.loops.values() if m is not l and l.head.number in m.outer for v in m.vars}
        others = [x for x in dict.fromkeys([*sides, *begin, *(w for w in words if w[0] != "^")])
                  if not inner & atoms(x, {}).keys() and "*" not in repr(x) and "%" not in repr(x)]
        out = []
        for v in l.vars:
            out.append(("<", 0, v))
            steps = [abs(term.signed(d)) for d in self.step(l, v)]
            for x in others:
                if x == v:
                    continue
                out += [("<=", v, x), ("<=", x, v)]
                for d in {d+1 for d in steps if d}:
                    out.append(("<=", v, ("+", x, d-1) if not isinstance(x, int) else x+d-1))
                if own & atoms(x, {}).keys() or x in sides:
                    out.append(("<", v, x))
        return list(dict.fromkeys(out))

    def parts(self, l):
        """A word that every round divides by the same number is a part of the first one, and a counter says which."""
        out = []
        for i, v in enumerate(l.vars):
            by = {e[2] for w in l.rounds if isinstance(e := exact(w.values[i]), tuple) and e[0] == "/" and e[1] == v}
            if len(by) != 1 or len(l.starts) != 1:
                continue
            first = exact(l.starts[0][0].values[i])
            for n in l.vars:
                if n != v and set(self.step(l, n)) == {1}:
                    begun = exact(l.starts[0][0].values[l.vars.index(n)])
                    power = "^", next(iter(by)), n if begun == 0 else ("-", n, begun)
                    out += [("<=", times(v, power), first), ("<", first, times(("+", v, 1), power))]
                    if begun == 0 and isinstance(power[1], int):      # as long as the part is not zero
                        out.append(("<=", n, max(k for k in range(256) if power[1]**k < 2**256)))
        return out

    def solutions(self, l):
        """The test of a choice, with words of the loop as its solution. Behind the loop it has to hold for the one that is
        returned, so what holds only then is a guess together with the guard."""
        out = []
        guards = [law(c, b) for cs in l.inside for c, b in cs[:1]]
        for test in self.tests:
            for v in l.vars:
                here, next_ = test(v), test(("+", v, 1))
                if here is None:
                    continue
                out += [here, ("not", here), ("not", next_)]
                out += [("or", g, here) for g in guards if g] + [("or", g, ("not", here)) for g in guards if g]
        return list(dict.fromkeys(out))

    # --- Keeping what is inductive

    def keep(self):
        """Drops every guess that a start does not give or a round does not keep. A mere bound also has to be proved."""
        ways = [(l, w) for l in self.loops.values() for w in [*(w for w, _ in l.starts), *l.rounds]]
        bounds = {id(l): set(self.mere(l)) for l in self.loops.values()}
        for strict in (False, True):        # first what is wrong goes, so that little depends on what is only unknown
            changed = True
            while changed:
                changed = False
                for l, w in ways:
                    if not l.laws:
                        continue
                    s = self.told(l, w)
                    new = dict(zip(l.vars, w.values))
                    for g in list(l.laws):
                        x = s.holds(s.law(replaced(g, new)))
                        if x is False or x is None and strict and g in bounds[id(l)]:
                            l.laws.remove(g)
                            changed = True

    def told(self, l, w):
        """A solver that knows what is known on a way to the head."""
        s, passed = Solver(), {}
        for t in (*w.values, *(c for c, _ in w.conditions)):
            atoms(t, passed)
        for m in self.loops.values():
            if any(v in passed for v in m.vars) or m.head.number in l.outer:
                s.know(*map(s.law, m.laws))
        s.know(*(s.truth(c) if b else s.z3.Not(s.truth(c)) for c, b in w.conditions))
        return s

    @staticmethod
    def mere(l):
        """The laws that only compare two sums."""
        def flat(e):
            return isinstance(e, int) or e[0] not in ("^", "*") and (e[0] not in EXACT or all(map(flat, e[1:])))
        return [g for g in l.laws if g[0] in ("<", "<=") and all(flat(x) for x in g[1:])]

    def few(self, l):
        """The laws without those that the others say already. Equations stay."""
        out = list(l.laws)
        for g in sorted(out, key=lambda g: (g[0] == "=", -len(repr(g)))):
            if g[0] == "=":
                continue
            s = Solver(plain=True)
            for w, _ in l.starts[:1]:       # what is known about the words that do not change
                own = {v for m in self.loops.values() for v in m.vars}
                s.know(*(s.truth(c) if b else s.z3.Not(s.truth(c)) for c, b in w.conditions if not own & atoms(c, {}).keys()))
            s.know(*(s.law(x) for x in out if x != g))
            if len(l.starts) == 1 and s.holds(s.law(g)) is True:
                out.remove(g)
        return out

    # --- Measures

    def measure(self, l):
        """A number that each round makes smaller, and the most that it can be at the start."""
        guards = {}
        for cs in l.inside:
            for c, b in cs:
                if c[0] == "lt":
                    guards[exact(c[2] if b else c[1])] = True
                if c[0] == "lt" and b:
                    guards["-", exact(c[2]), exact(c[1])] = True
                elif c[0] == "lt":
                    guards["-", ("+", exact(c[1]), 1) if not isinstance(c[1], int) else c[1]+1, exact(c[2])] = True
        plain = [*(g for g in guards if not isinstance(g, int)), *l.vars, *(("-", a, b) for a in l.vars for b in l.vars if a != b)]
        inner = {v for m in self.loops.values() if m is not l and l.head.number in m.outer for v in m.vars}
        plain.sort(key=lambda e: len(repr(e)))
        best = None
        for e in plain:
            if inner & atoms(e, {}).keys() or not self.falls(l, e, lambda x: x) or not self.surely(l, e, False):
                continue
            n = self.most(l, e)
            if n is not None and (best is None or n < best[1]):
                best = e, n, False
        if best is None or best[1] > SMALL:
            for e in plain:
                for more in (0, 1):
                    f = ("+", e, 1) if more else e
                    if inner & atoms(e, {}).keys() or not self.falls(l, f, clog) or not self.surely(l, f, True):
                        continue
                    n = self.most(l, f)
                    if n is not None and (best is None or clog(n) < best[1]):
                        best = f, clog(n), True
        l.rank = best
        if best is None:
            l.said = "no number was found that every round makes smaller"

    def short(self, l, limits):
        """The most rounds, if the conditions of the loop end it after FEW of them. LIMITS says what is known about a word, see `texts`.
        The engine can follow such a loop to its end, also if it copies memory from one computed place to another."""
        inner = {s[2] for b in nodes(l.body) for s in b.steps if s[0] == "read"}      # every round reads these anew
        ways = {(r.values, tuple((c, b) for c, b in own if not inner & atoms(c, {}).keys())) for r, own in zip(l.rounds, l.inside)}
        most = 0
        for conditions, values in {(w.conditions, w.values) for w, _ in l.starts}:
            now = [(dict(zip(l.vars, values)), conditions)]
            for k in range(FEW+1):
                following = []
                for words, path in now:
                    for values, own in ways:
                        more = *path, *((replaced(c, words), b) for c, b in own)
                        s = self.told(l, Way(more, ()))
                        s.know(*(x for t in {t: 0 for c, _ in more for t in atoms(c, {})} for x in limits(s, t)))
                        if s.holds(s.z3.BoolVal(False)) is not True:
                            following.append(({v: replaced(x, words) for v, x in zip(l.vars, values)}, more))
                if not following:
                    most = max(most, k)
                    break
                now = following
                if len(now) > 2*FEW:
                    return None
            else:
                return None
        return most

    def falls(self, l, e, by):
        """Whether E gets smaller in every round of the points."""
        some = False
        for p in l.points[:200]:
            for w, cs in zip(l.rounds, l.inside):
                try:
                    if all(bool(value(c, p)) == b for c, b in cs):
                        some = True
                        if by(number(e, dict(p) | dict(zip(l.vars, (value(v, p) for v in w.values))))) >= by(number(e, p)):
                            return False
                except KeyError:        # an inner loop lies on the way
                    some = True
                    break
        return some

    def surely(self, l, e, halves):
        """Whether Z3 can prove that each round makes E smaller, or halves it."""
        for w in l.rounds:
            s = self.told(l, w)
            old, new = s.number(e), s.number(replaced(e, dict(zip(l.vars, w.values))))
            if s.holds(s.z3.And(2*new <= old+1, old >= 2) if halves else new < old) is not True:
                return False
        return True

    def most(self, l, e):
        """The largest value of E at the start of the loop, or a number above it."""
        top = 0
        for w, _ in l.starts:
            s = Solver()
            for n in l.outer:
                s.know(*(s.law(x) for x in self.loops[n].laws))
            s.know(*(s.truth(c) if b else s.z3.Not(s.truth(c)) for c, b in w.conditions))
            x = s.number(replaced(e, dict(zip(l.vars, w.values))))
            if s.holds(x <= top) is True:
                continue
            low, high = top, 1
            while s.holds(x <= high) is not True:
                low, high = high, high*high if high > 1 else 2
                if high > 1 << 256:
                    return None
            while high - low > max(1, low >> 40):
                m = (low+high)//2
                if s.holds(x <= m) is True:
                    high = m
                else:
                    low = m
            top = high
        return top


def clog(n):
    """The number of halvings, rounded up."""
    return (n-1).bit_length() if n > 0 else 0


def law(c, b):
    """A condition of the code as a law."""
    if c[0] == "lt":
        return ("<", exact(c[1]), exact(c[2])) if b else ("<=", exact(c[2]), exact(c[1]))
    if c[0] == "eq":
        e = "=", exact(c[1]), exact(c[2])
        return e if b else ("not", e)
    return ("<", 0, exact(c)) if b else ("=", exact(c), 0)


# --- From the specification -------------------------------------------------------

ARITHMETIC = {"add": "+", "sub": "-", "mul": "*", "div": "/", "mod": "%", "pow": "^"}
TESTS = {"le": "<=", "lt": "<", "eq": "="}


def tests(method):
    """The tests of the choices of a method, each as a function that puts an expression in place of the solution."""
    known, out = {}, []
    for i, _ in enumerate(method["inputs"]):
        known[i] = "calldataload", 4+32*i

    def read(e, more):
        if isinstance(e, int):
            return e
        if e[0] == "var":
            return more.get(e[1], known.get(e[1]))
        if e[0] in ARITHMETIC or e[0] in TESTS:
            a = [read(x, more) for x in e[1:]]
            return None if None in a else ((ARITHMETIC | TESTS)[e[0]], *a)
        if e[0] in ("and", "or", "not"):
            a = [read(x, more) for x in e[1:]]
            return None if None in a else (e[0], *a)
        return None
    count = len(method["inputs"])
    for s in method["body"]:
        if s["op"] == "choose":
            own = range(count, count+len(s["names"]))
            if len(own) == 1:
                test = s["test"]
                out.append(lambda z, test=test, i=own[0], known_=dict(known): read(test, known_ | {i: z}))
            count += len(s["names"])
        elif s["op"] in ("let", "bind"):
            for i, _ in enumerate(s["names"]):
                known[count+i] = read(s["value"], {}) if len(s["names"]) == 1 else None
            count += len(s["names"])
    return out


# --- Hints --------------------------------------------------------------------------

class Unplaced(Exception):
    """A law speaks about a word that the code does not keep at the head."""


def hints(signature, guess):
    """`cuts` and `loops` of one method, and what is missing."""
    cuts, rows, missing = [], [], []
    for l in guess.loops.values():
        head, own = l.head, {}
        names = {v: f"v{i}" for i, v in enumerate(l.vars)}
        key = f"{signature}/loop@{head.pc}"
        if any(p[0] == "memory" and p[1] != 0 for p in head.places):
            missing.append((key, head.pc, "it changes memory at a place that is computed"))
            continue
        for v, p in zip(l.vars, head.places):
            own[v] = ["stack", p[1]] if p[0] == "stack" else ["memory", p[2]]

        def place(t):
            if t in names:
                return names[t]
            if t[0] == "calldataload" and isinstance(t[1], int) and t[1] % 32 == 4:
                return ["arg", (t[1]-4)//32]
            if t[0] in ("caller", "callvalue", "self", "timestamp"):
                return [t[0]]
            for i in range(head.depth):
                if ("stack", i) not in head.places and all(a.stack[i] == t for _, a in l.starts):
                    return ["stack", i]
            raise Unplaced(term.show(t))

        def said(e):
            if isinstance(e, int):
                return e
            if e[0] in EXACT or e[0] in COMPARE or e[0] in ("and", "or", "not"):
                return [e[0], *map(said, e[1:])]
            x = exact(e)
            return said(x) if x != e else place(e)
        kept = []
        for g in l.laws:
            try:
                kept.append(said(g))
            except Unplaced:
                pass
        cut = {"id": key, "pc": head.pc, "kind": "loop", "method": signature, "vars": [{"name": names[v], "at": own[v]} for v in l.vars],
               "depth": head.depth, "clobbers": []}
        if l.rank is None:
            missing.append((key, head.pc, l.said))
            continue
        e, n, halves = l.rank
        try:
            rows.append({"cut": key, "invariant": kept, "measure": ["clog", said(e)] if halves else said(e), "bound": n})
            cuts.append(cut)
        except Unplaced as x:
            missing.append((key, head.pc, f"its measure needs {x}"))
    return cuts, rows, missing


def texts(inputs, slots, limit):
    """What the specification says about the lengths of texts, as a function of a solver and a word: those of the INPUTS, and those in SLOTS,
    which have at most LIMIT bytes."""
    most, at = {}, 4
    for x in inputs:
        if isinstance(x["type"], list) and x["type"][0] == "text":
            most["calldataload", term.add(("calldataload", at), 4)] = x["type"][1]
        at += 32*x.get("count", 1)

    def limits(s, t):
        x = s.word(t)
        if t in most:
            return x <= most[t],
        if t[0] == "load" and t[2] in slots:
            # Vyper keeps the length alone. In solc the lowest bit says whether the text stands elsewhere.
            return (x <= limit,) if slots[t[2]] else (s.z3.If(x % 2 == 1, x/2 <= limit, (x/2) % 128 <= min(limit, 31)),)
        return ()
    return limits


def annotate(trees, spec, slots=None):
    """`cuts`, `loops`, what is missing, and the most rounds of each loop with only a few, for all methods with a tree. An outer
    loop comes before the ones inside. SLOTS has those of texts, and whether the length stands there alone."""
    methods = {m["signature"]: m for m in spec["methods"]}
    limit = max((t["value"][1] for t in spec.get("tables", []) if t["value"][0] == "text"), default=0)
    cuts, rows, missing, few = [], [], [], {}
    for signature, tree in trees.items():
        m = methods.get(signature)
        g = Guess(tree, tests(m) if m else ())
        g.find()
        a, b, c = hints(signature, g)
        limits = texts(m["inputs"] if m else (), slots or {}, limit)
        for pc in {pc for _, pc, _ in c}:
            ends = [g.short(l, limits) for l in g.loops.values() if l.head.pc == pc]
            if None not in ends:
                few[f"{signature}/loop@{pc}"] = max(ends)
        cuts, rows, missing = cuts+a, rows+b, missing+[x for x in c if x[0] not in few]
    return cuts, rows, missing, few


PAID = 2**24        # the gas of a transaction. A bound above it says nothing, so the method gets none


def gas(tree, bounds):
    """The most gas of a method, if BOUNDS has the most rounds of each loop by its number. None if one is missing."""
    if any(b.free for b in nodes(tree)):
        return None
    known = {}      # paths join, so a block can stand behind many of them

    def go(b, size):
        """The most gas from here to an end, under None, and to the next round of each loop that is open."""
        size = max(size, b.size)
        if (id(b), size) not in known:
            known[id(b), size] = at(b, size)
        return known[id(b), size]

    def at(b, size):
        match b.end:
            case ("if", *_) | ("join", *_):
                ends = [go(x, size) for x in b.end if isinstance(x, walk.Block)]
                out = {k: max(e[k] for e in ends if k in e) for k in {k for e in ends for k in e}}
            case ("loop", head, inner, *_):
                out = dict(go(inner, size))
                # if the first round writes a word of the loop for the first time, the engine follows it on its own
                rounds = (bounds[head.number]+any(p[0] == "memory" for p in head.places))*out.pop(head.number, 0)
                # the engine pays all rounds at the start, also inside of a round of another loop that is paid for already
                out = {k: rounds+n for k, n in ({None: files.memory(size)} | out).items()}
            case ("again", head, *_):
                out = {head.number: 0}
            case _:
                out = {None: files.memory(size)}
        return {k: b.gas+n for k, n in out.items()}
    try:
        return go(tree, 0)[None]
    except KeyError:
        return None


# --- The program. Z3 stands in the Python of the solvers only.

def look(work, spec, jobs=1):
    """What the loops of these methods keep: `cuts` and `loops`, the `gas` of the methods, and what is `missing`. A loop that WORK/link.json
    describes is left alone. Each method has a process of its own. The answer stays in WORK/loops.json until something changes."""
    import core_solvers
    lifted, spec = json.loads((work/"lift.json").read_text()), spec.get("host", spec)
    link = json.loads(p.read_text()) if (p := work/"link.json").is_file() else {}
    bounds = {x["cut"]: x["bound"] for x in link.get("loops", [])}
    given = {c["pc"]: bounds.get(c["id"]) for c in link.get("cuts", [])}
    methods, heads = {m["signature"]: m for m in spec["methods"]}, collections.defaultdict(dict)
    for h in lifted["heads"]:
        if h["method"] in methods:
            heads[h["method"]][str(h["pc"])] = given.get(h["pc"])
    wanted = sorted(n for n, x in heads.items() if n not in link.get("gas", {}) or any(int(pc) not in given for pc in x))
    if not wanted:
        return {"cuts": [], "loops": [], "counted": [], "gas": {}, "missing": []}
    known = json.loads(store.read_text()) if (store := work/"loops.json").exists() else {}
    own = [hashlib.sha256(Path(m.__file__).read_bytes()).hexdigest() for m in (sys.modules[__name__], walk, term)]
    ask = {n: json.dumps({"method": {**methods[n], "body": bare(methods[n]["body"])}, "given": heads[n],
                         "tables": [t for t in spec["tables"] if t["value"][0] == "text"]}) for n in wanted}
    key = {n: hashlib.sha256(json.dumps([lifted["runtime"]["sha256"], own, ask[n]]).encode()).hexdigest() for n in wanted}
    python = core_solvers.find()

    def search(n):
        try:
            run = subprocess.run([python, "-B", "-m", "backend.lift.loops", work.resolve()], input=ask[n], capture_output=True, text=True,
                                 cwd=Path(__file__).resolve().parents[2], timeout=SEARCH)
        except subprocess.TimeoutExpired:
            why = f"no answer after {SEARCH} s"
        else:
            if not run.returncode:
                return json.loads(run.stdout)
            why = (run.stderr.strip().splitlines() or ["no answer"])[-1]
        return {"cuts": [], "loops": [], "counted": [], "gas": None, "missing": [{"pc": int(pc), "why": why} for pc in heads[n]]}
    if left := [n for n in wanted if known.get(n, {}).get("key") != key[n]]:
        with ThreadPoolExecutor(jobs) as pool:
            known |= {n: {"key": key[n]} | x for n, x in zip(left, pool.map(search, left))}
        store.write_text(json.dumps(known, indent=1)+"\n")
    new = {f"{n}/loop@{pc}" for n in wanted for pc in heads[n] if int(pc) not in given}
    return {"cuts": [x for n in wanted for x in known[n]["cuts"] if x["id"] in new], "loops": [x for n in wanted for x in known[n]["loops"] if x["cut"] in new],
            "counted": sorted({pc for n in wanted for pc in known[n]["counted"] if pc not in given}), "gas": {n: known[n]["gas"] for n in wanted}, "missing": [{"method": n} | x for n in wanted for x in known[n]["missing"] if x["pc"] not in given]}


def bare(x):
    """A body without the numbers of its lines."""
    if isinstance(x, dict):
        return {k: bare(v) for k, v in x.items() if k != "line"}
    return [bare(v) for v in x] if isinstance(x, list) else x


def main():
    """The loops of one method. It stands in the input, with the bounds of the loops that somebody has given."""
    work, ask = Path(sys.argv[1]), json.load(sys.stdin)
    lifted, name = json.loads((work/"lift.json").read_text()), ask["method"]["signature"]
    w = walk.Walk(files.image(work/"runtime.hex"), fixed={x["key"]: x for x in lifted["fixed"]}, still={int(s, 16): int(v, 16) for s, v in lifted.get("still", ())})
    m = next(m for m in lifted["methods"] if m["signature"] == name)
    tree = w.run(int(m["selector"], 16)) if m["selector"] else w.run(None, data=False)
    slots = {x["root"]+x["offset"]: x["type"].startswith("String") for x in lifted["tables"]
             if isinstance(x["root"], int) and not x["steps"] and x["type"].lower().startswith(("string", "bytes[", "bytes storage"))}
    cuts, rows, missing, few = annotate({name: tree}, {"methods": [ask["method"]], "tables": ask["tables"]}, slots)
    bounds = {int(pc): n for pc, n in ask["given"].items()} | {int(k.rpartition("@")[2]): n for k, n in [(r["cut"], r["bound"]) for r in rows]+list(few.items())}
    heads = {b.end[1].number: bounds.get(b.end[1].pc) for b in nodes(tree) if b.end[0] == "loop"}
    price = gas(tree, {k: n for k, n in heads.items() if n is not None})
    json.dump({"cuts": cuts, "loops": rows, "counted": sorted({int(k.rpartition("@")[2]) for k in few}),
               "gas": price if price is not None and price < PAID else None,
               "missing": [{"pc": pc, "why": why} for _, pc, why in missing]}, sys.stdout)


if __name__ == "__main__":
    main()
