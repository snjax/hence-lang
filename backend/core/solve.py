"""Choices by the shape of their test.

A test splits into constraints L(n) <= R(n) with polynomial sides. Degree one
gives a rounded quotient. A side of degree two or more against a linear one is
convex. If quick.py has a cheap way for it, that one is taken: a formula with one
square root, or a guess with two exact tests. Else a search over powers of two
finds a start within a factor of two and integer Newton iteration from above ends
with the exact constraint as its exit test (Hence/Core/Math/Solve.lean). The cheap
way also falls back on that if its guess fails. Any other monotone test is bisected.
The exit tests are exact, so no result is checked afterwards.
"""
import math
import random

from . import kept, quick
from .evm import MAX
from .ir import IRError, Node
from .meet import value_note
from .nat import (INF, ONE, ZERO, Path, Term, add, boolean, compare, div, factors, ite, lit, mul, rebuild, sub,
                  subterms, term, value, word)


class Shape(Exception):
    """The test does not have the shape this solver needs."""


def contains(t, n):
    return n.id in subterms(t)


def subst(t, n, x, memo=None):
    memo = {} if memo is None else memo
    if t is n:
        return x
    if t.id not in memo:
        memo[t.id] = t if not contains(t, n) else rebuild(t, lambda u: subst(u, n, x, memo))
    return memo[t.id]


def conjuncts(t):
    if t.op == "ite" and t.args[2] is ZERO:
        return [*conjuncts(t.args[0]), *conjuncts(t.args[1])]
    return [t]


# Polynomials: lists of coefficient terms, lowest degree first.

def trim(p):
    p = list(p)
    while p and p[-1] is ZERO:
        p.pop()
    return p


def plus(p, q):
    n = max(len(p), len(q))
    p, q = [*p, *[ZERO]*(n-len(p))], [*q, *[ZERO]*(n-len(q))]
    return [add(a, b) for a, b in zip(p, q)]


def times(p, q):
    out = [ZERO]*max(0, len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] = add(out[i+j], mul(a, b))
    return out


def signed(t, n):
    """(P, N) with t = P - N."""
    if t is n:
        return [ZERO, ONE], []
    if not contains(t, n):
        return trim([t]), []
    if t.op in ("add", "sub", "mul"):
        (pa, na), (pb, nb) = signed(t.args[0], n), signed(t.args[1], n)
        if t.op == "add":
            return plus(pa, pb), plus(na, nb)
        if t.op == "sub":
            return plus(pa, nb), plus(na, pb)
        return plus(times(pa, pb), times(na, nb)), plus(times(pa, nb), times(na, pb))
    raise Shape(f"{t.op} of the unknown")


def sides(c, n):
    """A comparison as pairs (L, R) that mean L <= R."""
    a, b = c.args
    if c.op == "eq":
        return [*sides(term("le", a, b), n), *sides(term("le", b, a), n)]
    if c.op == "lt":
        a = add(a, ONE)
    elif c.op != "le":
        raise Shape(f"{c.op} of the unknown")
    if a.op == "div" and contains(a, n) and not contains(a.args[1], n):
        a, b = add(a.args[0], ONE), mul(add(b, ONE), a.args[1])
    elif b.op == "div" and contains(b, n) and not contains(b.args[1], n):
        a, b = mul(a, b.args[1]), b.args[0]
    (pa, na), (pb, nb) = signed(a, n), signed(b, n)
    return [(trim(plus(pa, nb)), trim(plus(pb, na)))]


def summands(t, scale=1):
    """The parts of a sum. A literal factor goes to each of them, as in (a + b)*2."""
    if t.op == "add":
        return [*summands(t.args[0], scale), *summands(t.args[1], scale)]
    if t.op == "mul" and value(t.args[1]) and t.args[0].op == "add":
        return summands(t.args[0], scale*value(t.args[1]))
    return [mul(t, lit(scale))]


def apart(xs, ys):
    """What two lists have in common, and the rest of each. The order does not depend on constant factors, so that a sum and a
    product of the same numbers are taken apart in the same way."""
    order = lambda t: t.args[0].id if t.op == "mul" and value(t.args[1]) is not None else t.id
    xs, ys = sorted(xs, key=order), sorted(ys, key=order)
    both, rest, other = [], [], list(ys)
    for x in xs:
        if x in other:
            other.remove(x)
            both.append(x)
        else:
            rest.append(x)
    return both, rest, other


def merge(c, x, y):
    """ite(c, x, y) pushed below what both have in common."""
    if x is y:
        return x
    if x.op == "add" or y.op == "add":
        both, xs, ys = apart(summands(x), summands(y))
        if len(xs) == len(ys):
            out = [*both, *(merge(c, a, b) for a, b in zip(xs, ys))]
            total = out[0]
            for t in out[1:]:
                total = add(total, t)
            return total
    elif x.op == y.op == "mul":
        (m, xs), (n, ys) = factors(x), factors(y)
        both, xs, ys = apart(xs, ys)
        if len(xs) == len(ys):
            g = math.gcd(m, n)
            m, n = m//g, n//g
            out = lit(g)
            for i, (a, b) in enumerate(zip(xs, ys)):
                # A unit that only one case has belongs to a factor that only this case has.
                out = mul(out, merge(c, a, b) if i else merge(c, mul(a, lit(m)), mul(b, lit(n))))
            if not xs:
                out = mul(out, ite(c, lit(m), lit(n)))
            for t in both:
                out = mul(out, t)
            return out
    return ite(c, x, y)


def splitter(t, n):
    """A condition without the unknown that selects how the unknown occurs."""
    for u in subterms(t).values():
        if u.op == "ite" and contains(u, n) and not contains(u.args[0], n):
            c = u.args[0]
            while c.op == "ite":        # one of several joined conditions, since a path knows only single ones
                c = c.args[0]
            return c
    return None


def polynomials(gen, p, cs, n):
    c = next((s for t in cs if (s := splitter(t, n)) is not None), None)
    if c is None:
        out = []
        for t in cs:
            if t.op not in ("eq", "le", "lt"):
                raise Shape(f"{t.op} of the unknown")
            out += [cancel(p, l, r) for l, r in sides(t, n)]
        return out
    found = []
    for side in (True, False):
        q = Path(gen, p)
        q.assume(c, side)
        if not q.dead:
            found.append(polynomials(gen, q, [x for t in cs for x in conjuncts(q.simplify(subst(t, c, ONE if side else ZERO)))], n))
    if not found:
        raise Shape("no call that gets here has a solution")
    if len(found) == 1:
        return found[0]
    a, b = found
    if len(a) != len(b):
        raise Shape("the constraints differ between cases")
    out = []
    for (l1, r1), (l2, r2) in zip(a, b):
        pair = []
        for x, y in ((l1, l2), (r1, r2)):
            k = max(len(x), len(y))
            x, y = [*x, *[ZERO]*(k-len(x))], [*y, *[ZERO]*(k-len(y))]
            pair.append([merge(c, u, v) for u, v in zip(x, y)])
        out.append(tuple(pair))
    return out


def cancel(p, l, r):
    """Remove the common part of coefficients that can be compared."""
    k = max(len(l), len(r))
    l, r = [*l, *[ZERO]*(k-len(l))], [*r, *[ZERO]*(k-len(r))]
    for i in range(1, k):
        a, b = l[i], r[i]
        if a is ZERO or b is ZERO:
            continue
        if p.leq(b, a):
            l[i], r[i] = sub(a, b), ZERO
        elif p.leq(a, b):
            l[i], r[i] = ZERO, sub(b, a)
    return trim(l), trim(r)


def at(p, i):
    return p[i] if i < len(p) else ZERO


# Control flow around emitted code

def either(gen, p, c, yes, no, note=None):
    """The result of one of two computations, each emitted in its own arm. `note` tells what it is."""
    c = p.simplify(c)
    if value(c) is not None:
        return yes(p) if value(c) else no(p)
    flag = p.truth(c)
    arms, results = [], []
    for side, f in ((True, yes), (False, no)):
        q = Path(gen, p)
        q.assume(c, side)
        arms.append(q)
        if q.dead:
            q.emit("revert")
            results.append(None)
        else:
            results.append(f(q))
    alive = [(q, r) for q, r in zip(arms, results) if r is not None]
    if not alive:  # The facts exclude both, so no call gets here.
        p.dead = True
        p.guard(0)
        return ZERO
    k = max(q.width(r) for q, r in alive)
    top = max(q.hi(r) for q, r in alive)
    low = min(q.lo(r) for q, r in alive)
    words = [[0]*k if r is None else q.words(r, k) for q, r in zip(arms, results)]
    if len(alive) == 1:
        i = 0 if results[1] is None else 1
        blocks = [None, None]
        names = [gen.fresh() for _ in range(k)]
        blocks[i] = arms[i].out + [Node("yield", (), tuple(words[i]))]
        blocks[1-i] = arms[1-i].out
        p.out.append(Node("if", tuple(names), (flag,), blocks=tuple(blocks), line=p.line))
    else:
        before = p.fork()
        names = p.join(flag, arms, words)
        if note:
            note(before, names)
    t = word(names, top)
    p.floor(t, low)
    return t


def long_division(gen, p, op, a, b, k):
    """Quotient or remainder for a divisor of two words, by scaled estimates from below."""
    if p.width(b) > 2:
        raise IRError(f"line {p.line}: division by a value of {p.width(b)} words")
    t = term(op, a, b)

    def short(q):
        q.cap(b, MAX)
        return word(q.quotient(op, a, b, q.width(t)), q.hi(t))

    def wide(q):
        n, m = q.width(a), max(1, q.width(term("div", a, b)))
        low, high = q.words(b, 2)
        x, bits = high, 0
        for s in (128, 64, 32, 16, 8, 4, 2, 1):
            f = q.op("shl", s.bit_length()-1, q.op("gt", x, (1 << s)-1))
            bits = q.op("or", bits, f)
            x = q.op("shr", f, x)
        bits = q.op("add", bits, 1)     # the high word is positive
        back = q.op("sub", 256, bits)
        d = q.op("add", q.op("shr", 1, q.op("or", q.op("shr", bits, low), q.op("shl", back, high))), 1)
        rest, quot = [gen.fresh() for _ in range(n)], [gen.fresh() for _ in range(m)]
        r = Path(gen, q)
        left, done = word(rest, q.hi(a)), word(quot, (1 << 256*m)-1)
        more = compare("le", b, left)
        r.out.append(Node("if", (), (r.truth(more),), line=p.line,
                          blocks=([Node("yield")], [Node("break", (), (*rest, *quot))])))
        r.assume(more)
        ws = [*rest, 0]
        shifted = [r.op("or", r.op("shr", bits, u), r.op("shl", back, v)) for u, v in zip(ws, ws[1:])]
        # The divisor is at least 2^256, so the estimate is short by one word.
        e = div(div(word(shifted, q.hi(a) >> 1), lit(2)), word((d,), 1 << 255))
        r.cap(e, q.hi(t))
        e = word([r.op("or", w, z) if i == 0 else w for i, (w, z) in enumerate(zip(r.words(e, m), [
            r.op("iszero", any_of(r, r.words(e, m)))]+[0]*m))], q.hi(t))
        r.emit("continue", *r.difference(rest, r.words(mul(e, b), n)), *r.sum(quot, r.words(e, m)))
        outs = [gen.fresh() for _ in range(n+m)]
        # With x = left/b a round leaves less than 1 + (2x+2)/(2^255+2), and nothing if x < 2. So x < 2^254 takes
        # two rounds, and each word more takes one more.
        exact = lambda xs: "("+" + ".join(f"{x}*{1 << 256*i}" if i else x for i, x in enumerate(xs))+")"
        above, below = spelled(q, a), spelled(q, b)
        q.out.append(Node("loop", tuple(outs), (*q.words(a, n), *[0]*m), {
            "vars": (*rest, *quot), "bound": n+1, "solver": "division", "below": below, "above": above,
            "invariant": f"{above} = {exact(quot)} * {below} + {exact(rest)}", "measure": exact(rest)}, (r.out,), p.line))
        return word(outs[n:], q.hi(t)) if op == "div" else word(outs[:2], q.hi(t))
    return p.words(either(gen, p, compare("le", b, lit(MAX)), short, wide,
                          lambda before, names: value_note(p, before, names, t)), k)


def any_of(p, xs):
    out = 0
    for x in xs:
        out = p.op("or", out, x)
    return out


# Rounds of the Newton loop, as proved in Hence/Core/Math/Shrink.lean

def shrink(k, K, W, L, e):
    return min(max(e-1, 0), 1 + e*(K*e*W + 2*(L+e))//(2*(L+e)*W), max(0, e+1 - e*W//(k*(W+1))))


def rounds(k, K, W, R, bits):
    """The least N with covers k K W R bits N."""
    most = 0
    for i in range(bits):
        e, n = min((R-1) << (i+1), 1 << bits), 0
        while e:
            e, n = shrink(k, K, W, 1 << i, e), n+1
        most = max(most, n)
    return most


def horner(coefficients, x):
    out = ZERO
    for a in reversed(coefficients):
        out = add(mul(out, x), a)
    return out


def ratio(p, a, b):
    """An upper bound of a / b as a fraction, after cancelling common factors."""
    (n, xs), (d, ys) = factors(a), factors(b)
    ys = list(ys)
    for x in xs:
        if x in ys and p.lo(x):
            ys.remove(x)
        else:
            n *= p.hi(x)
    for y in ys:
        d *= p.lo(y)
    return n, d


LIMIT = 512         # bits of an unknown that a search may handle


def outside(p, P, M):
    """The least E such that no admitted z >= 2^E satisfies P(z) <= M(z)."""
    best = LIMIT+1
    for e in range(LIMIT+1):
        x = 1 << e
        if sum(p.lo(a)*x**i for i, a in enumerate(P)) > sum(p.hi(a)*x**i for i, a in enumerate(M)):
            best = e
            break
    # Or every term on the right is a small share of some higher term on the left.
    need, share = 0, max(1, sum(a is not ZERO for a in M))+1
    for i, a in enumerate(M):
        if a is ZERO:
            continue
        found = LIMIT+1
        for j in range(i+1, len(P)):
            n, d = ratio(p, a, P[j])
            if d and n.bit_length() < LIMIT*2:
                e = 0
                while d << e*(j-i) < n*share:
                    e += 1
                found = min(found, e)
        need = max(need, found)
    best = min(best, need)
    if best > LIMIT:
        raise IRError(f"line {p.line}: the solution has no bound below 2^{LIMIT}")
    return best


class Sample:
    """Random values of the leaves that satisfy the known facts, to judge candidate starts.

    With an odd seed all are equally far below their greatest values, whatever their units are.
    That is the usual state of a table. A `loose` sample excepts what has no limit of its own.
    """
    def __init__(self, p, terms, seed, loose=False):
        self.p, self.r, self.known = p, random.Random(seed), {}
        self.typical, below = seed % 2 == 1, self.r.randint(0, 40)
        for t in terms:
            for u in subterms(t).values():
                if u.op in ("word", "read", "ctx") and u not in self.known:
                    lo, hi = p.lo(u), p.hi(u)
                    bits = self.r.randint(lo.bit_length(), hi.bit_length())
                    if self.typical and not (loose and hi == MAX):
                        bits = max(lo.bit_length(), hi.bit_length()-below)
                    self.known[u] = min(hi, max(lo, self.r.getrandbits(bits) if bits else 0))

    def eval(self, t):
        if t in self.known:
            return self.known[t]
        if t.op == "lit":
            return value(t)
        if t.op == "ite":
            return self.eval(t.args[1] if self.eval(t.args[0]) else t.args[2])
        a, b = (self.eval(x) for x in t.args)
        return int({"add": lambda: a+b, "sub": lambda: max(0, a-b), "mul": lambda: a*b,
                    "div": lambda: a//b if b else 0, "mod": lambda: a % b if b else 0, "pow": lambda: a**min(b, 512),
                    "eq": lambda: a == b, "lt": lambda: a < b, "le": lambda: a <= b}[t.op]())

    def fits(self):
        leaves = set(self.known)
        for t, v in self.p.truths.items():
            if {u for u in subterms(t).values() if u.op in ("word", "read", "ctx")} <= leaves and bool(self.eval(t)) != v:
                return False
        return True


def candidate(p, P, M, top):
    """A subterm of the coefficients that seems to be a close start from above. Only a guess.

    If hardly any typical state fits the facts, those without a limit of their own get any size. An example is a stored
    time without a limit that must not lie behind a block time with one."""
    found, enough = judged(p, P, M, top)
    return found if enough else judged(p, P, M, top, True)[0]


def judged(p, P, M, top, loose=False):
    """The best start, if one is good enough, and whether there were enough typical states to judge it."""
    terms = [t for t in (*P, *M) if value(t) is None]
    options = {u for t in terms for u in subterms(t).values()
               if value(u) is None and u.op not in ("eq", "lt", "le") and p.width(u) <= (top.bit_length()+255)//256}
    options = sorted(options, key=lambda u: u.id)
    scores = {u: 0.0 for u in options}
    good = typical = 0
    for seed in range(400):
        if good >= 24 and typical >= 8 or not options:
            break
        s = Sample(p, [*P, *M], seed, loose)
        if not s.fits():
            continue
        good += 1
        typical += s.typical
        ps, ms = [s.eval(a) for a in P], [s.eval(a) for a in M]
        below = lambda z: sum(a*z**i for i, a in enumerate(ps)) <= sum(a*z**i for i, a in enumerate(ms))
        if not below(0):
            continue
        hi = 1
        while below(hi) and hi < 1 << 600:
            hi *= 2
        lo = hi//2
        while hi-lo > 1:
            mid = (lo+hi)//2
            lo, hi = (mid, hi) if below(mid) else (lo, mid)
        keep = []
        for u in options:
            x = s.eval(u)
            if x >= hi:
                scores[u] += (math.log2(x)-math.log2(hi))*s.typical
                keep.append(u)
        options = keep
    if typical < 4 or not options:
        return None, typical >= 4 or not options
    best = min(options, key=lambda u: (scores[u], u.id))
    return best if scores[best]/typical < 3 else None, True


def newton(gen, p, P, M, ceiling=None):
    """The greatest z with P(z) <= M(z), for M linear and P(0) <= M(0).

    `ceiling` is a term that is known to violate the constraint.
    """
    k = len(P)-1
    if not p.lo(P[-1]):
        # If a condition chooses the degree, it decides the other coefficients as well.
        def known(q, P):
            return [q.simplify(t) for t in P]

        def smaller(q):
            return root(gen, q, trim(known(q, P[:-1])), trim(known(q, M)), ceiling)

        def full(q):
            return newton(gen, q, known(q, P), trim(known(q, M)), ceiling)
        return either(gen, p, compare("eq", P[-1], ZERO), smaller, full)
    if ceiling is not None:
        E = p.hi(ceiling).bit_length()
    else:
        E, ceiling = outside(p, P, M), None
    guess = None
    if ceiling is None and max(p.width(t) for t in (*P, *M)) <= 3:      # else the check costs too much code
        guess = gen.guess() or candidate(p, P, M, 1 << E)
    if guess is not None:
        guess = p.simplify(guess)
        if p.width(guess) > (E+256)//256:
            guess = None
    if not gen.first:
        x = quick.plain(gen, p, P, M)
        if x is not None:
            return x
        near = guess if guess is not None else gen.guess() or ceiling
        x = quick.solution(gen, p, P, M, E, near and p.simplify(near))
        if x is not None:
            return x
    return shared(gen, p, P, M, E, ceiling, guess, p.leq(at(M, 1), at(P, 1)))


def merge_shapes(uses):
    """Serve similar shapes by one function that assumes only what holds for all of them.

    They need equally many words. A shape without a guess joins one with a guess and passes zero.
    """
    roots = {**quick.merged(uses), **{key: key for key in uses if key[0] == "floor"}}
    uses = [key for key in uses if key[0] not in ("root", "floor")]
    words = lambda f: ("words", (f[1]+255)//256) if isinstance(f, tuple) else f
    pattern = lambda facts: tuple(map(words, facts))
    guesses = {}
    for a, b, facts, E, violates, guess, monotone in uses:
        if guess:
            guesses[a, b, pattern(facts[:-1]), E, monotone] = facts[-1]
    groups = {}
    for key in uses:
        a, b, facts, E, violates, guess, monotone = key
        twin = guesses.get((a, b, pattern(facts), E, monotone))
        if not violates and not guess and twin:
            facts, guess = (*facts, (0, twin[1])), True
        groups.setdefault((a, b, pattern(facts), E, violates, guess, monotone), []).append((key, facts))
    out = {}
    for (a, b, _, *rest), keys in groups.items():
        facts = tuple((min(f[0] for f in fs), max(f[1] for f in fs)) if isinstance(fs[0], tuple) else fs[0]
                      for fs in zip(*(facts for _, facts in keys)))
        for k, _ in keys:
            out[k] = a, b, facts, *rest
    return {**out, **roots}


def extent(p, t):
    """The least value of a term and the number of its bits, rounded so that similar shapes agree."""
    lo, hi = p.lo(t).bit_length(), max(1, p.hi(t).bit_length())
    return 1 << (lo-1)//8*8 if lo else 0, hi if hi % 256 == 0 else min((hi+7)//8*8, (hi+255)//256*256)


def shared(gen, p, P, M, E, ceiling, guess, monotone):
    """Call a function for this shape. It depends on the sizes of the operands, not on what they mean."""
    if gen.first and any(value(t) is None for t in (*P, *M)):
        # The engine follows creation code round by round, and only constants tell it which round is the last one.
        raise IRError(f"line {p.line}: a constructor does not support a search for a root yet, except for that of a constant. "
                      "Take the root as an argument and require that it is the right one")
    E = min((E+7)//8*8, max(E, 255)) if E < 256 else (E+7)//8*8
    start = ceiling if ceiling is not None else guess
    operands = [*P, *M, *([start] if start is not None else [])]

    def fact(t):
        return value(t) if value(t) is not None and t is not start else extent(p, t)
    key = len(P), len(M), tuple(map(fact, operands)), E, ceiling is not None, guess is not None, monotone
    gen.uses[key] = gen.uses.get(key, 0)+1
    if gen.once:
        merged, count = gen.once
        key = merged.get(key, key)
        if count.get(key) == 1:
            return search(gen, p, P, M, E, start, ceiling is not None, monotone)
        if key[5] and start is None:
            operands.append(ZERO)
    facts, size = key[2], (E+256)//256
    width = lambda f: (f[1]+255)//256
    if key not in gen.solvers:
        # Only the facts of the shape hold here, not those of the call that came first.
        q, names, known = Path(gen), [], []
        q.line = p.line
        for f in facts:
            if not isinstance(f, tuple):
                known.append(lit(f))
                continue
            xs = tuple(f"a{len(names)+i}" for i in range(width(f)))
            names += xs
            known.append(word(xs, (1 << f[1])-1))
            q.floor(known[-1], f[0])
        inner = known[:len(P)], known[len(P):len(P)+len(M)]
        q.granted(known, [(f[0], (1 << f[1])-1) if isinstance(f, tuple) else f for f in facts], compare("le", inner[0][0], inner[1][0]))
        root = search(gen, q, *inner, E, *(known[len(P)+len(M):] or [None]), key[4], monotone)
        q.emit("return", *q.words(root, size))
        # Parameters need names of their own, since functions may be expanded in place.
        gen.solvers[key] = gen.function("solve", names, size, q.out)
        gen.functions[gen.solvers[key]].states = stated(key, size)
    args = [x for t, f in zip(operands, facts) if isinstance(f, tuple) for x in p.words(t, width(f))]
    outs = tuple(gen.fresh() for _ in range(size))
    p.emit("invoke", *args, out=outs, function=gen.solvers[key])
    return word(outs, 1 << E)


def stated(key, size):
    """What a solver computes, as the body of a method with the arguments a0, a1, ..., and what it takes for
    granted about them. The function itself tests none of this. `beyond` is above every result.

    P(z) - M(z) is convex and not positive at zero, so the numbers that violate the constraint begin at one
    point. It has to lie below a number that fits the words of the function.
    """
    a, b, facts, E, violates, _, monotone = key
    count, terms, law = 0, [], []
    for f in facts:
        if not isinstance(f, tuple):
            terms.append(f)
            continue
        low, bits = f
        n = (bits+255)//256
        terms.append(tuple(range(count, count+n)))
        count += n
        if low:
            law.append(["<=", low, number(terms[-1])])
        if bits % 256:
            law.append(["<", number(terms[-1]), 1 << bits])
    P, M = terms[:a], terms[a:a+b]
    beyond = number(terms[a+b]) if violates else 1 << E

    def at_(p, x):
        """The value of a polynomial."""
        xs = [c if i == 0 or c == 0 else product(c, power(x, i)) for i, c in enumerate(map(number, p))]
        known = sum(c for c in xs if isinstance(c, int))
        xs = [c for c in xs if not isinstance(c, int)]
        return ["+", *xs, *([known] if known else [])] if len(xs)+bool(known) > 1 else xs[0] if xs else known

    def compare_(rel, x, y):
        known = isinstance(x, int) and isinstance(y, int)
        if not (known and (x <= y if rel == "<=" else x < y) or rel == "<=" and x == 0):
            law.append([rel, x, y])
    compare_("<=", at_(P[:1], 0), at_(M[:1], 0))
    compare_("<", at_(M, beyond), at_(P, beyond))
    if monotone:
        compare_("<=", at_(M[1:2], 0), at_(P[1:2], 0))
    # One bound may follow from another one.
    law = [r for r in law if not (r[0] == "<" and isinstance(r[2], int) and
                                  any(q[:2] == r[:2] and isinstance(q[2], int) and q[2] < r[2] for q in law))]

    def text(p):
        parts = []
        for i, c in enumerate(p):
            if c == 0:
                continue
            c = " + ".join(f"a{x} * 2^{256*j}" if j else f"a{x}" for j, x in enumerate(c)) if isinstance(c, tuple) else str(c)
            z = "z" if i == 1 else f"z^{i}"
            parts.append(c if i == 0 else z if c == "1" else f"({c}) * {z}")
        return " + ".join(parts) or "0"
    words = ", ".join(f"z / 2^{256*i} % 2^256" if i else "z % 2^256" for i in range(size)) if size > 1 else "z"
    return {"inputs": count, "body": [f"let z = max ? {{ {text(P)} <= {text(M)} }}", f"return ({words})" if size > 1 else "return z"],
            "law": law, "beyond": beyond}


def number(c):
    """A number from the words of the arguments, in the form of the hints."""
    if not isinstance(c, tuple):
        return c
    xs = [["*", ["arg", x], 1 << 256*j] if j else ["arg", x] for j, x in enumerate(c)]
    return ["+", *xs] if len(xs) > 1 else xs[0]


def product(x, y):
    return x*y if isinstance(x, int) and isinstance(y, int) else y if x == 1 else x if y == 1 else ["*", x, y]


def power(x, i):
    return x**i if isinstance(x, int) else x if i == 1 else ["^", x, i]


NEAR = 4        # a guess may exceed the solution by this many bits


def search(gen, p, P, M, E, given, violates, monotone, small=False):
    slopes = [mul(a, lit(i)) for i, a in enumerate(P)][1:]
    for t in (*P, *M, *slopes):
        p.words(t)
    top = 1 << E
    size = p.width(word(("?",), top))
    ceiling, guess = (given, None) if violates else (None, given)
    if ceiling is not None:
        start, factor = p.words(ceiling, size), 1 << (E+1)
    else:
        factor = 2 if guess is None else 2 << NEAR
        if guess is not None:
            # The guess is used only where it violates the constraint.
            x = p.simplify(guess)
            # It must be close too, which keeps the number of steps small.
            near = p.simplify(div(x, lit(1 << NEAR)))
            # Both tests always run. Skipping one would save gas only where the guess is bad,
            # and every branch doubles the paths that the prover follows.
            holds = lambda z: p.truth(compare("le", horner(P, z), horner(M, z)))
            useless = 0
            if p.hi(x) > top:
                # A larger guess is useless whatever the tests say about its low bits.
                useless = p.truth(compare("lt", lit(top), x))
                x = word(p.words(x, size), top)
                near = p.simplify(div(x, lit(1 << NEAR)))
            useless = p.op("or", useless, p.op("or", holds(x), p.op("iszero", holds(near))))
            useless = word((useless,), 1)
            start = p.words(either(gen, p, useless, lambda q: octave(gen, q, P, M, E),
                                   lambda q: x), size)
        else:
            start = p.words(octave(gen, p, P, M, E), size)
    return descend(gen, p, P, M, slopes, start, E, factor, monotone, small)


UNKNOWN = "unknown"     # the number that a constraint speaks about, in annotations


SIGNS = {"add": "+", "sub": "-", "mul": "*", "div": "/", "mod": "%", "pow": "^", "le": "<=", "lt": "<", "eq": "="}


def worded(p, t):
    """A term as the sum of its words."""
    return "("+" + ".join(f"{w}*{1 << 256*i}" if i else str(w) for i, w in enumerate(p.words(t)))+")"


def spelled(p, t, n=None, depth=8):
    """A term as an annotation over names of the program. `n` is the unknown.

    `first(a, b)` offers two spellings: the words of the term, or the same number from its
    parts. The code may keep only one of them.
    """
    if value(t) is not None:
        return str(value(t))
    if t is n:
        return UNKNOWN
    if n is None or not contains(t, n):
        t = p.simplify(t)
        whole = worded(p, t)
        if t.op not in SIGNS or not depth or not all(value(a) is not None or a in p.done for a in t.args):
            return whole
        a, b = (spelled(p, a, n, depth-1) for a in t.args)
        return f"first({whole}, ({a} {SIGNS[t.op]} {b}))"
    xs = [spelled(p, a, n, depth) for a in t.args]
    if t.op == "ite" and t.args[2] is ZERO and t.args[1].op == "sub" and t.args[0] is compare("le", *t.args[1].args[::-1]):
        return f"({xs[1][1:-1]})"       # subtraction of naturals ends at zero anyway
    if t.op == "ite":
        # As a condition a choice between tests, elsewhere a number.
        if t.args[2] is ZERO and boolean(t.args[1]):
            return f"({xs[0]} and {xs[1]})"
        if all(boolean(a) for a in t.args[1:]):
            c, x, y = xs
            truth = lambda a, s: "0 = 0" if a is ONE else "0 = 1" if a is ZERO else s
            x, y = truth(t.args[1], x), truth(t.args[2], y)
            return f"((({c}) and ({x})) or ((not ({c})) and ({y})))"
        return f"ite({', '.join(xs)})"
    if t.op not in SIGNS:
        raise Shape(f"no annotation for {t.op}")
    return f"({xs[0]} {SIGNS[t.op]} {xs[1]})"


def constraint(gen, p, P, M):
    """What a solver solves: the sum of below[i]*z^i is at most the sum of above[i]*z^i.

    `limits` are the sizes of the coefficients. The code computes with as many words as they need, so no round
    is right without them. In a function they follow from what it takes for granted, but not at once."""
    limits = []
    for t in (*P, *M):
        if value(t) is None:
            (low, bits), x = extent(p, t), worded(p, p.simplify(t))
            limits += [f"{low} <= {x}"] if low else []
            limits += [f"{x} < {1 << bits}"] if bits % 256 else []
    # A side without coefficients is the number 0, as in `s * s <= 0`.
    return {"below": "; ".join(spelled(p, t) for t in P) or "0", "above": "; ".join(spelled(p, t) for t in M) or "0",
            **({"limits": "; ".join(dict.fromkeys(limits))} if limits else {})}


def octave(gen, p, P, M, E):
    """The least violating number among 0, 1, 2, 4, ..., 2^E."""
    lo, hi = gen.fresh("lo"), gen.fresh("hi")
    top = 1 << E

    def number(q, e):
        # A shift by 256 or more, or by a wrapped negative number, gives zero.
        return word([q.op("shl", q.op("sub", e, 1+256*i), 1) for i in range(q.width(word(("?",), top)))], top)
    q = Path(gen, p)
    gap = q.op("sub", hi, lo)
    q.out.append(Node("if", (), (q.op("eq", gap, 1),), line=p.line, blocks=([Node("break", (), (hi,))], [Node("yield")])))
    mid = q.op("shr", 1, q.op("add", lo, hi))
    x = number(q, mid)
    flag = q.truth(compare("le", horner(P, x), horner(M, x)))
    move = q.op("mul", flag, q.op("xor", hi, mid))
    q.emit("continue", q.op("xor", lo, q.op("mul", flag, q.op("xor", lo, mid))), q.op("xor", mid, move))
    end = gen.fresh()
    p.out.append(Node("loop", (end,), (0, E+1), {"vars": (lo, hi), "bound": E.bit_length(), "solver": "octave",
                      "measure": f"{hi} - {lo}", "top": E+1, **constraint(gen, p, P, M)}, (q.out,), p.line))
    return number(p, end)


def descend(gen, p, P, M, slopes, start, E, factor, monotone, small=False):
    """Newton steps from a start at most `factor` times the first violating number. With `small` the loop says that its
    number is at most 2^E."""
    k, top = len(P)-1, 1 << E
    xs = tuple(gen.fresh("x") for _ in start)
    x = word(xs, top)
    q = Path(gen, p)
    big, small = horner(P, x), horner(M, x)
    done = compare("le", big, small)
    q.out.append(Node("if", (), (q.truth(done),), line=p.line, blocks=([Node("break", (), xs)], [Node("yield")])))
    q.assume(done, False)
    q.floor(x, 1)
    gap, slope = sub(big, small), sub(horner(slopes, x), at(M, 1))
    q.floor(slope, 1)

    def quotient(r):
        """Long slopes lose low bits, never so many that fewer than 64 remain."""
        bits = r.hi(slope).bit_length()
        if bits <= 256:
            t = div(gap, slope)
            r.cap(t, top)
            return t

        def scaled(r):
            s = lit(1 << (bits-255))
            t = div(div(gap, s), add(div(slope, s), ONE))
            r.cap(t, top)
            return t
        return either(gen, r, compare("lt", slope, lit(1 << max(256, bits-190))), quotient, scaled)
    step = quotient(q)
    ds = q.words(step, len(xs))
    q.emit("continue", *q.difference(xs, [q.op("add", ds[0], q.op("iszero", any_of(q, ds))), *ds[1:]]))
    order = k-1 if monotone else 2*(k-1)
    precision = 1 << 64
    n = rounds(k, order, precision, factor, E+1)
    outs = tuple(gen.fresh() for _ in xs)
    size = {"invariant": f"{xs[0]} <= {top}"} if small and len(xs) == 1 else {}
    p.out.append(Node("loop", outs, tuple(start), {"vars": xs, "bound": n+1, "measure": xs[0], **size, "solver":
                      f"newton degree={k} order={order} precision={precision} ratio={factor} bits={E+1} rounds={n}",
                      **constraint(gen, p, P, M)},
                      (q.out,), p.line))
    return word(outs, top)


def root(gen, p, P, M, ceiling=None):
    """The greatest z with P(z) <= M(z), where P(0) <= M(0) holds. Fails if there is none."""
    P, M = trim(P), trim(M)
    if len(P) <= 1:
        gen.oblige(p, [("need", ZERO)])
        return ZERO
    if len(M) > 2:
        raise Shape("both sides have degree two or more")
    if len(P) == 2:
        gen.oblige(p, [("need", compare("lt", at(M, 1), P[1]))])
        return div(sub(at(M, 0), P[0]), sub(P[1], at(M, 1)))
    return newton(gen, p, P, M, ceiling)


def upper(gen, p, L, R):
    """The greatest solution of L(n) <= R(n)."""
    if len(R) == 2 and len(L) <= 1:
        raise Shape("no greatest solution")
    if len(R) <= 1 or p.leq(at(L, 0), at(R, 0)):
        gen.oblige(p, [("need", compare("le", at(L, 0), at(R, 0)))])
    else:
        raise Shape("zero may violate the constraint")
    return root(gen, p, L, R)


def lower(gen, p, L, R, ceiling=None):
    """The least solution of L(n) <= R(n) with n on the right."""
    zero = compare("le", at(L, 0), at(R, 0))
    if len(R) == 2 and len(L) <= 2:
        gen.oblige(p, [("if", p.simplify(zero), [], [("need", compare("lt", at(L, 1), R[1]))])])
        return ite(p.simplify(zero), ZERO, add(div(sub(L[0], add(R[0], ONE)), sub(R[1], at(L, 1))), ONE))
    if len(L) > 2:
        raise Shape("both sides have degree two or more")

    def search(q):
        # The complement R(z) + 1 <= L(z) is convex and contains zero.
        return add(root(gen, q, [add(R[0], ONE), *R[1:]], L or [ZERO], ceiling), ONE)
    return either(gen, p, zero, lambda q: ZERO, search)


# Bisection

def direction(t, n):
    """1 if t never falls as n grows, -1 if it never rises, 0 if it is constant."""
    if t is n:
        return 1
    if not contains(t, n):
        return 0
    if t.op == "ite":
        ds = {direction(a, n) for a in t.args[1:]} - {0}
        d = direction(t.args[0], n)
        if d == 0 and len(ds) <= 1:
            return ds.pop() if ds else 0
        if t.args[2] is ZERO and ds <= {d}:
            return d
        raise Shape("the test is not monotone")
    if t.op == "pow" and (value(t.args[0]) or 0) > 0:
        return direction(t.args[1], n)
    if t.op in ("read", "eq", "mod", "pow"):
        raise Shape("the test is not monotone")
    a, b = (direction(x, n) for x in t.args)
    if t.op in ("sub", "div"):
        b = -b
    if t.op in ("le", "lt"):
        a = -a
    if a and b and a != b:
        raise Shape("the test is not monotone")
    return a or b


def bisect(gen, p, cs, n):
    """The last n where a falling test holds, or the first where a rising one does."""
    test = ONE
    for c in cs:
        test = ite(test, c, ZERO)
    d = direction(test, n)
    if d == 0:
        raise Shape("the unknown does not matter")
    for e in range(256):
        lo, hi = p.bounds(subst(test, n, lit(1 << e)))
        if (hi == 0) if d < 0 else (lo == 1):
            break
    else:
        raise IRError(f"line {p.line}: the solution has no bound below a word")
    top = 1 << e
    zero = subst(test, n, ZERO)
    for t in subterms(test).values():
        if not contains(t, n) and p.hi(t) < INF:
            p.words(t)

    def search(q):
        a, b = gen.fresh("lo"), gen.fresh("hi")
        r = Path(gen, q)
        r.out.append(Node("if", (), (r.op("eq", r.op("sub", b, a), 1),), line=p.line, blocks=(
            [Node("break", (), (a if d < 0 else b,))], [Node("yield")])))
        mid = r.op("shr", 1, r.op("add", a, b))
        flag = r.truth(subst(test, n, word((mid,), top)))
        if d > 0:
            flag = r.op("iszero", flag)
        move = r.op("mul", flag, r.op("xor", b, mid))
        r.emit("continue", r.op("xor", a, r.op("mul", flag, r.op("xor", a, mid))), r.op("xor", mid, move))
        out = gen.fresh()
        held = spelled(q, test, n)
        q.out.append(Node("loop", (out,), (0, top), {"vars": (a, b), "bound": e, "solver": "bisect", "top": top,
                          "test": held if d < 0 else f"not ({held})", "measure": f"{b} - {a}"}, (r.out,), p.line))
        return word((out,), top)
    if d < 0:
        gen.oblige(p, [("need", zero)])
        return search(p)
    return either(gen, p, zero, lambda q: ZERO, search)


def maximum(p, xs):
    out = xs[0]
    for x in xs[1:]:
        out = ite(compare("le", out, x), x, out)
    return out


def minimum(p, xs):
    out = xs[0]
    for x in xs[1:]:
        out = ite(compare("le", out, x), out, x)
    return out


def choose(gen, p, st, choice, test, ceiling=None):
    n = term("word", (f"?{gen.version()}",), INF)
    inner = st.copy()
    inner.env.append(n)
    t, obls = gen.expr(p, inner, test)
    p.refine(t)
    return solve(gen, p, choice, [*needs(p, obls, n), *conjuncts(p.simplify(t))], n, ceiling)


def needs(p, obls, n):
    out = []
    for o in obls:
        if o[0] == "need":
            out.append(o[1])
        elif contains(o[1], n):
            raise IRError(f"line {p.line}: whether the condition has a value depends on the unknown")
        else:
            for c, os in ((True, o[2]), (False, o[3])):
                out += [ite(o[1], x, ONE) if c else ite(o[1], ONE, x) for x in needs(p, os, n)]
    return out


def solve(gen, p, choice, cs, n, ceiling=None):
    """Pick a solution of all constraints, or fail if there is none.

    A least solution above `ceiling` may also fail: ceiling() evaluates that term.
    """
    mine = []
    for c in cs:
        c = p.simplify(c)
        if contains(c, n):
            mine.append(c)
        else:
            gen.oblige(p, [("need", c)])
    if not mine:
        if choice != "least":
            gen.oblige(p, [("need", ZERO)])
        return ZERO
    try:
        out = exactly(gen, p, choice, mine, n, ceiling)
    except Shape as e:
        try:
            if choice == "only":
                raise Shape("only linear equations have a unique solution here")
            d = direction_of(mine, n)
            if d != (1 if choice == "least" else -1):
                raise Shape("the test is monotone in the wrong direction")
            out = bisect(gen, p, mine, n)
        except Shape as f:
            raise IRError(f"line {p.line}: no solver for this choice: {e}; {f}") from None
    for c in mine:
        p.assume(subst(c, n, out))
    return out


def direction_of(cs, n):
    ds = {direction(c, n) for c in cs}
    if len(ds) != 1:
        raise Shape("the constraints point in different directions")
    return ds.pop()


def least_of(gen, p, down):
    """The greatest number that satisfies all of these constraints L(n) <= R(n).

    One with a factor that can be zero limits it only if the factor is not. If none limits it, there is no such number."""
    sure = lambda l, r: len(l) == 2 and len(r) <= 2 and p.lo(l[1]) > p.hi(at(r, 1))
    split = [len(l) == 2 and len(r) <= 2 and not sure(l, r) for l, r in down]
    always = [x for x, o in zip(down, split) if not o]
    maybe = [x for x, o in zip(down, split) if o]
    if len(down) == 1:
        return upper(gen, p, *down[0])
    for l, r in maybe:
        if len(r) == 2 and not p.leq(l[0], r[0]):
            raise Shape("zero may violate the constraint")
        gen.oblige(p, [("need", compare("le", l[0], at(r, 0)))])

    def limited(q, cap, rest):
        for l, r in rest:
            cap = either(gen, q, compare("lt", at(r, 1), l[1]), lambda a: minimum(a, [quotient(l, r), cap]), lambda a: cap)
        return cap

    def first(q, rest):
        (l, r), *others = rest
        if not others:
            return root(gen, q, l, r)
        return either(gen, q, compare("lt", at(r, 1), l[1]),
                      lambda a: limited(a, quotient(l, r), others), lambda a: first(a, others))

    quotient = lambda l, r: div(sub(at(r, 0), l[0]), sub(l[1], at(r, 1)))
    if always:
        return limited(p, minimum(p, [upper(gen, p, l, r) for l, r in always]), maybe)
    return first(p, maybe)


def exactly(gen, p, choice, cs, n, ceiling=None):
    pairs = polynomials(gen, p, cs, n)
    up, down, both = [], [], []
    for l, r in pairs:
        if len(l) <= 1 and len(r) <= 1:
            gen.oblige(p, [("need", compare("le", at(l, 0), at(r, 0)))])
        elif len(l) <= 1 or len(l) == 2 and (len(r) > 2 or len(r) == 2 and choice == "least"):
            up.append((l, r))
        elif len(r) <= 1 or len(r) == 2 and (len(l) > 2 or len(l) == 2 and choice == "greatest"):
            down.append((l, r))
        else:
            raise Shape("the unknown grows alike on both sides")
    if choice == "greatest":
        if not down:
            raise Shape("no greatest solution")
        out = least_of(gen, p, down)
        rest = up
    else:
        limit = None
        if ceiling and len(up) == 1 and len(up[0][1]) > 2:
            (l, r), = up
            limit = p.simplify(ceiling())
            gen.oblige(p, [("need", compare("le", horner(l, limit), horner(r, limit)))])
        out = maximum(p, [lower(gen, p, l, r, limit) for l, r in up]) if up else ZERO
        if limit is not None:
            out = p.simplify(out)
            p.assume(compare("le", out, limit))
        rest = down
        for l, r in down:
            if len(r) == 2 and not p.leq(at(l, 0), at(r, 0)):
                raise Shape("an interval of solutions that may exclude zero")
        if choice == "only":
            gen.note(p, "the solution must be proved unique")
    out = p.simplify(out)
    if rest:
        p.words(out)
    for l, r in rest:
        gen.oblige(p, [("need", compare("le", horner(l, out), horner(r, out)))])
    return out


# Unknown updates: values that make the invariants hold again

def monomials(t, scale=1, out=None):
    """A sum as integer multiples of terms. Differences have a value here."""
    out = {} if out is None else out
    if t.op in ("add", "sub"):
        monomials(t.args[0], scale, out)
        monomials(t.args[1], scale if t.op == "add" else -scale, out)
    elif t.op == "lit":
        out[ONE] = out.get(ONE, 0)+scale*value(t)
    elif t.op == "mul" and value(t.args[1]) is not None:
        monomials(t.args[0], scale*value(t.args[1]), out)
    else:
        out[t] = out.get(t, 0)+scale
    return {m: c for m, c in out.items() if c} if scale == 1 else out


def minus(a, b):
    """a - b as integer multiples, also where it is negative. `sub` cannot say that: it makes n * (k-1) of n*k - n, and k-1
    has no value for k = 0."""
    out = dict(monomials(a))
    for m, c in monomials(b).items():
        out[m] = out.get(m, 0)-c
    return {m: c for m, c in out.items() if c}


def difference(ms):
    """(P, N) with the sum of the multiples equal to P - N."""
    parts = [ZERO, ZERO]
    for m, c in ms.items():
        side = int(c < 0)
        parts[side] = add(parts[side], mul(m, lit(abs(c))))
    return parts


def tables_of(e):
    if not isinstance(e, list):
        return set()
    out = {e[1]} if e and e[0] == "read" else set()
    for x in e:
        out |= tables_of(x)
    return out


class After:
    """Expressions in the state after the updates."""
    def __init__(self, gen, p, st, symbols):
        self.gen, self.p, self.st, self.symbols = gen, p, st, symbols

    def read(self, table, keys):
        p, cur = self.p, self.gen.current(self.p, self.st, table, keys)
        for u in self.st.updates:
            if u.table != table or self.gen.apart(p, u.keys, keys):
                continue
            same = ONE
            for a, b in zip(u.keys, keys):
                same = ite(same, p.simplify(compare("eq", a, b)), ZERO)
            if u.cond is not None:
                same = ite(same, u.cond, ZERO)
            new = self.symbols[id(u)] if u.kind == "solve" else self.gen.changed(p, cur, u)
            cur = ite(same, new, cur)
        return cur

    def expr(self, e, env=()):
        """The value and the conditions under which it exists."""
        if isinstance(e, int):
            return lit(e), []
        op = e[0]
        if op == "var":
            return env[e[1]], []
        if op == "read":
            ks = [self.expr(k, env) for k in e[2]]
            return self.read(e[1], tuple(k for k, _ in ks)), [o for _, os in ks for o in os]
        if op == "ctx":
            return ZERO, []         # invariants never depend on the caller
        xs = [self.expr(x, env) for x in e[1:]]
        flat = [o for _, os in xs for o in os]
        (a, *rest) = [t for t, _ in xs]
        if op == "ite":
            guarded = [("if", a, xs[1][1], xs[2][1])] if xs[1][1] or xs[2][1] else []
            return ite(a, *rest), xs[0][1]+guarded
        b, = rest
        if op == "sub":
            return sub(a, b), flat+[("need", compare("le", b, a))]
        if op == "div":
            return div(a, b), flat+[("need", compare("lt", ZERO, b))]
        if op in ("eq", "lt", "le"):
            return compare(op, a, b), flat
        if op == "pow" and value(b) is not None:
            out = ONE
            for _ in range(value(b)):
                out = mul(out, a)
            return out, flat
        if op in ("add", "mul"):
            return {"add": add, "mul": mul}[op](a, b), flat
        raise IRError(f"line {self.p.line}: {op} in an invariant about an unknown value")


def plain(e):
    """The table of a summand that is one entry, as in `sum a in address { units(p, a) }`, or None."""
    return e[1] if isinstance(e, list) and e[0] == "read" and all(isinstance(k, list) and k[0] == "var" for k in e[2]) else None


def named(pattern, keys, n):
    """What the first `n` variables of a rule are at a place. None for those that the reading does not have as a key."""
    env = [None]*n
    for k, x in zip(pattern, keys):
        if isinstance(k, list) and k[0] == "var" and k[1] < n:
            env[k[1]] = x
    return env


def alike(p, xs, ys):
    """That two lists of keys are equal. A key that one of them does not name fits any."""
    same = ONE
    for a, b in zip(xs, ys):
        if a is not None and b is not None:
            same = ite(same, p.simplify(compare("eq", a, b)), ZERO)
    return same


def shifts(gen, p, st, after, total, env, table, belongs):
    """The change of a total less the known changes of the entries of the table, each as far as it belongs to the sum."""
    from .stock import State
    ms = {}
    for sign, t in ((1, after.expr(total, env)[0]), (-1, gen.expr(p, State(list(env), base=st.base), total)[0])):
        for m, c in monomials(t).items():
            ms[m] = ms.get(m, 0)+sign*c
    for u in st.updates:
        if u.table != table or u.kind == "solve" or (when := belongs(u)) is ZERO:
            continue
        when = when if u.cond is None else ite(when, u.cond, ZERO)
        only = lambda t: t if when is ONE else ite(when, t, ZERO)
        before = only(gen.current(p, st, table, u.keys)) if u.kind == "set" else ZERO
        for m, c in minus(only(u.amount), before).items():
            ms[m] = ms.get(m, 0)+(c if u.kind == "sub" else -c)
    return {m: c for m, c in ms.items() if c}


def balances(gen, p, st, after, rule):
    """What a sum over a part of the records asks of the updates, at all outer keys that they name: the conditions under which
    both sides exist, and multiples that have to add up to zero, as the change of the total less that of the summands."""
    from .stock import State
    _, outer, types, part, total = rule
    n, size = len(outer), len(outer)+len(types)
    changed = [named(k, u.keys, size) for u in st.updates for k in gen.patterns(part, u.table)]
    changed = [env for env in changed if None not in env[n:]]
    places = []
    for env in [*changed, *(named(k, u.keys, n) for u in st.updates for k in gen.patterns(total, u.table))]:
        if None not in env[:n] and env[:n] not in places:
            places.append(env[:n])
    for ks in places:
        obls = after.expr(total, ks)[1]
        if table := plain(part):
            yield obls, shifts(gen, p, st, after, total, ks, table, lambda u: alike(p, named(part[2], u.keys, n), ks))
            continue
        rows, ms = [], {}
        for env in changed:
            if alike(p, env[:n], ks) is not ZERO and env[n:] not in rows:
                rows.append(env[n:])
        parts = [(1, after.expr(total, ks)[0]), (-1, gen.expr(p, State(list(ks), base=st.base), total)[0])]
        for i, x in enumerate(rows):
            new, more = after.expr(part, [*ks, *x])
            obls = obls+more
            for sign, t in ((-1, new), (1, gen.expr(p, State([*ks, *x], base=st.base), part)[0])):
                for y in rows[:i]:      # a record that has two names counts once
                    if (same := alike(p, x, y)) is not ZERO:
                        t = ite(same, ZERO, subst(t, same, ZERO))
                parts.append((sign, p.simplify(t)))
        for sign, t in parts:
            for m, c in monomials(t).items():
                ms[m] = ms.get(m, 0)+sign*c
        yield obls, {m: c for m, c in ms.items() if c}


def complete(gen, p, st):
    """Replace every unknown update by a known one."""
    from .stock import State, Update
    line = f"line {p.line}"
    unknown = [u for u in st.updates if u.kind == "solve"]
    if any(u.cond is not None for u in unknown):
        raise IRError(f"{line}: an unknown value inside a branch")
    # `x += n` beside `x = ?` changes nothing by itself. The new value only has to be n at least.
    credits, places = {}, {(u.table, u.keys): u for u in unknown}
    for v in st.updates:
        if v.kind == "add" and (u := places.get((v.table, v.keys))):
            credits[id(u)] = add(credits.get(id(u), ZERO), v.amount if v.cond is None else ite(v.cond, v.amount, ZERO))
    st.updates = [v for v in st.updates if v.kind != "add" or (v.table, v.keys) not in places]
    symbols = {id(u): term("word", (f"?{gen.version()}",), INF) for u in unknown}
    after = After(gen, p, st, symbols)
    rules = [i["rule"] for i in gen.spec["invariants"]]
    names = {u.table for u in unknown}
    constraints, sums, parts, everywhere = [], [], [], []
    # A condition without the unknown determines nothing. It has to hold anyway, see kept.py.
    for rule in rules:
        if rule[0] == "sum":
            if rule[1] in names or tables_of(rule[2]) & names:
                sums.append(rule)
            continue
        if rule[0] == "adds":
            if tables_of(rule[3:]) & names:
                parts.append(rule)
            continue
        if not tables_of(rule[1:]) & names:
            continue
        if rule[0] == "holds":
            for c in gen.conjuncts(rule[1]):
                if tables_of(c) & names:
                    constraints.append(equation(gen, p, after, c, ()))
        elif rule[0] == "every":
            for u in unknown:
                for pattern in gen.patterns(rule[2], u.table):
                    env = [None]*len(rule[1])
                    for k, x in zip(pattern, u.keys):
                        if isinstance(k, list) and k[0] == "var":
                            env[k[1]] = x
                    if None in env:
                        everywhere.append(u)
                        continue
                    constraints += [equation(gen, p, after, c, env) for c in gen.conjuncts(rule[2]) if tables_of(c) & names]
        elif rule[0] == "grows" and not gen.first:
            (n1, o1), (d1, o2) = (after.expr(e) for e in rule[1:])
            old = State([], base=st.base)
            (n0, _), (d0, _) = (gen.expr(p, old, e) for e in rule[1:])
            constraints.append((o1+o2, compare("le", mul(n0, d1), mul(n1, d0)), None))
    changes = {}
    for rule in sums:
        table, total = rule[1:]
        mine = [u for u in unknown if u.table == table]
        if len(mine) > 1:
            raise IRError(f"{line}: two unknown values in one sum")
        ms = shifts(gen, p, st, after, total, (), table, lambda u: ONE)
        if mine:
            changes[id(mine[0])] = ms       # the change of the unknown place
        else:
            constraints.append(([], None, ms))
    for rule in parts:
        _, outer, _, part, total = rule
        mine = [u for u in unknown if u.table == plain(part)]
        if not mine:
            constraints += [(obls, None, ms) for obls, ms in balances(gen, p, st, after, rule)]
        for u in mine:
            belongs = lambda v: alike(p, named(part[2], v.keys, len(outer)), ks)
            ks = named(part[2], u.keys, len(outer))
            if any(v is not u and belongs(v) is not ZERO for v in mine):
                raise IRError(f"{line}: two unknown values in one sum")
            ms = shifts(gen, p, st, after, total, ks, u.table, belongs)
            if id(u) in changes:        # the entry counts in two sums, and both change by the same amount
                both = dict(ms)
                for m, c in changes[id(u)].items():
                    both[m] = both.get(m, 0)-c
                constraints.append(([], None, {m: c for m, c in both.items() if c}))
            else:
                changes[id(u)] = ms
    # A rule about every place cannot be tested. If equations leave one value only, the proof has to show that it keeps the rule.
    if everywhere:
        fixed, found = set(), True
        while found:
            alone = lambda ms, n: all(x in fixed for x in symbols.values() if x is not n and any(contains(m, x) for m in ms))
            found = {n for u in unknown if (n := symbols[id(u)]) not in fixed and (
                alone(changes[id(u)], n) if id(u) in changes else any(
                    ms and abs(ms.get(n, 0)) == 1 and not any(contains(m, n) for m in ms if m is not n) and alone(ms, n)
                    for _, _, ms in constraints))}
            fixed |= found
        if any(symbols[id(u)] not in fixed for u in everywhere):
            raise IRError(f"{line}: a rule relates the unknown value to every place")
    # A place that a sum decides still has to satisfy the other rules.
    known = {}
    for u in unknown:
        if id(u) in changes and any(c is not None and contains(c, symbols[id(u)]) for _, c, _ in constraints):
            pos, neg = difference(changes[id(u)])
            if any(v.table == u.table and v is not u and not gen.apart(p, u.keys, v.keys) for v in st.updates):
                raise IRError(f"{line}: a rule limits a balancing value that other updates may change")
            known[symbols[id(u)]] = sub(add(gen.current(p, st, u.table, u.keys), pos), neg)
    constraints += [([], compare("le", credits[id(u)], symbols[id(u)]), None) for u in unknown if id(u) in credits and id(u) not in changes]
    values = settle(gen, p, [u for u in unknown if id(u) not in changes], symbols, constraints, known)
    out = []
    for u in st.updates:
        if u.kind != "solve":
            out.append(u)
        elif id(u) in changes:
            pos, neg = (p.simplify(replace_all(x, values)) for x in difference(changes[id(u)]))
            if neg is ZERO:
                out.append(Update(u.table, u.keys, "add", pos))
            elif pos is ZERO:
                # A debit, so other updates may hit the same place.
                out.append(Update(u.table, u.keys, "sub", neg))
            elif any(v.table == u.table and v is not u and not gen.apart(p, u.keys, v.keys) for v in st.updates):
                raise IRError(f"{line}: the balancing amount may be negative at a place with other updates")
            else:
                cur = gen.current(p, st, u.table, u.keys)
                gen.oblige(p, [("need", compare("le", neg, add(cur, pos)))])
                out.append(Update(u.table, u.keys, "set", sub(add(cur, pos), neg)))
        else:
            if any(v.table == u.table and v is not u and not gen.apart(p, u.keys, v.keys) for v in st.updates):
                raise IRError(f"{line}: an unknown value at a place with other updates")
            out.append(Update(u.table, u.keys, "set", values[symbols[id(u)]]))
    for u, new in zip(st.updates, out):
        if id(u) in credits and id(u) in changes:
            x = gen.changed(p, gen.current(p, st, u.table, u.keys), new)
            gen.oblige(p, [("need", compare("le", credits[id(u)], x))])
    st.updates = out
    kept.duties(gen, p, st, names)


def equation(gen, p, after, c, env):
    """(conditions, comparison, multiples that sum to zero or None)."""
    from .stock import State
    t, obls = after.expr(c, env)
    ms = None
    if isinstance(c, list) and c[0] == "eq" and t.op == "eq":
        ms = minus(*t.args)
        if not gen.first:
            # The same equation held before, which usually cancels most of it.
            old, _ = gen.expr(p, State(list(env), base=after.st.base), c[1])
            other, _ = gen.expr(p, State(list(env), base=after.st.base), c[2])
            both = dict(ms)
            for m, k in minus(other, old).items():
                both[m] = both.get(m, 0)+k
            both = {m: k for m, k in both.items() if k}
            if len(both) <= len(ms):
                ms = both
    return obls, t, ms


def replace_all(t, values):
    for n, x in values.items():
        t = subst(t, n, x)
    return t


def settle(gen, p, unknown, symbols, constraints, known):
    """Solve for the unknown places one after another."""
    values, left = {}, {symbols[id(u)]: u for u in unknown}
    later = []

    def free(t):
        return {n for n in left if contains(t, n)}

    def replace_in(cs, n, x):
        return [([walk(o, n, x) for o in obls], None if c is None else subst(c, n, x),
                 None if ms is None else swap(ms, n, x)) for obls, c, ms in cs]

    def walk(o, n, x):
        if o[0] == "need":
            return "need", subst(o[1], n, x)
        return "if", subst(o[1], n, x), [walk(y, n, x) for y in o[2]], [walk(y, n, x) for y in o[3]]

    def swap(ms, n, x):
        out = {}
        for m, c in ms.items():
            for k, d in monomials(subst(m, n, x)).items():
                out[k] = out.get(k, 0)+c*d
        return {m: c for m, c in out.items() if c}

    def isolate(only):
        for i, (_, _, ms) in enumerate(constraints):
            if ms is None:
                continue
            for n in left:
                if abs(ms.get(n, 0)) == 1:
                    rest = {m: -c*ms[n] for m, c in ms.items() if m is not n}
                    if any(contains(m, n) for m in rest) or only and any(free(m) for m in rest):
                        continue
                    return i, n, difference(rest)
        return None

    for n, x in known.items():
        constraints = replace_in(constraints, n, x)
    while left:
        found = isolate(True) or isolate(False)
        if found:
            i, n, (pos, neg) = found
            obls, _, _ = constraints.pop(i)
            x = sub(pos, neg)
            if free(x):
                later.append((n, x))
                del left[n]
                need = [("need", compare("le", neg, pos))] if neg is not ZERO else []
                constraints = replace_in(constraints, n, x)+[(obls+need, ONE, None)]
                constraints = replace_in(constraints, n, x)
                continue
            if neg is not ZERO:
                gen.oblige(p, [("need", compare("le", neg, pos))])
            x = p.simplify(x)
        else:
            ready = []
            for n, u in left.items():
                own = [c for c in constraints if mentions(c, n) and all(m is n or not mentions(c, m) for m in left)]
                if own:
                    ready.append((len(own), n, u, own))
            if not ready:
                raise IRError(f"line {p.line}: the invariants do not determine an unknown value step by step")
            _, n, u, own = max(ready, key=lambda r: r[0])
            constraints = [c for c in constraints if c not in own]
            cs = []
            for obls, c, ms in own:
                cs += needs(p, obls, n)
                if c is None:
                    pos, neg = difference(ms)
                    c = compare("eq", pos, neg)
                cs += conjuncts(c)
            x = solve(gen, p, u.amount, cs, n)
        values[n] = x
        del left[n]
        p.words(x) if p.hi(x) < INF else None
        constraints = replace_in(constraints, n, x)
    for n, x in reversed(later):
        values[n] = p.simplify(replace_all(x, values))
    # What is left relates solved values: without it there is no solution.
    for obls, c, ms in constraints:
        gen.oblige(p, [replace_need(o, values) for o in obls])
        if c is None:
            c = compare("eq", *difference(ms))
        for x in conjuncts(p.simplify(replace_all(c, values))):
            gen.oblige(p, [("need", x)])
    return values


def replace_need(o, values):
    if o[0] == "need":
        return "need", replace_all(o[1], values)
    return "if", replace_all(o[1], values), [replace_need(x, values) for x in o[2]], [replace_need(x, values) for x in o[3]]


def mentions(c, n):
    obls, t, ms = c

    def inside(o):
        return contains(o[1], n) or o[0] == "if" and any(inside(x) for x in [*o[2], *o[3]])
    return t is not None and contains(t, n) or ms is not None and any(contains(m, n) for m in ms) or any(map(inside, obls))
