"""The greatest z with P(z) <= M(z), by one square root, or by cheap rounds, two exact tests and a slow way for the rest.

A square root of a word takes seven steps and no loop (Hence/Core/Math/Root.lean), and an equation of degree two takes one
such root (Hence/Core/Math/Quadratic.lean). For other degrees rounds in plain 256-bit arithmetic only guess. They may
overflow, divide by zero or stop too early, and nothing depends on them. Two exact tests decide whether the guess or a
neighbour is the solution. If not, or if a number is too large for these tests, the same test is bisected, or solved by
exact Newton rounds in long numbers if these are clearly cheaper. So a bad guess costs gas and never a result, and the
number of rounds has a limit in every case.

Both sides usually share a large factor F, such as the product of the balances:

    free(z) + F*inner(z) <= F*other(z) + rest

The test compares inner(z) with other(z) first and multiplies only the difference by F. So the parts fit one word,
where the expanded coefficients need two or three. The function gets the atoms, for example the balances, and not the
coefficients. That makes the calls short, and calls with different sources of the same numbers share one function.
"""
import re
from copy import copy
from math import gcd, isqrt

from .ir import IRError, Node
from .nat import ONE, ZERO, Path, add, compare, div, factors, ite, lit, mul, power, plainly, sub, subterms, value, word

WORTH = 1.3         # so many times the work of exact Newton rounds a bisection may take
JUMPS = 8           # of a loop or a call, in units of `work`
ROUNDS = 15         # of the guess. The counter is part of the test that ends them
WORDS = {"last", "first", "ite", "and", "or", "not", "unknown"}     # of a statement, all others are names of numbers
SIZES = range(128, 95, -1)      # bits of a number for which the two tests may be specialized


def product(n, ts):
    out = ONE
    for t in ts:
        out = mul(out, t)
    return mul(out, lit(n))


def meet(a, b):
    """The common part of two products."""
    (m, xs), (n, ys) = a, b
    rest, out = list(ys), []
    for x in xs:
        if x in rest:
            rest.remove(x)
            out.append(x)
    return gcd(m, n), out


def without(a, f):
    """A product divided by a part of it, or None."""
    (m, xs), (n, ys) = a, f
    rest = list(xs)
    for y in ys:
        if y not in rest:
            return None
        rest.remove(y)
    return None if m % n else product(m//n, rest)


def shared_factor(p, sides):
    """The largest product that divides most of the coefficients."""
    parts = [factors(a) for side in sides for a in side if value(a) is None]
    best, most = (1, []), (1, 0)
    for i, a in enumerate(parts):
        for b in parts[i+1:]:
            f = meet(a, b)
            if not f[1]:
                continue
            score = sum(without(c, f) is not None for c in parts), p.hi(product(*f)).bit_length()
            if score > most:
                best, most = f, score
    return best


# Sums of products over atoms: ((c, factors), ...) with literals c of both signs. A factor is an atom, which is a term
# or later its index, or such a sum again.

class Atoms:
    """The numbers that the coefficients are made of."""
    def __init__(self, base):
        self.all = list(dict.fromkeys(base))

    def built(self, t):
        """Is a sum made of known atoms alone?"""
        if t in self.all or t.op == "lit":
            return True
        return t.op == "add" and all(map(self.built, t.args)) or t.op == "mul" and all(map(self.built, factors(t)[1]))

    def compound(self, t):
        """A sum that is a factor of something else counts as one number, unless its parts are atoms anyway."""
        if t in self.all or t.op not in ("add", "sub", "mul"):
            return
        xs = factors(t)[1] if t.op == "mul" else t.args
        for x in xs:
            if t.op == "mul" and len(xs) > 1 and x.op == "add" and not self.built(x):
                if x not in self.all:
                    self.all.append(x)
            else:
                self.compound(x)

    def find(self, t):
        if t in self.all or t.op == "lit":
            return
        if t.op == "add" or t.op == "sub" and value(t.args[1]) is not None:
            for a in t.args:
                self.find(a)
        elif t.op == "mul":
            for x in factors(t)[1]:
                self.find(x)
        else:
            self.all.append(t)

    def sum(self, t):
        if t in self.all:
            return ((1, (t,)),)
        if t.op == "lit":
            return ((value(t), ()),) if value(t) else ()
        if t.op == "add":
            return gathered([*self.sum(t.args[0]), *self.sum(t.args[1])])
        if t.op == "sub":
            return gathered([*self.sum(t.args[0]), *((-c, f) for c, f in self.sum(t.args[1]))])
        n, xs = factors(t)
        if len(xs) == 1:
            return gathered([(n*c, f) for c, f in self.sum(xs[0])])
        return ((n, tuple(x if x in self.all else self.sum(x) for x in xs)),)


def gathered(rows):
    out = {}
    for c, f in rows:
        out[f] = out.get(f, 0)+c
    return tuple((c, f) for f, c in out.items() if c)


def every(s):
    """All products in a sum and in its parts."""
    for c, f in s:
        yield c, f
        for x in f:
            if isinstance(x, tuple):
                yield from every(x)


def rescaled(s, a, n):
    """The sum over n*a instead of a."""
    out = []
    for c, f in s:
        k = f.count(a)
        out.append((c//n**k if c >= 0 else -(-c//n**k), tuple(rescaled(x, a, n) if isinstance(x, tuple) else x for x in f)))
    return tuple(out)


def indexed(s, at):
    rows = [(c, tuple(sorted((indexed(x, at) if isinstance(x, tuple) else at[x] for x in f), key=repr))) for c, f in s]
    return tuple(sorted(rows, key=lambda r: (repr(r[1]), r[0])))


class Form:
    """A constraint over atoms. `parts` are inner, free, other, rest: lists of sums, one for each power of z."""
    def __init__(self, p, P, M, start):
        P, M = ([p.simplify(a) for a in side] for side in (P, M))
        n, xs = f = shared_factor(p, (P, M))
        parts = []
        for side in (P, M):
            inner, free = [], []
            for a in side:
                x = without(factors(a), f) if xs and value(a) is None else None
                inner.append(ZERO if x is None else x)
                free.append(a if x is None else ZERO)
            parts += [inner, free]
        atoms = Atoms(xs)
        for look in (atoms.compound, atoms.find):
            for side in parts:
                for a in side:
                    look(a)
        sums = [[atoms.sum(a) for a in side] for side in parts]
        # A start that is made of the atoms is computed inside.
        self.own = start is not None and not atoms.built(start)
        begin = ((1, (start,)),) if self.own else atoms.sum(start) if start is not None else ()
        if self.own and start not in atoms.all:
            atoms.all.append(start)
        # An atom that only occurs with a constant takes it along, so that 10^12*x becomes one number.
        scale = {}
        for a in atoms.all:
            rows = [(c, g.count(a)) for s in [begin, *(s for side in sums for s in side)] for c, g in every(s) if a in g]
            m = 0
            for c, k in rows:
                m = gcd(m, c) if k == 1 else gcd(m, 1)
            if m > 1 and p.hi(a)*m >> 256 == 0 and n % m**xs.count(a) == 0:
                scale[a] = m
                n //= m**xs.count(a)
                begin = rescaled(begin, a, m)
                sums = [[rescaled(s, a, m) for s in side] for side in sums]
        at = {a: i for i, a in enumerate(atoms.all)}
        self.atoms = [mul(a, lit(scale.get(a, 1))) for a in atoms.all]
        self.shape = (n, tuple(at[x] for x in xs)), tuple(tuple(indexed(s, at) for s in side) for side in sums), indexed(begin, at)


def built(s, known):
    """The term of a sum over the given atoms."""
    def one(f):
        out = ONE
        for x in f:
            out = mul(out, built(x, known) if isinstance(x, tuple) else known[x])
        return out
    plus = minus = ZERO
    for c, f in s:
        t = one(f)
        if c > 0:
            plus = add(plus, mul(t, lit(c)))
        else:
            minus = add(minus, mul(t, lit(-c)))
    return sub(plus, minus) if minus is not ZERO else plus


def at(a, i):
    return a[i] if i < len(a) else ZERO


def horner(cs, x):
    out = ZERO
    for a in reversed(cs):
        out = add(mul(out, x), a)
    return out


def powers(cs, x):
    """The sum of c*x^i. A square of a square needs one long product, x*x*x*x needs two."""
    out = ZERO
    for i, a in reversed(list(enumerate(cs))):
        if a is not ZERO:
            out = add(out, mul(power(x, i), a))
    return out


def top(cs):
    return max((i for i, a in enumerate(cs) if a is not ZERO), default=-1)


def grouped(p, first, then):
    """A product of as few words as possible. The factors in `then` do not change from one test to the next."""
    groups = []
    for side in (first, then):
        for x in sorted(side, key=lambda x: -p.hi(x)):
            for g in groups:
                if g[0]*p.hi(x) >> 256 == 0:
                    break
            else:
                g = [1, []]
                groups.append(g)
            g[0] *= p.hi(x)
            g[1].append(x)
    out = ONE
    for n, xs in groups:
        t = product(1, xs)
        # As one number, else its literal would move to the end of the whole product.
        out = mul(out, word((p.one(t),), n) if p.width(t) == 1 and len(xs) > 1 else t)
    return out


def positive(a, b):
    """a - b, and zero where b is larger."""
    return ite(compare("le", b, a), sub(a, b), ZERO)


class Constraint:
    """The test of a form for given atoms."""
    def __init__(self, shape, known):
        (n, xs), sums, _ = shape
        self.divisors = [*(known[x] for x in xs), *([lit(n)] if n > 1 else [])]
        self.inner, self.free, self.other, self.rest = ([built(s, known) for s in side] for side in sums)

    def usable(self):
        return not self.divisors or top(self.rest) < 0 or top(self.free) <= 0 and top(self.rest) == 0

    def holds(self, p, z):
        """The test at z as a condition. It is false for every number after the first where it is false."""
        inner, free, other, rest = self.inner, self.free, self.other, self.rest
        if not self.divisors:
            return compare("le", powers(free, z), powers(rest, z))
        if top(rest) < 0:
            # free + F*inner <= F*other. If other < inner nothing holds.
            a, b = horner(inner, z), horner(other, z)
            left, right = powers([ZERO if free[0] is ONE else free[0], *free[1:]], z), grouped(p, [sub(b, a)], self.divisors)
            rel = "lt" if free[0] is ONE else "le"
            return ite(compare(rel, a, b), compare(rel, left, right), ZERO)
        # P(0) <= M(0) holds, so only a surplus of the inner part matters.
        low = min((i for cs in (inner, other) for i, a in enumerate(cs) if a is not ZERO), default=0)
        less = positive(horner(inner[low:], z), horner(other[low:], z))
        less = word((p.one(less),), p.hi(less)) if p.width(less) == 1 else less
        n, xs = factors(rest[0])
        surplus = grouped(p, [less, *[z]*low], self.divisors)
        limit = grouped(p, [], [*xs, *([lit(n)] if n > 1 else [])])
        if at(free, 0) is ONE:
            return compare("lt", surplus, limit)
        return compare("le", add(surplus, at(free, 0)), limit)


def truth(p, c):
    """Both parts of a test are nearly always needed, so there is no branch."""
    c = p.simplify(c)
    if c.op == "ite" and c.args[2] is ZERO:
        return p.op("and", p.truth(c.args[0]), p.truth(c.args[1]))
    return p.truth(c)


def packed(p, xs, n):
    """Divisors in at most n groups of about the same size, the largest first."""
    groups = [[0, []] for _ in range(n)]
    for x in sorted(xs, key=lambda x: -p.hi(x).bit_length()):
        g = min(groups, key=lambda g: g[0])
        g[0] += p.hi(x).bit_length()
        g[1].append(x)
    groups = sorted((g for g in groups if g[1]), key=lambda g: -g[0])
    out = []
    for _, ts in groups:
        x = p.one(ts[0])
        for t in ts[1:]:
            x = p.op("mul", x, p.one(t))
        out.append(x)
    return out


def chain(q, ns, ds):
    """A product over a product, by turns so that every step fits a word if the operands are alike."""
    x, *rest = ns
    ds = list(ds)
    for n in rest:
        x = q.op("mul", x, n)
        if ds:
            x = q.op("div", x, ds.pop(0))
    for d in ds:
        x = q.op("div", x, d)
    return x


def scaled(q, k, x):
    return 0 if k == 0 else q.op("mul", x, k)


def total(q, xs):
    out = 0
    for x in xs:
        out = q.op("add", out, x)
    return out


def near(p, k, t):
    """A power of two that is at least the k-th root of t and at most a few times larger."""
    x, bits = p.one(t), 0
    for i in (7, 6, 5, 4, 3, 2):
        big = p.op("lt", (1 << (1 << i))-1, p.op("shr", bits, x))
        bits = p.op("or", bits, p.op("shl", i, big))
    return p.op("shl", p.op("div", p.op("add", bits, 4+k-1), k), 1)


def bound(p, s):
    """A start from above if nothing better is known. With a*z + ... <= b the solution is at most b/a, and it is at most the
    root of b if the highest power has no factor."""
    side, const = (s.inner, s.other) if s.divisors else (s.free, s.rest)
    x = None
    if at(side, 1) is not ZERO:
        # One more in the divisor does not matter, and (n-1)*z <= n*b has the best start with it.
        x = p.op("div", p.one(at(const, 0)), p.one(add(side[1], ONE)))
    if not s.divisors:
        y = near(p, len(s.free)-1, at(const, 0))
        x = y if x is None else p.op("xor", x, p.op("mul", p.op("lt", y, x), p.op("xor", x, y)))
    return x


def guess(gen, p, s, start, E):
    """Newton rounds in single words from any start."""
    inner, free, other, rest = s.inner, s.free, s.other, s.rest
    lead = [i for i in range(1, len(free)) if free[i] is not ZERO]
    if s.divisors:
        parts = {i: p.one(a) for i, a in enumerate(inner) if i and a is not ZERO}
        slope, const = p.one(at(other, 1)), p.one(at(other, 0))
    else:
        parts, slope, const = {i: p.one(free[i]) for i in lead}, p.one(at(rest, 1)), p.one(at(rest, 0))
    long, extra = {}, 0
    if s.divisors:
        for i in lead:
            c = [] if free[i] is ONE else [p.one(free[i])]
            long[i] = c, packed(p, s.divisors, max(1, i-1+len(c)))
        if at(rest, 0) is not ZERO:
            m, ys = factors(rest[0])
            ns = [p.one(y) for y in [*ys, *([lit(m)] if m > 1 else [])]]
            # Bits behind the point, since the later factors enlarge the errors of the first divisions.
            fine = max(0, min(24, 254-sum(p.hi(y).bit_length() for y in ys[:2])))
            const = p.op("add", const, p.op("shr", fine, chain(p, [p.op("shl", fine, ns[0]), *ns[1:]], packed(p, s.divisors, max(1, len(ns)-1)))))
    if long:
        # Every division loses less than one, which counts where only the highest power bends the curve. So all
        # numbers get as many bits behind the point as there is room for.
        extra = max(0, min(32, 253-E-max(p.hi(a).bit_length()+i*E for side in (inner, other) for i, a in enumerate(side) if i < 2)))
        const = p.op("shl", extra, const)
    x, left = gen.fresh("x"), gen.fresh("n")
    q = Path(gen, p)

    def times(c, i, x0=None):
        for j in range(i):
            c = q.op("mul", c, x if j or x0 is None else x0)
        return c
    if long:
        # Multiplied by z, so that a small quotient z^i/F keeps its digits.
        fine = q.op("shl", extra, x)
        rows = {i: times(c, i, fine) for i, c in parts.items()}
        for i, (c, ds) in long.items():
            rows[i] = q.op("add", rows.get(i, 0), chain(q, [fine]+[x]*(i-1)+c, ds))
        num = q.op("mul", total(q, [*(scaled(q, i-1, y) for i, y in rows.items()), const]), x)
        den = q.op("sub", total(q, [scaled(q, i, y) for i, y in rows.items()]), q.op("mul", slope, fine))
    else:
        rows = {i: times(c, i-1) for i, c in parts.items()}
        num = total(q, [const, *(scaled(q, i-1, q.op("mul", y, x)) for i, y in rows.items() if i > 1)])
        den = q.op("sub", total(q, [scaled(q, i, y) for i, y in rows.items()]), slope)
    y = q.op("div", num, den)
    d = q.op("sub", x, y)
    # The next round moves by about d^2*(k-1)/2y, so none is needed once that is small. The result is the number at the head of
    # the loop, so that a proof can forget where it comes from.
    more = q.op("gt", q.op("shl", 3, q.op("mul", d, d)), y)
    q.emit("continue", y, q.op("mul", more, q.op("sub", left, 1)))
    end = Node("if", (), (Path.op(q0 := Path(gen, p), "iszero", left),), line=p.line, blocks=([Node("break", (), (x,))], [Node("yield")]))
    out = gen.fresh()
    p.out.append(Node("loop", (out,), (start, ROUNDS), {"vars": (x, left), "bound": ROUNDS+1, "measure": left},
                      ([*q0.out, end, *q.out],), p.line))
    return out


def work(nodes):
    """A measure for the gas of straight code."""
    return sum({"mulhi": 8, "div": 2}.get(n.op, 1)+sum(map(work, n.blocks)) for n in nodes)


def weights(shape):
    """How much longer an atom may be than the unknown. In z*z <= a it has twice the bits, in z*z <= a*b as many."""
    _, sums, _ = shape
    out, k = {}, max((i for side in sums for i, s in enumerate(side) if s), default=1)
    for _, f in every(at(sums[3], 0) if sums[3] else ()):
        for x in f:
            if not isinstance(x, tuple):
                out[x] = max(1, k/len(f))
    return out


def shorter(shape, facts, E):
    """The bits of each atom and of the unknown for which the test is cheap. The larger, the better."""
    ws, best = weights(shape), None
    for size in SIZES:
        bits = [min(b, int(size*ws.get(i, 1))) for i, (_, b) in enumerate(facts)]
        e = min(E, size)
        q = Path(Counter())
        c = Constraint(shape, [word((f"a{i}",), (1 << b)-1) for i, b in enumerate(bits)])
        truth(q, c.holds(q, word(("z",), (1 << e)-1)))
        cost = work(q.out)
        if best is None or cost < best[0]:
            best = cost, bits, e
    return best[1:]


class Counter:
    """Names for a trial."""
    count = 0

    def fresh(self, base="v"):
        self.count += 1
        return f"{base}{self.count}"


def search(gen, p, c, E):
    """Bisection of the test. It holds at the lower end and fails at the upper one, and it ends where these are neighbours."""
    from .solve import spelled
    n = word(("?",), 1 << 4096)
    lo, hi = gen.fresh("lo"), gen.fresh("hi")
    r = Path(gen, p)
    r.out.append(Node("if", (), (r.op("eq", r.op("sub", hi, lo), 1),), line=p.line, blocks=(
        [Node("break", (), (lo,))], [Node("yield")])))
    mid = r.op("shr", 1, r.op("add", lo, hi))
    flag = truth(r, c.holds(r, word((mid,), (1 << E)-1)))
    move = r.op("mul", flag, r.op("xor", hi, mid))
    r.emit("continue", r.op("xor", lo, r.op("mul", flag, r.op("xor", lo, mid))), r.op("xor", mid, move))
    out = gen.fresh()
    held = spelled(p, c.holds(Plain(p), n), n)
    p.out.append(Node("loop", (out,), (0, 1 << E), {"vars": (lo, hi), "bound": E, "solver": "bisect", "top": 1 << E,
                      "test": held, "measure": f"{hi} - {lo}"}, (r.out,), p.line))
    return word((out,), (1 << E)-1)


class Plain:
    """Terms of a test without code for them."""
    def __init__(self, p):
        self.hi, self.width = p.hi, lambda t: 9


def start_of(p, n):
    """A power of two between half the root of n and twice the root. The first step from there is at most 5/4 of it."""
    bits = 0
    for i in (7, 6, 5, 4, 3, 2):
        big = p.op("lt", (1 << (1 << i))-1, p.op("shr", bits, n))
        bits = p.op("or", bits, p.op("shl", i, big))
    return p.op("shl", p.op("add", p.op("shr", 1, bits), 1), 1)


def steps(p, n):
    """The root of any word, rounded down, without a loop. After seven steps the number is the root or one more. The proof
    is `code` in Hence/Core/Math/Root.lean, which lists the same operations."""
    x = start_of(p, n)
    for _ in range(7):
        x = p.op("shr", 1, p.op("add", x, p.op("div", n, x)))
    return p.op("sub", x, p.op("lt", p.op("div", n, x), x))


def whole(gen, p, n):
    """The same as a function if several places need a root."""
    key = "floor",
    gen.uses[key] = gen.uses.get(key, 0)+1
    if isinstance(n, int) or gen.once and gen.once[1].get(key) == 1:
        return steps(p, n)
    if key not in gen.solvers:
        q = Path(gen)
        q.line = p.line
        q.emit("return", steps(q, "a0"))
        name = gen.solvers[key] = gen.function("solve", ("a0",), 1, q.out)
        gen.functions[name].states = {"inputs": 1, "body": ["let z = max ? { z^2 <= a0 }", "return z"], "law": [], "beyond": 1 << 128}
    out = gen.fresh()
    p.emit("invoke", n, out=(out,), function=gen.solvers[key])
    return out


def long(gen, p, P, M):
    """The same by exact Newton rounds in long numbers."""
    from . import solve
    return solve.shared(gen, p, P, M, solve.outside(p, P, M), None, None, True)


def plain(gen, p, P, M):
    """The equation a*z^2 + b = c, by the root of one word. None if this is another equation."""
    from . import solve
    if len(P) != 3 or P[1] is not ZERO or at(M, 1) is not ZERO or not p.lo(P[2]):
        return None
    t = p.simplify(div(sub(at(M, 0), P[0]), P[2]))
    hi = p.hi(t)
    if p.width(t) > 2:
        return None

    def fast(q):
        n = q.words(t, 2)[0] if q.width(t) == 2 else q.one(t)
        return word((whole(gen, q, n),), min((1 << 128)-1, isqrt(hi)))
    if p.width(t) == 1:
        return fast(p)
    return solve.either(gen, p, compare("eq", word((p.words(t, 2)[1],), hi >> 256), ZERO), fast, lambda q: long(gen, q, P, M))


def quadratic(c):
    """a, plus, minus, F and C for F*(a*z^2 + plus*z - minus*z) <= C, or None."""
    if c.divisors:
        if top(c.rest) > 0 or top(c.free) > 0 or at(c.inner, 0) is not ZERO or at(c.other, 0) is not ZERO:
            return None
        inner, other, F = c.inner, c.other, product(1, c.divisors)
    else:
        inner, other, F = [ZERO, *c.free[1:]], [ZERO, *c.rest[1:]], ONE
    if top(inner) != 2 or top(other) > 1:
        return None
    return at(inner, 2), at(inner, 1), at(other, 1), F, sub(at(c.rest, 0), at(c.free, 0))


def closed(gen, p, c, E):
    """The equation of degree two has its solution in one root: with b = plus-minus the test at z is (2az+b)^2 <= b^2+4aC."""
    a, plus, minus, F, C = quadratic(c)
    ks = p.width(plus) == p.width(minus) == p.width(a) == p.width(F) == 1 and p.width(C) == 2
    room = 253-p.hi(a).bit_length()
    # the sign of b is often known: a side of the condition without z has the coefficient 0
    up, down = p.leq(minus, plus), p.leq(plus, minus)
    side = compare("le", minus, plus)
    b = sub(plus, minus) if up else sub(minus, plus) if down else ite(side, sub(plus, minus), sub(minus, plus))

    def slow(q):
        n = q.simplify(add(mul(b, b), mul(mul(a, div(C, F)), lit(4))))
        if q.width(n) == 1 and not up and not down:
            # one difference that may wrap around does for both signs
            signed = q.op("sub", q.one(plus), q.one(minus))
            s = whole(gen, q, q.op("add", q.op("mul", signed, signed), q.one(mul(mul(a, div(C, F)), lit(4)))))
            return div(word((q.op("sub", s, signed),), isqrt(q.hi(n))+q.hi(minus)), mul(a, lit(2)))
        if q.width(n) == 1:
            s = word((whole(gen, q, q.one(n)),), isqrt(q.hi(n)))
        else:
            s = long(gen, q, [ZERO, ZERO, ONE], [n])
            s = word(tuple(q.words(s)), q.hi(s))
        return div(sub(s, b) if up else add(s, b) if down else ite(side, sub(s, b), add(s, b)), mul(a, lit(2)))
    if not ks:
        return slow(p)
    lo, hi = p.words(C, 2)
    u, v, f, d = (p.one(t) for t in (plus, minus, F, a))
    signed = p.op("sub", u, v)
    fast = p.op("and", p.op("lt", hi, p.op("shr", 256-room, f)), p.op("iszero", p.op("shr", 127, p.op("or", u, v))))
    names, x, y = (gen.fresh(),), Path(gen, p), Path(gen, p)
    quotient = x.op("divwide", hi, lo, f)
    twice = x.op("shl", 1, d)
    n = x.op("add", x.op("mul", signed, signed), x.op("shl", 1, x.op("mul", twice, quotient)))
    s = whole(gen, x, n)
    x.emit("yield", x.op("div", x.op("sub", s, signed), twice))
    y.emit("yield", y.one(slow(y)))
    p.out.append(Node("if", names, (fast,), line=p.line, blocks=(x.out, y.out)))
    last(gen, p, c, E, *names)
    return word(names, (1 << E)-1)


def last(gen, p, c, E, x):
    """Says that x is the last number that passes the test. A proof needs nothing else about the way that found it."""
    from .solve import spelled
    n, args = word(("?",), 1 << 4096), []

    def named(m):
        if m[0] in WORDS:
            return m[0]
        if m[0] not in args:
            args.append(m[0])
        return f"$a{args.index(m[0])}"
    text = f"last({spelled(p, c.holds(Plain(p), n), n)}, {(1 << E)+1}, {x})"
    law = re.sub(r"[A-Za-z_][\w~]*", named, text)
    p.out.append(Node("note", (), tuple(args), {"law": law, "loads": [], "needed": True}, line=p.line))


def price(gen, nodes):
    """The work of code if every loop takes as many rounds as it may."""
    total = 0
    for n in nodes:
        inner = sum(price(gen, b) for b in n.blocks)
        if n.op == "loop":
            total += n.attrs["bound"]*(inner+JUMPS)
        elif n.op == "invoke":
            total += price(gen, gen.functions[n.attrs["function"]].body)+JUMPS
        else:
            total += inner+work([n]) if not n.blocks else inner+JUMPS
    return total


def fallback(gen, p, c, E):
    """The search that needs no guess: the bisection of the test or exact Newton rounds in long numbers. These take more
    code, so they have to be clearly cheaper in the worst case."""
    from . import solve
    kept = dict(gen.uses), dict(gen.solvers), dict(gen.functions), list(gen.notes), gen.count

    def back():
        gen.uses, gen.solvers, gen.functions, gen.notes, gen.count = map(copy, kept)

    def bisection(q):
        return search(gen, q, c, E)

    def rounds(q):
        P, M = expanded(c)
        if len(M) > 2 or not q.lo(P[-1]):
            return None
        return solve.search(gen, q, P, M, E, None, False, q.leq(at(M, 1), at(P, 1)), True)

    costs = []
    for way in (bisection, rounds):
        q = Path(gen, p)
        try:
            x = way(q)
            costs.append(price(gen, q.out) if x is not None else None)
        except IRError:
            costs.append(None)
        back()
    return (rounds if costs[1] is not None and costs[1]*WORTH < costs[0] else bisection)(p)


def body(gen, p, shape, facts, known, E):
    c = Constraint(shape, known)
    if quadratic(c):
        return word(tuple(p.words(closed(gen, p, c, E))), (1 << E)-1)
    gen.estimated = True
    bits, e = shorter(shape, facts, E)
    limit = (1 << e)-1
    start = p.one(built(shape[2], known)) if shape[2] else bound(p, c)
    g = guess(gen, p, c, start, E)
    # With a common factor, testing g and g+1 avoids a second large product depending on the first test.
    adjacent = bool(c.divisors)
    # The extra instructions pay off for multiword products. Keep the one-word loop small.
    if adjacent and shape[2] and p.hi(at(c.free, 0)) == 1 and p.hi(product(1, c.divisors)) >= 1 << 256:
        # A strict test can miss by one when the starting value is an exact root. Bias only the guess.
        # Even a wrapping subtraction must pass fits and both exact tests below.
        g = p.op("sub", g, p.op("and", p.op("eq", g, start), p.one(c.free[0])))
    below = g if adjacent else p.op("sub", g, 1)
    fits, small = p.op("lt", below, limit if adjacent else limit-1), []
    for t, (_, b), n in zip(known, facts, bits):
        if n < b:
            fits = p.op("and", fits, p.truth(compare("lt", t, lit(1 << n))))
        small.append(word((p.one(t),), (1 << n)-1) if n < b else t)
    short = Constraint(shape, small)
    h = truth(p, short.holds(p, word((g,), limit)))
    if adjacent:
        h2 = truth(p, short.holds(p, word((p.op("add", g, 1),), limit)))
        found = p.op("and", p.op("and", fits, h), p.op("eq", h2, 0))
        x = g
    else:
        # If g passes, test g+1. Otherwise test g-1.
        h2 = truth(p, short.holds(p, word((p.op("add", below, p.op("shl", 1, h)),), limit)))
        found = p.op("and", fits, p.op("xor", h, h2))
        x = p.op("add", below, h)
    out, near, far = gen.fresh(), Path(gen, p), Path(gen, p)
    near.emit("yield", x)
    far.emit("yield", *far.words(fallback(gen, far, c, E)))
    p.out.append(Node("if", (out,), (found,), line=p.line, blocks=(near.out, far.out)))
    last(gen, p, c, E, out)
    return word((out,), (1 << E)-1)


def tested(shape):
    """The atoms of the test. Another one is only the start."""
    (_, xs), sums, _ = shape
    return {x for side in sums for s in side for _, f in every(s) for x in f if not isinstance(x, tuple)} | set(xs)


def lifted(key):
    """The key with the constant of the free part as its last atom, and without an atom that is only the start. "Less" and
    "at most" are the constants 1 and 0, so one function serves both. None if the constant is something else."""
    _, (divisors, sums, begin), facts, E = key
    inner, free, other, rest = sums
    constant = free[0] if free else ()
    if not divisors[1] or constant not in ((), ((1, ()),)):
        return None
    used = tested(key[1])
    n = max(used)+1
    if any(x >= n for _, f in every(begin) for x in f if not isinstance(x, tuple)):
        begin = ()
    if len(used) < n:
        return None
    return "root", (divisors, (inner, (((1, (n,)),), *free[1:]), other, rest), begin), (*facts[:n], (0, 1)), E


def limit(shape, facts):
    """The least E for which the test fails at 2^E, by the sizes of the atoms alone."""
    from . import solve
    known, p = [word((f"a{i}",) if b <= 256 else (f"a{i}", f"b{i}"), (1 << b)-1) for i, (_, b) in enumerate(facts)], Path(None)
    for t, (low, _) in zip(known, facts):
        p.floor(t, low)
    try:
        return solve.outside(p, *expanded(Constraint(shape, known)))
    except IRError:
        return 256


def expanded(c):
    """The coefficients of both sides without the common factor."""
    from . import solve
    F = product(1, c.divisors)
    side = lambda own, inner: solve.trim([add(at(own, i), mul(F, at(inner, i))) for i in range(max(map(len, (own, inner))))])
    return side(c.free, c.inner), side(c.rest, c.other) or [ZERO]


def merged(uses):
    """One function for equal shapes. It assumes only what holds for all of them."""
    words = lambda facts: tuple((b+255)//256 for _, b in facts)
    keys = [key for key in uses if key[0] == "root"]
    general = {key: lifted(key) for key in keys}
    variants = {}
    for key, g in general.items():
        if g:
            variants.setdefault((g[1][:2], words(g[2])), set()).add((key[1][:2], words(key[2])))
    groups = {}
    for key in keys:
        g = general[key]
        if g and len(variants[g[1][:2], words(g[2])]) > 1:
            _, shape, facts, E = g
        else:
            _, shape, facts, E = key
        groups.setdefault((shape[:2], words(facts)), []).append((key, shape, facts, E))
    out = {}
    for (shape, _), rows in groups.items():
        # Every start over these atoms is a guess for all of them. The most frequent one is taken.
        begins = [r[1][2] for r in rows if r[1][2]]
        shape = *shape, max(begins, key=lambda b: (begins.count(b), repr(b)), default=())
        facts = tuple((min(f[0] for f in fs), max(f[1] for f in fs)) for fs in zip(*(r[2] for r in rows)))
        E = max(r[3] for r in rows)
        if sum(uses[k] for k, *_ in rows) > 1:
            # A caller may know a better limit, but a function can only use what follows from the sizes of its arguments.
            e = (limit(shape, facts)+3)//4*4
            E = max(E, e) if e < 256 else E
        for k, *_ in rows:
            out[k] = "root", shape, facts, E
    return out


def apart(p, t):
    """Two sums of products whose difference is t, or None if a subtraction in t could end at zero."""
    if value(t) is not None or t.op == "word":
        return t, ZERO
    if t.op not in ("add", "mul", "sub") or t.op == "sub" and not p.leq(t.args[1], t.args[0]):
        return None
    parts = [apart(p, x) for x in t.args]
    if None in parts:
        return None
    (a, b), (c, d) = parts
    if t.op == "mul":
        return add(mul(a, c), mul(b, d)), add(mul(a, d), mul(b, c))
    return (add(a, c), add(b, d)) if t.op == "add" else (add(a, d), add(b, c))


def stated(p, facts, known, P, M, start, E):
    """What such a function computes, in the form of `solve.stated`: a source for its body, the conditions on its arguments
    and a number above every result. None if the checker could not read it: it knows sums, products and powers, and nothing
    but a linear right side."""
    n = max(len(P), len(M))
    left, right = ([apart(p, at(side, i)) for i in range(n)] for side in (P, M))
    if None in left or None in right:
        return None
    P, M = [add(a[0], b[1]) for a, b in zip(left, right)], [add(b[0], a[1]) for a, b in zip(left, right)]
    if top(M) > 1:
        return None
    z, law = word(("z",), 1 << 4096), []
    for t, (low, b) in zip(known, facts):
        if low:
            law.append(["<=", low, listed(t)])
        if b % 256:
            law.append(["<", listed(t), 1 << b])
    if value(start) is None:
        law.append(listed(start))
    test = plainly(compare("le", powers(P, z), powers(M, z)))
    return {"inputs": sum(len(t.args[0]) for t in known), "body": [f"let z = max ? {{ {test} }}", "return z"],
            "law": law, "beyond": (1 << E)+1}


def listed(t):
    """A comparison of polynomials over the words a0, a1, ... in the form of the hints."""
    if value(t) is not None:
        return value(t)
    if t.op == "word":
        xs = [["*", ["arg", int(x[1:])], 1 << 256*i] if i else ["arg", int(x[1:])] for i, x in enumerate(t.args[0])]
        return ["+", *xs] if len(xs) > 1 else xs[0]
    return [{"add": "+", "mul": "*", "le": "<=", "lt": "<"}[t.op], *map(listed, t.args)]


def solution(gen, p, P, M, E, start):
    """The greatest z with P(z) <= M(z), where P(0) <= M(0) and P(2^E) > M(2^E). None if this way does not apply."""
    if E > 255 or start is not None and p.width(start) > 1:
        return None
    f = Form(p, P, M, start)
    lead = top(P)
    c = Constraint(f.shape, [word((f"a{i}",), 1) for i in range(len(f.atoms))])
    if not c.usable() or (not gen.estimates and not quadratic(c)):
        return None
    inner, free, other, rest = f.shape[1]
    # A formula needs no number to start from.
    if start is None and not quadratic(c) and (len(other) > 1 and other[1] or len(rest) > 1 and rest[1] or f.shape[0][1] and (rest and rest[0] or not inner[1])):
        return None
    if not f.shape[0][1] and not (len(P) > 2 and any(a is not ZERO for a in P[1:lead])) and at(M, 1) is ZERO:
        return None         # a pure root has a shorter way
    for t in f.atoms:
        p.refine(t)
    extent = lambda t: (1 if p.lo(t) else 0, max(8, (p.hi(t).bit_length()+3)//4*4))
    key = "root", f.shape, tuple(map(extent, f.atoms)), (E+3)//4*4
    if key[3] > 255 or any(b > 256 and p.width(t) == 1 for t, (_, b) in zip(f.atoms, key[2])):
        return None
    gen.uses[key] = gen.uses.get(key, 0)+1
    atoms, own = f.atoms, key
    if gen.once:
        key = gen.once[0].get(key, key)
    _, shape, facts, E = key
    if shape[:2] != own[1][:2]:
        atoms = [*atoms[:len(facts)-1], ONE if free and free[0] else ZERO]
    size = lambda b: (b+255)//256
    if key not in gen.solvers:
        q, names, known = Path(gen), [], []
        q.line = p.line
        for low, b in facts:
            xs = tuple(f"a{len(names)+i}" for i in range(size(b)))
            names += xs
            known.append(word(xs, (1 << b)-1))
            q.floor(known[-1], low)
        P, M = expanded(Constraint(shape, known))
        start = q.simplify(compare("le", P[0], M[0]))
        q.granted(known, [(low, (1 << b)-1) for low, b in facts], start)
        x = q.one(body(gen, q, shape, facts, known, E))
        q.emit("return", x)
        gen.solvers[key] = gen.function("root", names, 1, q.out)
        gen.functions[gen.solvers[key]].states = stated(q, facts, known, P, M, start, E)
    args = [x for t, (_, b) in zip(atoms, facts) for x in p.words(t, size(b))]
    out = gen.fresh()
    p.emit("invoke", *args, out=(out,), function=gen.solvers[key])
    return word((out,), (1 << E)-1)
