"""Exact natural numbers over machine words.

A term is an interned expression over unbounded naturals. A `Path` knows
bounds and facts that hold at one program point and evaluates terms to as many
256-bit words as their bound requires. Low words never depend on high ones, so
a bound learned later simply leaves the high words unused.
"""
import re
from itertools import product
from math import gcd, prod

from .evm import MAX, WORD
from .interp import arithmetic
from .ir import IRError, Node
from .opt import fold

INF = 1 << 4096
FEW = 16           # places of a table that are looked at one by one
CAP_STEPS = 200    # bounds that one new fact may lower, each two calls deep


class Term:
    __slots__ = ("op", "args", "id")
    table = {}

    def __repr__(self):
        return str(self.args[0]) if self.op in ("lit", "word") else f"{self.op}({', '.join(map(str, self.args))})"


def term(op, *args):
    key = op, *(a.id if isinstance(a, Term) else a for a in args)
    t = Term.table.get(key)
    if t is None:
        t = Term.table[key] = Term()
        t.op, t.args, t.id = op, args, (len(Term.table),)
    return t


def lit(n):
    return term("lit", n)


ZERO, ONE = lit(0), lit(1)


def value(t):
    return t.args[0] if t.op == "lit" else None


def word(names, hi):
    """An opaque value held in the given IR words, least significant first."""
    names = tuple(names)
    if all(isinstance(n, int) for n in names):
        return lit(sum(n << 256*i for i, n in enumerate(names)))
    return term("word", names, hi)


def factors(t):
    """A product as a literal and a list of other factors."""
    if t.op == "lit":
        return value(t), []
    if t.op == "mul":
        (a, xs), (b, ys) = factors(t.args[0]), factors(t.args[1])
        return a*b, xs+ys
    return 1, [t]


def common(op, a, b):
    """x*c op y*c as (x op y)*c."""
    (m, xs), (n, ys) = factors(a), factors(b)
    shared, rest = [], list(ys)
    for x in list(xs):
        if x in rest:
            rest.remove(x)
            xs.remove(x)
            shared.append(x)
    g = gcd(m, n)
    if not shared and g == 1:
        return None

    def product(n, ts):
        out = ONE
        for t in ts:
            out = mul(out, t)
        return mul(out, lit(n))
    return mul(op(product(m//g, xs), product(n//g, rest)), product(g, shared))


def add(a, b):
    x, y = value(a), value(b)
    if x is not None and y is not None:
        return lit(x+y)
    if x == 0:
        return b
    if y == 0:
        return a
    if (c := common(add, a, b)) is not None:
        return c
    return term("add", b, a) if x is not None else term("add", a, b)


def mul(a, b):
    x, y = value(a), value(b)
    if x is not None and y is not None:
        return lit(x*y)
    if x is not None:
        a, b, x, y = b, a, y, x
    if y == 0:
        return ZERO
    if y == 1:
        return a
    if y is not None and a.op == "mul" and value(a.args[1]) is not None:
        return mul(a.args[0], lit(y*value(a.args[1])))
    if y is None and a.op == "mul" and value(a.args[1]) is not None:
        return mul(mul(a.args[0], b), a.args[1])        # literals go outside
    if y is None and b.op == "mul" and value(b.args[1]) is not None:
        return mul(mul(a, b.args[0]), b.args[1])
    return term("mul", a, b)


def sub(a, b):
    """Only evaluated where b <= a."""
    x, y = value(a), value(b)
    if x is not None and y is not None and x >= y:
        return lit(x-y)
    if y == 0:
        return a
    if a is b:
        return ZERO
    if a.op == "add":
        if a.args[0] is b:
            return a.args[1]
        if a.args[1] is b:
            return a.args[0]
    if (c := common(sub, a, b)) is not None:
        return c
    return term("sub", a, b)


def div(a, b):
    x, y = value(a), value(b)
    if x is not None and y:
        return lit(x//y)
    if y == 1:
        return a
    return term("div", a, b)


def mod(a, b):
    x, y = value(a), value(b)
    if x is not None and y:
        return lit(x % y)
    return ZERO if y == 1 else term("mod", a, b)


def power(a, n):
    out = ONE
    while n:
        if n & 1:
            out = mul(out, a)
        a, n = mul(a, a) if n > 1 else a, n >> 1
    return out


def compare(op, a, b):
    x, y = value(a), value(b)
    if x is not None and y is not None:
        return lit(int({"eq": x == y, "lt": x < y, "le": x <= y}[op]))
    if a is b:
        return lit(int(op != "lt"))
    if op == "le" and x == 0:
        return ONE
    if op == "lt" and y == 0:
        return ZERO
    if op == "eq" and x is not None:
        a, b = b, a
    if b.op == "mul" and op != "eq" and x is not None and x+(op == "lt") == 1:
        # A product is positive where all its factors are.
        out = ONE
        for t in dict.fromkeys(factors(b)[1]):
            out = ite(out, compare("le", ONE, t), ZERO)
        return out
    # Constant factors and summands move to the constant side: t*c <= n is t <= n/c.
    # A limit at the edge of a word stays, since only the high words of the product count there.
    if op != "eq" and y is not None and (y+(op == "le"))%WORD and a.op in ("mul", "add") and (c := value(a.args[1])):
        most = y-(op == "lt")
        if a.op == "add" and c > most:
            return ZERO
        return compare("le", a.args[0], lit(most//c if a.op == "mul" else most-c))
    if op != "eq" and x is not None and (x+(op == "lt"))%WORD and b.op in ("mul", "add") and (c := value(b.args[1])):
        least = x+(op == "lt")
        return compare("le", lit(-(-least//c) if b.op == "mul" else max(least-c, 0)), b.args[0])
    return term(op, a, b)


def ite(c, x, y):
    if value(c) is not None:
        return x if value(c) else y
    if x is y:
        return x
    if x is ONE and y is ZERO and boolean(c):
        return c
    if x is ZERO and y is ONE and c.op == "ite" and c.args[1] is ZERO and c.args[2] is ONE:
        return ite(c.args[0], ONE, ZERO)
    return term("ite", c, x, y)


def boolean(t):
    return (t.op in ("eq", "lt", "le") or value(t) in (0, 1) or t.op == "word" and t.args[1] <= 1
            or t.op == "ite" and boolean(t.args[1]) and boolean(t.args[2]))


def negate(c):
    if c.op == "lt":
        return compare("le", c.args[1], c.args[0])
    if c.op == "le":
        return compare("lt", c.args[1], c.args[0])
    return ite(c, ZERO, ONE)


def opposite(t):
    """The negation of a composed condition as a choice between numbers has it, with the arms negated one by one."""
    if t.op == "ite":
        return ite(t.args[0], *map(opposite, t.args[1:]))
    return lit(1-value(t)) if value(t) is not None else ite(t, ZERO, ONE)


def subterms(t, seen=None):
    seen = {} if seen is None else seen
    if t.id not in seen:
        seen[t.id] = t
        for a in t.args:
            if isinstance(a, Term):
                subterms(a, seen)
            elif isinstance(a, tuple):
                for b in a:
                    if isinstance(b, Term):
                        subterms(b, seen)
    return seen


BUILD = {"add": add, "sub": sub, "mul": mul, "div": div, "mod": mod}


def rebuild(t, f):
    """Apply f to the children and reconstruct with simplification."""
    if t.op in BUILD:
        return BUILD[t.op](*(f(a) for a in t.args))
    if t.op in ("eq", "lt", "le"):
        return compare(t.op, *(f(a) for a in t.args))
    if t.op == "ite":
        return ite(*(f(a) for a in t.args))
    if t.op == "read":
        return term("read", t.args[0], tuple(f(k) for k in t.args[1]), t.args[2])
    if t.op == "pow":
        a, n = (f(x) for x in t.args)
        return term("pow", a, n) if value(n) is None else power(a, value(n)) if value(n) <= 512 else term("pow", a, n)
    if t.op == "sat":
        return term("sat", f(t.args[0]), t.args[1])
    return t


# Gas of an operation with its operands, and the most that two arms may cost to run both of
# them instead of branching. A branch costs about 30 gas itself and doubles the paths that
# the prover follows. Values of the arms are often needed again, so the measured claims fall.
PRICES = {"add": 6, "sub": 6, "mul": 8, "eq": 6, "lt": 6, "le": 9, "ite": 20}
LIMIT = 90


def plainly(t, level=0):
    """A comparison of polynomials over words, as an annotation or in the language of specifications."""
    if value(t) is not None:
        return str(value(t))
    if t.op == "word":
        xs = [f"{x} * 2^{256*i}" if i else x for i, x in enumerate(t.args[0])]
        return f"({' + '.join(xs)})" if len(xs) > 1 and level > 1 else " + ".join(xs)
    signs = {"add": ("+", 1, 1), "sub": ("-", 1, 2), "mul": ("*", 2, 2), "le": ("<=", 0, 1), "lt": ("<", 0, 1)}
    if t.op not in signs:
        raise IRError(f"no annotation for {t.op}")
    sign, own, right = signs[t.op]
    a, b = t.args
    first = b
    while first.op == "add":
        first = first.args[0]
    if t.op == "add" and first.op == "sub":
        right = 2       # subtraction ends at zero, so a + (b - c + d) is not a + b - c + d
    out = f"{plainly(a, max(own, 1) if own else 1)} {sign} {plainly(b, right)}"
    return f"({out})" if own < level else out


class Path:
    """One program point: emitted IR so far, facts, bounds and evaluated words."""
    def __init__(self, gen, parent=None):
        self.gen, self.out = gen, []
        self.done = dict(parent.done) if parent else {}         # term -> {limb: atom}
        self.low = dict(parent.low) if parent else {}
        self.high = dict(parent.high) if parent else {}
        self.truths = dict(parent.truths) if parent else {}     # condition -> bool
        self.steps = None    # what is left while a bound is passed on
        self.below = {k: list(v) for k, v in parent.below.items()} if parent else {}    # known smaller terms
        self.safe = set(parent.safe) if parent else set()       # places whose invariants are known
        self.versions = dict(parent.versions) if parent else {} # tables written so far
        self.line = parent.line if parent else 0
        self.dead = parent.dead if parent else False
        # Bounds depend on low, high, truths and below. Clear on any change.
        # A fork copies the facts but always starts with an empty cache.
        self.ranges = {}
        self.asking = set()     # terms whose bounds wait for an answer of `leq`

    # Bounds
    def hi(self, t):
        return self.bounds(t)[1]

    def lo(self, t):
        return self.bounds(t)[0]

    def under(self, t, a, b):
        """a <= b, asked for the bounds of t. If the answer needs these bounds itself, then it is not known."""
        if t.id in self.asking:
            return False
        self.asking.add(t.id)
        try:
            return self.leq(a, b, 2)
        finally:
            self.asking.discard(t.id)

    def bounds(self, t, memo=None):
        if memo is None:
            # A recursive leq query may have to skip a comparison to break a
            # cycle. Neither consult nor publish these conditional results.
            memo = {} if self.asking else self.ranges
        if t.id in memo:
            return memo[t.id]
        b = lambda x: self.bounds(x, memo)
        op, a = t.op, t.args
        lo, hi = 0, INF
        if op == "lit":
            lo = hi = a[0]
        elif op == "word":
            hi = a[1]
        elif op == "read":
            lo, hi = self.entries(t, b)
        elif op == "ctx":
            hi = a[1]
        elif op == "sat":
            (xl, xh) = b(a[0])
            lo, hi = min(xl, value(a[1])+1), min(xh, value(a[1])+1)
        elif op == "pow":
            (xl, xh), (yl, yh) = b(a[0]), b(a[1])
            hi = xh**yh if xh.bit_length()*yh <= 4096 else INF
            lo = xl**yl if xl else 0
        elif op in ("eq", "lt", "le"):
            hi = 1
            (xl, xh), (yl, yh) = b(a[0]), b(a[1])
            known = self.truths.get(t)
            if known is None and op == "eq":
                known = self.truths.get(term("eq", t.args[1], t.args[0]))
            if known is not None:
                lo = hi = int(known)
            elif op == "eq" and (xh < yl or yh < xl) or op == "lt" and xl >= yh or op == "le" and xl > yh:
                hi = 0
            elif op == "eq" and xl == xh == yl == yh or op == "lt" and xh < yl or op == "le" and xh <= yl:
                lo = 1
        elif op == "ite":
            c = b(a[0])
            arms = ([b(a[1])] if c[1] else []) + ([b(a[2])] if not c[0] else [])
            lo, hi = min(x for x, _ in arms), max(y for _, y in arms)
        else:
            (xl, xh), (yl, yh) = b(a[0]), b(a[1])
            if op == "add":
                lo, hi = xl+yl, xh+yh
            elif op == "mul":
                lo, hi = xl*yl, xh*yh
            elif op == "sub":
                lo, hi = max(0, xl-yh), max(0, xh-yl)
                share = a[1]
                if share.op == "div" and share.args[0].op == "mul":
                    # x - (x - c)*u/v is at least c if u <= v: a value on its way from x down to c.
                    for d, u in (share.args[0].args, share.args[0].args[::-1]):
                        if d.op == "sub" and d.args[0] is a[0] and self.under(t, u, share.args[1]):
                            lo = max(lo, min(xl, b(d.args[1])[0]))
            elif op == "div":
                lo, hi = xl//max(yh, 1), xh//max(yl, 1)
                top = a[0]
                while top.op == "sub":
                    top = top.args[0]
                if top.op == "mul" and hi > b(top.args[0])[1]:
                    for u, v in (top.args, top.args[::-1]):
                        if self.under(t, u, a[1]):
                            hi = min(hi, b(v)[1])
            elif op == "mod":
                hi = min(xh, max(yh-1, 0))
        lo = max(lo, self.low.get(t, 0))
        hi = min(hi, self.high.get(t, INF), INF)
        memo[t.id] = lo, max(lo, hi)
        return memo[t.id]

    def entries(self, t, b):
        """The bounds of a loaded place. Rules for each key of an enum are known one by one, for `stock[0]` and `stock[1]`:
        with `k <= 1` they bound `stock[k]` too."""
        table, keys, version = t.args
        lo, hi = 0, self.gen.table_bound(table)
        tops = [b(k)[1] for k in keys]
        if all(value(k) is not None for k in keys) or prod(top+1 for top in tops) > FEW:
            return lo, hi
        each = [b(term("read", table, tuple(map(lit, at)), version)) for at in product(*(range(top+1) for top in tops))]
        return max(lo, min(x for x, _ in each)), min(hi, max(y for _, y in each))

    def cap(self, t, v):
        """Learn t <= v and what follows for its parts.

        Two facts can lower each other's bounds without an end in sight: with fee <= x and
        fee = (x*10001 + 9999)/10000 each round takes a ten-thousandth away. So one new fact has a
        number of steps. Every bound found until then holds, and a tighter one is not looked for."""
        if v >= self.hi(t):
            return
        outer, self.steps = self.steps, CAP_STEPS if self.steps is None else self.steps-1
        try:
            if outer is None or self.steps > 0:
                self.lower(t, v)
        finally:
            if outer is None:
                self.steps = None

    def lower(self, t, v):
        if v < self.lo(t):
            self.dead = True
            return
        self.high[t] = v
        self.ranges.clear()
        if self.truths.get(compare("eq", t, lit(v))) is False:
            return self.cap(t, v-1)
        a = t.args
        if t.op == "add":
            self.cap(a[0], v-self.lo(a[1]))
            self.cap(a[1], v-self.lo(a[0]))
        elif t.op == "mul":
            for x, y in (a, a[::-1]):
                if self.lo(y):
                    self.cap(x, v//self.lo(y))
        elif t.op == "div" and value(a[1]):
            self.cap(a[0], (v+1)*value(a[1])-1)
        elif t.op == "sub":
            self.cap(a[0], v+self.hi(a[1]))
        # A bound passes along a chain such as a <= b && b <= limit, in either order.
        for x in self.below.get(t, ()):
            self.cap(x, v)

    def granted(self, terms, facts, start=None):
        """Say at the beginning of a function what it takes for granted about its arguments: the least and the largest value.
        `start` is a condition on them that a search needs at zero. The sizes often imply it, and then it is left out."""
        args, law = [], []
        for t, f in zip(terms, facts):
            if isinstance(f, tuple):
                least, most = f
                xs = self.words(t, max(1, (most.bit_length()+255)//256))
                number = " + ".join(f"$a{len(args)+i}"+(f" * {1 << 256*i}" if i else "") for i in range(len(xs)))
                args += xs
                law += [f"{least} <= {number}"] if least else []
                if most & most+1:
                    law.append(f"{number} <= {most}")
                elif most.bit_length() % 256 or not most:
                    law.append(f"{number} < {most+1}")
        start = start and self.simplify(start)
        if start is not None and value(start) is None:
            law.append(re.sub(r"[A-Za-z_][\w~]*", lambda m: f"$a{args.index(m[0])}", plainly(start)))
        if law:
            self.out.append(Node("note", (), tuple(args), {"law": "; ".join(law), "loads": [], "granted": True}, line=self.line))

    def floor(self, t, v):
        """Learn v <= t."""
        if v <= self.lo(t):
            return
        if v > self.hi(t):
            self.dead = True
            return
        self.low[t] = v
        self.ranges.clear()
        if self.truths.get(compare("eq", t, lit(v))) is False:
            return self.floor(t, v+1)
        a = t.args
        if t.op == "add":
            self.floor(a[0], v-self.hi(a[1]))
            self.floor(a[1], v-self.hi(a[0]))
        elif t.op == "mul":
            for x, y in (a, a[::-1]):
                if self.hi(y):
                    self.floor(x, -(-v//self.hi(y)))
        elif t.op in ("sub", "div") and v:
            self.floor(a[0], v)

    # Facts
    def common_facts(self, left, right):
        """Keep facts established on both branches."""
        for t, v in left.truths.items():
            if right.truths.get(t) == v:
                self.truths.setdefault(t, v)
        for t in left.high.keys() & right.high.keys():
            self.high[t] = min(self.high.get(t, INF), max(left.high[t], right.high[t]))
        for t in left.low.keys() & right.low.keys():
            self.low[t] = max(self.low.get(t, 0), min(left.low[t], right.low[t]))
        self.ranges.clear()

    def assume(self, c, truth=True):
        c = self.simplify(c)
        if value(c) is not None:
            if bool(value(c)) != truth:
                self.dead = True
            return
        op, a = c.op, c.args
        if op == "ite":
            if a[1] is ZERO and a[2] is ONE:
                return self.assume(a[0], not truth)
            if a[2] is ZERO and truth or a[2] is ONE and not truth:
                self.assume(a[0], True)
                return self.assume(a[1], truth)
            if a[1] is ONE and not truth or a[1] is ZERO and truth:
                self.assume(a[0], False)
                return self.assume(a[2], truth)
        if op in ("eq", "lt", "le") and (x := self.chosen(c)):
            self.assume(x[0], x[1] == truth)
        if op not in ("eq", "lt", "le") or c in self.truths:
            if op == "word":
                self.floor(c, 1) if truth else self.cap(c, 0)
            self.truths[c] = truth
            self.ranges.clear()
            if op == "ite" and boolean(c):
                self.truths[opposite(c)] = not truth
            return
        self.truths[c] = truth
        self.ranges.clear()
        x, y = a
        if op == "eq":
            if truth:
                for p, q in ((x, y), (y, x)):
                    self.cap(p, self.hi(q))
                    self.floor(p, self.lo(q))
            else:
                for p, q in ((x, y), (y, x)):
                    if self.lo(q) == self.hi(q):
                        if self.lo(p) == self.lo(q):
                            self.floor(p, self.lo(q)+1)
                        elif self.hi(p) == self.hi(q):
                            self.cap(p, self.hi(q)-1)
        else:
            if not truth:
                x, y, op = y, x, "le" if op == "lt" else "lt"
            self.below.setdefault(y, []).append(x)
            self.ranges.clear()
            if y.op == "sub" and self.leq(y.args[1], y.args[0]):
                # The difference is exact, so the subtrahend can change sides.
                for s in (add(x, y.args[1]), add(y.args[1], x)):
                    self.below.setdefault(y.args[0], []).append(s)
                self.ranges.clear()
            strict = int(op == "lt")
            if self.hi(y) < strict:
                self.dead = True
                return
            self.cap(x, self.hi(y)-strict)
            self.floor(y, self.lo(x)+strict)
        # Older facts may say more now.
        for f, v in list(self.truths.items()):
            if f is not c and any(s.op == "ite" for s in subterms(f).values()):
                g = self.simplify(f, keep=True)
                if g is not f and g not in self.truths:
                    self.assume(g, v)

    def refine(self, t):
        """Bounds of conditional parts, each arm judged under its own condition."""
        if (t, "refined") in self.safe or not any(u.op == "ite" for u in subterms(t).values()):
            return
        self.safe.add((t, "refined"))
        if t.op != "ite":
            for a in t.args:
                for x in a if isinstance(a, tuple) else (a,):
                    if isinstance(x, Term):
                        self.refine(x)
            return
        self.refine(t.args[0])
        found = []
        for u, side in ((t.args[1], True), (t.args[2], False)):
            q = Path(self.gen, self)
            q.assume(t.args[0], side)
            if not q.dead:
                q.refine(u)
                found.append(q.bounds(u))
        if found:
            self.low[t] = max(self.lo(t), min(lo for lo, _ in found))
            self.ranges.clear()
            self.high[t] = min(self.hi(t), max(hi for _, hi in found))
            self.ranges.clear()

    def chosen(self, c):
        """The condition of a choice between two known numbers in a comparison that holds for one of them and fails for the
        other, and whether it holds where the condition does. A composed condition that serves as a number, such as the
        coefficient `if a || b then 1 else 0`, is a choice between 1 and 0."""
        for t in c.args:
            if t.op == "ite":
                X, arms = (t, (ONE, ZERO)) if boolean(t) else (t.args[0], t.args[1:])
                if None in map(value, arms):
                    continue
                yes, no = (value(self.simplify(rebuild(c, lambda x: n if x is t else x))) for n in arms)
                if None not in (yes, no) and bool(yes) != bool(no):
                    return X, bool(yes)
        return None

    def simplify(self, t, keep=False, memo=None):
        """Resolve decided conditions inside a term."""
        memo = {} if memo is None else memo
        if t.id in memo:
            return memo[t.id]
        if t.op == "ite" and t in self.truths and not (keep and not memo) and self.hi(t) <= 1:
            # a composed condition, such as a disjunction
            memo[t.id] = lit(int(self.truths[t]))
            return memo[t.id]
        if t.op in ("eq", "lt", "le") and not (keep and not memo):
            lo, hi = self.bounds(t)
            if lo == hi:
                memo[t.id] = lit(lo)
                return memo[t.id]
            x, y = t.args
            if t.op != "eq" and self.below:
                # A comparison that earlier conditions decide
                if t.op == "le" and self.leq(x, y):
                    memo[t.id] = ONE
                    return ONE
                if t.op == "lt" and self.leq(y, x):
                    memo[t.id] = ZERO
                    return ZERO
        memo[t.id] = t
        r = rebuild(t, lambda x: self.simplify(x, memo=memo))
        memo[t.id] = r
        return r

    def leq(self, a, b, depth=0):
        """A quick sufficient test for a <= b."""
        if a is b or self.hi(a) <= self.lo(b):
            return True
        if self.truths.get(term("le", a, b)) or self.truths.get(term("lt", a, b)) or self.truths.get(term("eq", a, b)):
            return True
        if self.truths.get(term("lt", b, a)) is False:
            return True
        if depth > 3:
            return False
        go = lambda x, y: self.leq(x, y, depth+1)
        if any(go(a, x) for x in self.below.get(b, ())):
            return True
        if a.op == "ite" and go(a.args[1], b) and go(a.args[2], b):
            return True
        if a.op in ("sub", "div", "mod") and go(a.args[0], b):
            return True
        if a.op == "div" and a.args[0].op == "mul":
            # x*p/q <= x when p <= q
            x, y = a.args[0].args
            if go(y, a.args[1]) and go(x, b) or go(x, a.args[1]) and go(y, b):
                return True
        if b.op == "add":
            if go(a, b.args[0]) or go(a, b.args[1]):
                return True
            if a.op == "add" and (go(a.args[0], b.args[0]) and go(a.args[1], b.args[1])
                                  or go(a.args[0], b.args[1]) and go(a.args[1], b.args[0])):
                return True
        if b.op == "mul" and (self.lo(b.args[1]) and go(a, b.args[0]) or self.lo(b.args[0]) and go(a, b.args[1])):
            return True
        if a.op == b.op == "mul" and go(a.args[0], b.args[0]) and go(a.args[1], b.args[1]):
            return True
        if a.op == b.op == "sub" and (a.args[1] is b.args[1] and go(a.args[0], b.args[0])
                                      or a.args[0] is b.args[0] and go(b.args[1], a.args[1])):
            return True
        if b.op == "sub" and self.leq(add(a, b.args[1]), b.args[0], depth+1):
            return True
        return False

    # Emission
    def op(self, name, *args):
        r = fold(name, args, {})
        while isinstance(r, tuple):
            name, args = r
            r = fold(name, args, {})
        if r is not None:
            return r
        v = self.gen.fresh()
        self.out.append(Node(name, (v,), tuple(args), line=self.line))
        return v

    def emit(self, op, *args, out=(), **attrs):
        self.out.append(Node(op, tuple(out), tuple(args), attrs, line=self.line))

    def guard(self, flag, why=None):
        """Continue only if the flag is one."""
        if flag == 1:
            return
        attrs, args, pre = why or ({}, (), [])
        fail = [*pre, Node("revert", (), tuple(args), dict(attrs), line=self.line)]
        self.out.append(Node("if", (), (flag,), blocks=([Node("yield")], fail), line=self.line))

    def width(self, t):
        return max(1, (self.hi(t).bit_length()+255)//256)

    def words(self, t, k=None):
        """The k low words of t, least significant first."""
        t = self.simplify(t)
        k = k or self.width(t)
        if k > 8:
            raise IRError(f"line {self.line}: a value needs {k} words")
        have = self.done.setdefault(t, {})
        if any(i not in have for i in range(k)):
            have = dict(have)
            for i, w in enumerate(self.evaluate(t, k)):
                have.setdefault(i, w)
            self.done[t] = have
        return [have[i] for i in range(k)]

    def one(self, t):
        return self.words(t, 1)[0]

    def evaluate(self, t, k):
        full = self.width(t)
        if k > full:
            return self.words(t, full) + [0]*(k-full)
        op, a = t.op, t.args
        if op == "lit":
            return [(a[0] >> 256*i) & MAX for i in range(k)]
        if op == "word":
            return [*a[0], *[0]*k][:k]
        if op == "read":
            return self.gen.load(self, t, k)
        if op == "ctx":
            return [self.gen.ambient(self, a[0])]
        if op == "pow":
            for u in self.done:
                if u.op == "sat" and u.args[0] is t and self.hi(t) <= value(u.args[1]):
                    return self.words(u, k)
            return self.gen.exponential(self, a[0], a[1], k)
        if op == "sat":
            return self.gen.saturated(self, *a[0].args, value(a[1]), k)
        if op == "add":
            return self.sum(self.words(a[0], k), self.words(a[1], k))
        if op == "sub":
            return self.difference(self.words(a[0], k), self.words(a[1], k))
        if op == "mul":
            return self.product(a[0], a[1], k)
        if op in ("div", "mod"):
            return self.quotient(op, a[0], a[1], k)
        if op in ("eq", "lt", "le"):
            return [self.test(op, a[0], a[1])]
        if op == "ite":
            return self.select(a[0], a[1], a[2], k)
        raise IRError(f"cannot evaluate {op}")

    def sum(self, x, y):
        out, carry = [], 0
        for i, (p, q) in enumerate(zip(x, y)):
            s = self.op("add", p, q)
            last = i == len(x)-1
            c = 0 if last else self.op("lt", s, p)
            if carry != 0:
                r = self.op("add", s, carry)
                c = 0 if last else self.op("or", c, self.op("lt", r, s))
                s = r
            out.append(s)
            carry = c
        return out

    def difference(self, x, y):
        out, borrow = [], 0
        for i, (p, q) in enumerate(zip(x, y)):
            last = i == len(x)-1
            s = self.op("sub", p, q)
            b = 0 if last else self.op("lt", p, q)
            if borrow != 0:
                b = 0 if last else self.op("or", b, self.op("lt", s, borrow))
                s = self.op("sub", s, borrow)
            out.append(s)
            borrow = b
        return out

    def product(self, a, b, k):
        x, y = self.words(a, min(k, self.width(a))), self.words(b, min(k, self.width(b)))
        columns = [[] for _ in range(k)]
        exact = {}      # an upper bound per partial word is not tracked, carries are general
        for i, p in enumerate(x):
            for j, q in enumerate(y):
                if i+j < k:
                    columns[i+j].append(self.op("mul", p, q))
                if i+j+1 < k:
                    columns[i+j+1].append(self.op("mulhi", p, q))
        out, carries = [], []
        for i, column in enumerate(columns):
            total, nxt = 0, []
            for w in column + carries:
                if w == 0:
                    continue
                s = self.op("add", total, w)
                if total != 0 and i+1 < k:
                    nxt.append(self.op("lt", s, w))
                total = s
            out.append(total)
            carries = nxt
        return out

    def quotient(self, op, a, b, k):
        wa, wb = self.width(a), self.width(b)
        d = value(b)
        if d and d & (d-1) == 0:
            size = d.bit_length()-1
            if op == "div":
                return self.shift(self.words(a), size, k)
            # The lowest bits, for example `(x + n) % 2^256` for a sum that wraps around. No word above them is needed.
            whole, rest = divmod(size, 256)
            low = self.words(a, min(k, whole+(rest > 0)))
            if whole < len(low):
                low[whole] = self.op("and", low[whole], (1 << rest)-1)
            return [*low, *[0]*k][:k]
        n, xs = factors(b)
        if wb > 1 and op == "div" and all(self.width(x) == 1 for x in xs) and n <= MAX and len(xs)+(n > 1) > 1:
            # A product divides one factor after the other.
            for x in [lit(n), *xs]:
                a = div(a, x)
            return self.words(a, k)
        if wb > 1:
            if self.hi(a) < self.lo(b):
                return ([0] if op == "div" else self.words(a))[:k] + [0]*(k-1)
            return self.gen.long_division(self, op, a, b, k)
        d = self.one(b)
        if wa == 1:
            return [self.op(op, self.one(a), d)]
        if op == "mod":
            if a.op == "mul" and self.width(a.args[0]) == self.width(a.args[1]) == 1:
                return [self.op("mulmod", self.one(a.args[0]), self.one(a.args[1]), d)]
        elif self.width(term("div", a, b)) == 1 and a.op == "mul" and self.width(a.args[0]) == self.width(a.args[1]) == 1:
            return [self.op("muldiv", self.one(a.args[0]), self.one(a.args[1]), d)]
        x = self.words(a)
        out = [0]*len(x)
        # Words above the width of the quotient are below the divisor.
        size = min(len(x), self.width(term("div", a, b)))
        rest = x[size] if size < len(x) else 0
        for i in reversed(range(size)):
            q = out[i] = self.op("divwide", rest, x[i], d) if rest != 0 else self.op("div", x[i], d)
            if i or op == "mod":
                rest = self.op("sub", x[i], self.op("mul", q, d))
        return out[:k] if op == "div" else [rest]

    def shift(self, x, s, k):
        skip, s = divmod(s, 256)
        x = [*x[skip:], 0]
        if s:
            x = [self.op("or", self.op("shr", s, lo), self.op("shl", 256-s, hi)) for lo, hi in zip(x, x[1:])]
        return [*x, *[0]*k][:k]

    def scaled_limit(self, op, a, b):
        """Replace a wide product bound with a choice of exact, precomputed thresholds."""
        cap = value(b)
        if op not in ("le", "lt") or a.op != "mul" or cap is None or not 0 < cap <= MAX or self.width(a) == 1:
            return None
        for factor, amount in (a.args, a.args[::-1]):
            if factor.op == "ite":
                flag, x, y = factor.args
                if value(x) and value(y):
                    # For strict comparison use the greatest admissible product, even at a multiple.
                    limit = cap - (op == "lt")
                    return amount, ite(flag, lit(limit // value(x)), lit(limit // value(y)))
        return None

    def test(self, op, a, b):
        if scaled := self.scaled_limit(op, a, b):
            op, (a, b) = "le", scaled
        # Of a power that may be huge only the part up to the other side matters.
        if a.op == "pow" and self.width(a) > 4 >= self.width(b):
            a = term("sat", a, lit(self.hi(b)))
        elif b.op == "pow" and self.width(b) > 4 >= self.width(a):
            b = term("sat", b, lit(self.hi(a)))
        if op != "eq" and a.op == "add" and self.width(a) > self.width(b):
            # A sum that may exceed a word is not needed if a part of it can change sides.
            for p, q in (a.args, a.args[::-1]):
                if self.leq(p, b):
                    return self.test(op, q, sub(b, p))
        k = max(self.width(a), self.width(b))
        x, y = self.words(a, k), self.words(b, k)
        if op == "eq":
            if k == 1:
                return self.op("eq", x[0], y[0])
            bad = 0
            for p, q in zip(x, y):
                bad = self.op("or", bad, self.op("xor", p, q))
            return self.op("iszero", bad)
        if op == "le":
            x, y = y, x             # a <= b is not b < a
        less = self.op("lt", x[0], y[0])
        for p, q in zip(x[1:], y[1:]):
            less = self.op("or", self.op("lt", p, q), self.op("and", self.op("eq", p, q), less))
        return self.op("iszero", less) if op == "le" else less

    def price(self, *ts):
        """The gas to evaluate terms without a branch, or infinity. They must be total and fit a word."""
        seen, total = set(), 0
        todo = list(ts)
        while todo:
            t = todo.pop()
            if t.op in ("lit", "word", "ctx") or self.done.get(t) or t in seen:
                continue
            seen.add(t)
            if t.op not in PRICES or self.width(t) > 1 or any(self.width(x) > 1 for x in t.args):
                return INF
            total += PRICES[t.op]
            todo += t.args
        return total

    def cheap(self, *ts):
        """Is a branch that avoids these terms not worth its own cost?"""
        return self.price(*ts) <= LIMIT

    def select(self, c, x, y, k):
        if self.cheap(x, y):
            flag = self.truth(c)
            p, q = self.words(x, k), self.words(y, k)
            return [self.op("xor", v, self.op("mul", flag, self.op("xor", u, v))) if v != 0 else self.op("mul", flag, u)
                    for u, v in zip(p, q)]
        flag = self.truth(c)
        arms = []
        for t, side in ((x, True), (y, False)):
            p = Path(self.gen, self)
            p.assume(c, side)
            arms.append((p, p.words(t, k)))
        before = self.fork()
        names = self.join(flag, [p for p, _ in arms], [w for _, w in arms])
        from .meet import value_note
        value_note(self, before, names, term("ite", c, x, y))
        return names

    def fork(self):
        """What is known here, for a note about what comes next."""
        return Path(self.gen, self)

    def join(self, flag, paths, values):
        """Merge two finished arms. Equal words need no parameter."""
        names = [a if a == b else self.gen.fresh() for a, b in zip(*values)]
        outs = [n for n, a, b in zip(names, *values) if a != b]
        blocks = []
        for p, vs in zip(paths, values):
            ys = [v for n, v, o in zip(names, vs, values[1 if vs is values[0] else 0]) if v != o]
            blocks.append(p.out + [Node("yield", (), tuple(ys), line=self.line)])
        self.out.append(Node("if", tuple(outs), (flag,), blocks=tuple(blocks), line=self.line))
        return names

    def truth(self, c):
        """A condition as a flag of zero or one."""
        c = self.simplify(c)
        if c.op == "ite" and boolean(c):
            t, x, y = c.args
            if x is ZERO and y is ONE:
                return self.op("iszero", self.truth(t))
            if y is ZERO and self.cheap(x):
                return self.op("and", self.truth(t), self.truth(x))
            if x is ONE and self.cheap(y):
                return self.op("or", self.truth(t), self.truth(y))
            if y is ONE and self.cheap(x):
                return self.op("or", self.op("iszero", self.truth(t)), self.truth(x))
            if x is ZERO and self.cheap(y):
                return self.op("and", self.op("iszero", self.truth(t)), self.truth(y))
        w = self.words(c)
        if boolean(c) or self.hi(c) <= 1:
            return w[0]
        bad = 0
        for x in w:
            bad = self.op("or", bad, x)
        return self.op("ne", bad, 0)

    def both(self, c):
        """The two parts of a conjunction that are better demanded one after the other. If the second is not cheap, one
        guard would compute it in a branch, and the code behind the guard would have to compute it again."""
        if c.op == "ite" and c.args[2] is ZERO and not self.cheap(c.args[1]):
            return c.args[:2]
        return None

    def demand(self, c, why=None):
        """Guard a condition and remember it."""
        c = self.simplify(c)
        if parts := self.both(c):
            for x in parts:
                self.demand(x, why)
            return
        if value(c) == 1 or c.op == "le" and self.leq(*c.args):
            return
        self.guard(self.truth(c), why)
        self.assume(c)
