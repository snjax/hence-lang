"""What the loops of compiled code leave behind, for the drafts of draft.py.

A specification says what a loop computes and not how. This runs a method with many numbers, looks at the words that the code
uses behind a loop, and searches a short expression that gives the same numbers from what was there before: a sum, a product, a
quotient, a power, or the largest number with some property, as for a square root. An expression stays only if it fits all runs.
`straight` gives the tree of a method without its loops. In their place stand the steps

    ("let", n, e, why)      ("left", n) is the number that the expression E has, or nobody knows it if E is None
    ("fails", b, n, of)     N of so many runs failed inside of the loop, in the block B

Nobody has to trust it. `hence import` compares the draft with the code, and Lean proves the specification.
"""
import itertools
import random

from . import term, walk
from .files import fails, nodes
from .loops import EXACT, ROUNDS, Big, atoms, equations, exact, interesting, number, times, total, value
from .memory import Memory, size, word
from .walk import Block

TRIES = 600         # for each loop
POINTS = 120        # at its end
LEAST = 25
WORDS = 6
LEVELS = 16         # so many loops one behind the other
SAME = 3000         # so many blocks are compared behind a loop with several ends
FAR = 10**9         # a run that got through
GOOD = 12           # so many of the runs that came farthest are varied
Z = "z",            # stands for the number that a choice looks for


class Several(Exception):
    """The ends of a loop lead to different things."""


def after(b):
    """The block behind joins that do nothing."""
    while b.end[0] == "join" and not b.steps:
        b = b.end[1]
    return b


def ways(b):
    return [x for x in b.end if isinstance(x, Block)]


def about(b):
    """What a block computes with."""
    return [*b.steps, *(b.end[3].values if b.end[0] == "loop" else b.end[2] if b.end[0] == "again" else [x for x in b.end if not isinstance(x, Block)])]


def asked(b):
    """The terms and expressions that a run needs."""
    out = [b.end[1]] if b.end[0] == "if" else list(b.end[2]) if b.end[0] == "again" else list(b.end[3].values) if b.end[0] == "loop" else []
    for x in b.steps:
        if x[0] == "let" and x[2] is not None:
            out += x[2][1:] if x[2][0] in ("max", "min") else [x[2]]
    return out


def mentions(x, names):
    """Whether one of the words NAMES occurs in X."""
    if isinstance(x, tuple) and x in names:
        return True
    return isinstance(x, (tuple, list)) and any(mentions(y, names) for y in x)


# --- Loops and runs ------------------------------------------------------------

def inside(loop):
    """The blocks of a loop from which a way leads back to its head."""
    seen, back, before, begins = {}, [], {}, {}
    todo = [loop.end[2]]
    while todo:
        b = todo.pop()
        if id(b) in seen:
            continue
        seen[id(b)] = b
        if b.end[0] == "again" and b.end[1] is loop.end[1]:
            back.append(b)
        if b.end[0] == "loop":
            begins.setdefault(b.end[1].number, []).append(b.end[2])
        for x in ways(b):
            before.setdefault(id(x), []).append(b)
            todo.append(x)
    for b in seen.values():     # the end of a round of an inner loop leads to its head
        if b.end[0] == "again" and b.end[1] is not loop.end[1]:
            for x in begins.get(b.end[1].number, ()):
                before.setdefault(id(x), []).append(b)
    out = {}
    while back:
        b = back.pop()
        if id(b) not in out:
            out[id(b)] = b
            back += before.get(id(b), ())
    return out


def first(tree):
    """The blocks at whose end a loop begins, without those behind another loop."""
    out, todo, seen = [], [tree], set()
    while todo:
        b = todo.pop()
        if id(b) not in seen:
            seen.add(id(b))
            if b.end[0] == "loop":
                out.append(b)
            else:
                todo += ways(b)
    return out


def leave(tree, env, wanted, body, points, failed, way, uses, rng):
    """Follows the tree with the numbers in ENV to the end of the loop WANTED and keeps the numbers there. Returns how far it came.

    WAY has the blocks on the ways to this loop, and USES what it computes with. A condition about other words, such as a lock or
    the size of a reply, is taken as it has to be to get there."""
    env, b, loop, begun, rounds, passed = dict(env), tree, None, {}, 0, 0
    while True:
        if loop is not None and id(b) not in body:
            b = after(b)
            if fails(b):
                failed.setdefault(id(b), [b, 0])[1] += 1
            else:
                points.append((id(b), env))
            return FAR
        if loop is None:
            if id(b) not in way:
                return passed
            passed += 1
        for x in b.steps:
            if x[0] == "let" and x[2] is not None:
                env["left", x[1]] = amount(x[2], env)
        e = b.end
        if e[0] == "if":
            if loop is None and not uses & atoms(e[1], {}).keys():
                b = rng.choice([x for x in e[2:4] if id(x) in way] or e[2:4])
            else:
                b = e[2] if value(e[1], env) else e[3]
        elif e[0] == "join":
            b = e[1]
        elif e[0] in ("loop", "again"):
            rounds += 1
            if rounds > ROUNDS or loop is None and b is not wanted:
                return passed
            new = [value(x, env) for x in (e[3].values if e[0] == "loop" else e[2])]
            env.update((("phi", e[1].number, i), x) for i, x in enumerate(new))
            if e[0] == "loop":
                begun[e[1].number] = e[2]
                loop = loop or b
            b = begun[e[1].number]
        else:
            return passed


def amount(e, env):
    """The number that an expression of this module is."""
    if isinstance(e, int) or e[0] not in ("max", "min"):
        return number(e, env)

    def holds(z):
        return number(e[1], env | {Z: z}) <= number(e[2], env | {Z: z})
    lo, hi = 0, 1           # MAX: the test holds up to the answer, MIN: from there on
    while hi < 2**256 and holds(hi) == (e[0] == "max"):
        lo, hi = hi, 2*hi
    if holds(lo) != (e[0] == "max"):
        return lo
    while hi-lo > 1:
        m = (lo+hi)//2
        lo, hi = (m, hi) if holds(m) == (e[0] == "max") else (lo, m)
    return lo if e[0] == "max" else hi


def straight(tree, seed=0):
    """The tree without its loops, as far as their ends lead to one thing."""
    rng, count, elsewhere = random.Random(seed), itertools.count(1), {}
    for _ in range(LEVELS):
        loops = first(tree)
        if not loops:
            break
        bodies, points, failed = {id(b): inside(b) for b in loops}, {id(b): [] for b in loops}, {id(b): {} for b in loops}
        names, conditions = {}, {}      # in the order in which they stand, so that every run draws the same numbers
        for b in nodes(tree):
            if b.end[0] == "if":
                conditions[b.end[1]] = True
            for t in asked(b):
                atoms(t, names)
        names, near = [n for n in names if n[0] != "phi" and n != Z], interesting(conditions)

        def draw(name):
            x = rng.random()
            n = rng.choice(near) if x < 0.3 else rng.randrange(1 << rng.choice((3, 5, 8, 16))) if x < 0.7 else rng.randrange(1 << rng.choice((32, 64, 128, 256)))
            return n % (1 << term.bits(name))
        before = {}
        for b in nodes(tree):
            for x in ways(b) if b.end[0] != "loop" else ():
                before.setdefault(id(x), []).append(b)
        for loop in loops:
            way, todo, uses = set(), [loop], {}
            while todo:
                b = todo.pop()
                if id(b) not in way:
                    way.add(id(b))
                    todo += before.get(id(b), ())
            for b in [loop, *bodies[id(loop)].values()]:
                for x in asked(b):
                    atoms(x, uses)
            good = []       # (how far, its numbers), the best first
            for _ in range(TRIES):
                if len(points[id(loop)]) >= POINTS:
                    break
                if good and rng.random() < 0.7:
                    env = dict(rng.choice(good)[1])
                    for n in rng.sample(names, min(len(names), rng.choice((1, 1, 2, 3)))):      # something new, or near a number that is there
                        env[n] = draw(n) if rng.random() < 0.6 else max(0, rng.choice(list(env.values()))+rng.choice((-1, 0, 0, 1))) % (1 << term.bits(n))
                else:
                    env = {n: draw(n) for n in names}
                env.update({n: x for n, x in ((("callvalue",), 0), (("calldatasize",), 4+32*32)) if n in env})
                try:
                    far = leave(tree, env, loop, bodies[id(loop)], points[id(loop)], failed[id(loop)], way, uses.keys(), rng)
                except Big:
                    continue
                if len(good) < GOOD or far >= good[-1][0]:
                    good = sorted([(far, env), *good], key=lambda x: -x[0])[:GOOD]
        new = {}
        for b in sorted(loops, key=lambda b: -len(points[id(b)])):
            try:
                new[id(b)] = Rest(b, bodies[id(b)], points[id(b)], failed[id(b)], count, elsewhere).block()
            except Several:
                pass
        if not new:
            break
        tree = graft(tree, new)
    return tree


def graft(tree, new):
    """The tree with the blocks NEW in place of those with their ids."""
    done = dict(new)

    def go(b):
        if id(b) not in done:
            xs = [go(x) if isinstance(x, Block) and b.end[0] != "loop" else x for x in b.end]
            done[id(b)] = b if all(x is y for x, y in zip(xs, b.end)) else Block(b.pc, b.steps, tuple(xs), b.gas, b.size, b.last, b.asked, b.marks)
        return done[id(b)]
    return go(tree)


# --- What stands behind a loop --------------------------------------------------

def free(t, own, out):
    """The largest parts of a term without the words that the loop changes."""
    if isinstance(t, int):
        out.setdefault(t, True)
        return
    if not own & atoms(t, {}).keys():
        out.setdefault(exact(t), True)
        return
    if t[0] == "sum":
        rest = 0
        for x, k in t[2]:
            if own & atoms(x, {}).keys():
                free(x, own, out)
            else:
                rest = term.add(rest, term.scale(x, k))
        free(rest, own, out)
    elif t[0] in walk.PLAIN:
        for x in t[1:]:
            if isinstance(x, (int, tuple)):
                free(x, own, out)


class Rest:
    """The tree behind a loop. Where its ends differ, or use a word of the loop, stands what the runs show."""

    def __init__(self, loop, body, points, failed, count, elsewhere):
        self.elsewhere = elsewhere      # pc of a loop -> what other copies of it leave, with ("word", i) for the words
        self.loop, self.failed, self.count, self.lets, self.done, self.known = loop, failed, count, [], {}, {}
        head, targets = loop.end[1], {}
        for x in body.values():
            for y in ways(x):
                if id(y) not in body and not fails(y):
                    targets[id(after(y))] = after(y)
        reached = {k for k, _ in points}
        self.targets = [b for k, b in targets.items() if k in reached] or list(targets.values())
        where = {id(b): i for i, b in enumerate(self.targets)}
        self.points = [(where[k], env) for k, env in points]
        self.own = {v for b in [loop, *body.values()] if b.end[0] == "loop" for v in map(b.end[1].name, b.end[1].places)}
        parts = {}
        for t in loop.end[3].values:
            free(t, set(), parts)
        for b in body.values():
            for t in about(b)[len(b.steps):] if b.end[0] in ("loop", "again") else b.end[1:2] if b.end[0] == "if" else ():
                free(t, self.own, parts)
        self.words = sorted((x for x in parts if not isinstance(x, int)), key=lambda x: (len(repr(x)), repr(x)))[:WORDS]
        self.constants = [x for x in parts if isinstance(x, int) and 1 < x < 2**255]
        self.head = head

    def block(self):
        if not self.targets:
            raise Several
        if len(self.targets) == 1:      # only the blocks from which a way leads to a word of the loop become new ones
            self.kept, before, todo, all_ = {}, {}, [], {}
            for b in nodes(self.targets[0]):
                all_[id(b)] = b
                for x in ways(b):
                    before.setdefault(id(x), []).append(b)
                if mentions(about(b), self.own):
                    todo.append(b)
            while todo:
                b = todo.pop()
                if all_.pop(id(b), None):
                    todo += before.get(id(b), ())
            self.kept = all_
        rest = self.together(tuple(self.targets))
        b, of = self.loop, len(self.points) + sum(n for _, n in self.failed.values())
        return Block(b.pc, [*b.steps, *(("fails", x, n, of) for x, n in self.failed.values()), *self.lets], ("join", rest), b.gas, b.size, b.last, b.asked, b.marks)

    def together(self, bs):
        """One block for what is behind all ends."""
        key = tuple(map(id, bs))
        if key in self.done:
            return self.done[key]
        if len(bs) == 1 and key[0] in self.kept:
            return bs[0]
        if len(bs) > 1:
            if len(self.done) > SAME:
                raise Several
            while any(b.end[0] == "join" for b in bs) and any(b.end[0] != "join" for b in bs):
                bs = tuple(Block(b.pc, b.steps+b.end[1].steps, b.end[1].end, b.gas, b.size, b.end[1].last, b.asked+b.end[1].asked) if b.end[0] == "join" else b for b in bs)
        b, ends = bs[0], [x.end for x in bs]
        if len({(len(x.steps), x.end[0], len(x.end)) for x in bs}) > 1:
            raise Several
        out = self.done[key] = Block(b.pc, [self.step(xs) for xs in zip(*(x.steps for x in bs))], (), b.gas, b.size, b.last, [x for y in bs for x in y.asked])
        kind = b.end[0]
        if kind == "if":
            c = self.term(tuple(e[1] for e in ends))
            if isinstance(c, int):
                out.end = "join", self.together(tuple(e[2] if c else e[3] for e in ends))
            else:
                out.end = kind, c, self.together(tuple(e[2] for e in ends)), self.together(tuple(e[3] for e in ends)), *b.end[4:]
        elif kind == "join":
            out.end = kind, self.together(tuple(e[1] for e in ends))
        elif kind == "loop":
            if len({(e[1].pc, tuple(e[1].places)) for e in ends}) > 1 or len(bs) > 1:
                raise Several       # a loop of each end, whose words have names of their own
            here = b.end[3]
            out.end = kind, b.end[1], self.together((b.end[2],)), walk.Arrival(tuple(self.term((x,)) for x in here.values), here.stack, here.memory)
        elif kind == "again":
            out.end = kind, b.end[1], tuple(self.term(xs) for xs in zip(*(e[2] for e in ends)))
        elif kind in ("return", "revert"):
            out.end = kind, self.pieces([e[1] for e in ends])
        else:
            out.end = kind, *(self.term(xs) for xs in zip(*(e[1:] for e in ends)))
        return out

    def step(self, xs):
        x = xs[0]
        if any(y[0] != x[0] or len(y) != len(x) for y in xs):
            raise Several
        if len(xs) > 1 and x[0] in ("let", "fails"):
            raise Several
        if x[0] in ("store", "tstore"):
            return x[0], x[1], self.term(tuple(y[2] for y in xs)), self.term(tuple(y[3] for y in xs))
        if x[0] == "log":
            if len({len(y[2]) for y in xs}) > 1:
                raise Several
            return x[0], x[1], tuple(map(self.term, zip(*(y[2] for y in xs)))), self.pieces([y[3] for y in xs])
        return (x[0], x[1], *(self.any(ys) for ys in zip(*(y[2:] for y in xs))))

    def any(self, xs):
        """Terms, pieces of the memory or numbers that say something about them."""
        x = xs[0]
        if all(y == x for y in xs) and not mentions(x, self.own):
            return x
        if isinstance(x, (tuple, list)) and x and not isinstance(x[0], str):
            return self.pieces(xs)
        return self.term(xs)

    def pieces(self, xs):
        if all(x == xs[0] for x in xs) and not mentions(xs[0], self.own):
            return xs[0]
        lengths = [[size(p) for p in x] for x in xs]
        if all(isinstance(n, int) for ns in lengths for n in ns) and len(ends := {sum(ns) for ns in lengths}) == 1 and (n := ends.pop()) % 32 in (0, 4):
            out, skip = [], n % 32
            areas = []
            for x in xs:
                m = Memory()
                m.write(0, x)
                areas.append(m)
            if skip:
                before = [m.read(0, skip) for m in areas]
                if any(b != before[0] for b in before) or mentions(before[0], self.own):
                    raise Several
                out += before[0]
            return tuple(out) + tuple(("word", self.term(tuple(word(m.read(at, 32)) for m in areas)), 0, 32) for at in range(skip, n, 32))
        if len({len(x) for x in xs}) > 1:
            raise Several
        out = []
        for ps in zip(*xs):
            p = ps[0]
            if all(q == p for q in ps) and not mentions(p, self.own):
                out.append(p)
            elif all(isinstance(q, tuple) and (q[0], q[2:]) == (p[0], p[2:]) for q in ps) and p[0] == "word":
                out.append(("word", self.term(tuple(q[1] for q in ps)), *p[2:]))
            else:
                raise Several
        return tuple(out)

    def term(self, ts):
        """One term for what the ends have at this place."""
        t = ts[0]
        if all(x == t for x in ts) and (not isinstance(t, tuple) or not mentions(t, self.own)):
            return t
        if ts not in self.known:
            self.known[ts] = self.find(ts)
        return self.known[ts]

    def find(self, ts):
        t = ts[0]
        alike = all(isinstance(x, tuple) and x[0] == t[0] and len(x) == len(t) for x in ts) if isinstance(t, tuple) else False
        truth = alike and (t[0] in term.TRUTH or t[0] in ("and", "or") and all(term.bits(x) == 1 for x in ts))
        if not truth:
            try:
                e = guess([value(ts[i], env) for i, env in self.points], self.words, self.constants, [env for _, env in self.points])
            except KeyError:
                e = None
            forms, key = self.elsewhere.setdefault((self.head.pc, len(self.words)), {}), tuple(x[-1] if x[0] == "phi" else 0 for x in ts if isinstance(x, tuple))
            if e is not None and e not in self.words:
                forms.setdefault(key, form(e, {w: ("word", i) for i, w in enumerate(self.words)}))
            elif e is None and len(self.points) < LEAST and key in forms:    # the runs reach this copy too rarely
                e = form(forms[key], {("word", i): w for i, w in enumerate(self.words)})
                if not all(amount(e, env) == value(ts[i], env) for i, env in self.points):
                    e = None
            if e is not None:
                return self.name(e)
        if alike and t[0] == "sum" and len({(x[1], tuple(k for _, k in x[2])) for x in ts}) == 1:
            out = t[1]
            for i, (_, k) in enumerate(t[2]):
                out = term.add(out, term.scale(self.term(tuple(x[2][i][0] for x in ts)), k))
            return out
        if alike and t[0] in walk.PLAIN:
            return term.op(t[0], *(self.term(xs) for xs in zip(*(x[1:] for x in ts))))
        if alike and t[0] not in ("phi", "sum"):
            args = list(zip(*(x[1:] for x in ts)))
            if all(isinstance(x, tuple) or all(y == xs[0] for y in xs) for xs in args for x in xs):
                return t[0], *(self.any(xs) if isinstance(xs[0], tuple) else xs[0] for xs in args)
        return self.name(None, ts)

    def name(self, e, ts=()):
        if isinstance(e, int) or e is not None and e[0] not in EXACT and e[0] not in ("max", "min"):
            return e
        for x in self.lets:
            if e is not None and x[2] == e:
                return "left", x[1]
        n = next(self.count)
        why = "" if e is not None else f"the loop at pc {self.head.pc} leaves {' or '.join(dict.fromkeys(term.show(t) for t in ts))}"
        self.lets.append(("let", n, e, why))
        return "left", n


# --- Expressions ------------------------------------------------------------------

def form(e, new):
    """The expression with other words."""
    return new[e] if e in new else (e[0], *(form(x, new) for x in e[1:])) if isinstance(e, tuple) and (e[0] in EXACT or e[0] in ("max", "min")) else e


def fits(e, numbers, points):
    try:
        return all(number(e, p) == n for n, p in zip(numbers, points))
    except (Big, KeyError):
        return False


def guess(v, words, constants, points):
    """A short expression in WORDS that has the values V at the points, or None."""
    if len(points) < LEAST:
        return None
    seen = set(v)
    if len(seen) == 1:
        return seen.pop()
    if len(seen) < 8:       # a flag, or numbers that nearly always agree: too little to learn from
        return next((w for w in words if fits(w, v, points)), None)
    candidates = [*words, *polynomial(v, words, points)]
    pairs = [times(a, b) for i, a in enumerate(words) for b in words[i:]]
    for y in [*words, *constants]:
        for x in [*words, *pairs]:
            if x != y:
                candidates += [("/", x, y), ("%", x, y), ("/", ("-", total([x, y]), 1), y)]
    for f in dict.fromkeys([2, 10, *words, *constants]):
        for n in words:
            candidates.append(("^", f, n))
            candidates += [e for x in words if x != n for e in (times(x, ("^", f, n)), ("/", x, ("^", f, n)))]
    for e in candidates:
        if fits(e, v[:12], points[:12]) and fits(e, v, points):
            return e
    return choice(v, [*words, *pairs], [2, 10, *constants], points)


def polynomial(v, words, points):
    """The numbers V as a sum of products of the words, divided by a number."""
    products = {}
    for d in range(1, 4 if len(words) <= 3 else 3):
        def go(i, d, e):
            if not d:
                products[e] = True
                return
            for j in range(i, len(words)):
                go(j, d-1, times(e, words[j]))
        go(0, d, 1)
    columns, good = [*products, ("left", 0)], []
    for n, p in zip(v, points):
        p = p | {("left", 0): n}
        try:
            for e in columns:
                number(e, p)
            good.append(p)
        except (Big, KeyError):
            pass
    if len(good) < len(columns)+8:
        return
    for parts in equations(good, columns, 1):
        if parts[0][1] == (len(columns)-1,) and len(parts) <= 6 and all(abs(k) < 2**64 for k, _ in parts):
            plus = [times(-k, *(columns[i] for i in m)) for k, m in parts[1:] if k < 0]
            minus = [times(k, *(columns[i] for i in m)) for k, m in parts[1:] if k > 0]
            e = ("-", total(plus), total(minus)) if minus else total(plus)
            yield ("/", e, parts[0][0]) if parts[0][0] != 1 else e


def choice(v, words, factors, points):
    """The numbers V as the largest number z whose square, cube or power is at most a word, or the smallest where it is at least that."""
    def holds(test, z, p):
        a, b = (number(e, p | {Z: z}) for e in test)
        return a <= b
    for grown in [times(Z, Z), times(Z, Z, Z), *(("^", f, Z) for f in dict.fromkeys(factors) if f < 2**32)]:
        for x in words:
            for name, test, step in (("max", (grown, x), 1), ("min", (x, grown), -1)):
                try:
                    if all(n < 2**200 and holds(test, n, p) and (n+step < 0 or not holds(test, n+step, p)) for n, p in zip(v, points)):
                        return name, *test
                except (Big, KeyError):
                    pass
    return None
