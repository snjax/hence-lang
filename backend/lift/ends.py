"""What the loops of compiled code leave behind, for the drafts of draft.py.

A specification says what a loop computes and not how. This runs a method with many numbers, looks at the words of a loop when
the path leaves it, and searches a short expression that gives the same numbers from what was there before: a sum, a product, a
quotient, a power, or the largest number with some property, as for a square root. An expression stays only if it fits all runs.

Nobody has to trust it. `hence import` compares the draft with the code, and Lean proves the specification.
"""
import random
from dataclasses import dataclass, field

from . import term, walk
from .files import fails, nodes
from .loops import ROUNDS, Big, atoms, equations, exact, interesting, number, times, total, value

TRIES = 3000
POINTS = 160        # at the end of each loop
LEAST = 25
WORDS = 6
Z = "z",            # stands for the number that a choice looks for


@dataclass
class End:
    head: walk.Head
    rest: object = None                         # the block behind the loop, or None if it has several ends
    left: dict = field(default_factory=dict)    # word of the loop -> expression, None if it is not known
    points: int = 0
    failed: dict = field(default_factory=dict)  # id -> (block, runs) that fail inside of the loop
    ways: list = field(default_factory=list)    # (conditions, new values) of each round, for people


def after(b):
    """The block behind joins that do nothing."""
    while b.end[0] == "join" and not b.steps:
        b = b.end[1]
    return b


def ways(b):
    return [x for x in b.end if isinstance(x, walk.Block)]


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


def leave(tree, env, bodies, ends):
    """Follows the tree with the numbers in ENV and adds the numbers at the end of each loop."""
    env, b, opened, steps = dict(env), tree, [], 0
    while True:
        while opened and id(b) not in bodies[id(opened[-1])]:
            loop, end = opened[-1], ends[id(opened.pop())]
            b = after(b)
            if fails(b):
                end.failed[id(b)] = b, end.failed.get(id(b), (b, 0))[1]+1
                return
            end.points.append((b, dict(env)))
            del loop
        e = b.end
        if e[0] == "if":
            b = e[2] if value(e[1], env) else e[3]
        elif e[0] == "join":
            b = e[1]
        elif e[0] in ("loop", "again"):
            steps += 1
            if steps > ROUNDS:
                return
            new = [value(x, env) for x in (e[3].values if e[0] == "loop" else e[2])]
            env.update(zip([e[1].name(p) for p in e[1].places], new))
            if e[0] == "loop":
                opened.append(b)
                b = e[2]
            else:
                while opened[-1].end[1] is not e[1]:
                    opened.pop()
                b = opened[-1].end[2]
        else:
            return


def study(tree, seed=0):
    """For each loop of the tree, by the id of the block before it, what it leaves."""
    loops = {id(b): b for b in nodes(tree) if b.end[0] == "loop"}
    if not loops:
        return {}
    ends, bodies, rng = {k: End(b.end[1], points=[]) for k, b in loops.items()}, {k: inside(b) for k, b in loops.items()}, random.Random(seed)
    names, conditions = {}, set()
    for b in nodes(tree):
        e = b.end
        if e[0] == "if":
            conditions.add(e[1])
        for t in {"if": lambda: e[1:2], "again": lambda: e[2], "loop": lambda: e[3].values}.get(e[0], tuple)():
            atoms(t, names)
    names, near = [n for n in names if n[0] != "phi"], interesting(conditions)

    def draw(name):
        x = rng.random()
        n = rng.choice(near) if x < 0.3 else rng.randrange(1 << rng.choice((3, 5, 8, 16))) if x < 0.7 else rng.randrange(1 << rng.choice((32, 64, 128, 256)))
        return n % (1 << term.bits(name))
    for _ in range(TRIES):
        env = {n: 0 if n == ("callvalue",) else draw(n) for n in names}
        if ("calldatasize",) in env:
            env["calldatasize",] = 4 + 32*32
        leave(tree, env, bodies, ends)
        if all(len(e.points) >= POINTS for e in ends.values()):
            break
    for k, b in loops.items():
        finish(ends[k], b, bodies[k])
    return ends


def finish(end, loop, body):
    """Finds the block behind the loop and the expressions."""
    head, points, targets = end.head, end.points, {}
    for x in body.values():
        for y in ways(x):
            if id(y) not in body and not fails(y):
                targets[id(after(y))] = after(y)
    end.points, own = len(points), {head.name(p) for p in head.places}
    if len(targets) == 1:
        end.rest, = targets.values()
    parts = {}
    for t in loop.end[3].values:
        free(t, set(), parts)
    inner = {x for b in body.values() if b.end[0] == "loop" for x in map(b.end[1].name, b.end[1].places)}
    for b in body.values():
        for t in {"if": lambda b=b: b.end[1:2], "again": lambda b=b: b.end[2], "loop": lambda b=b: b.end[3].values}.get(b.end[0], tuple)():
            free(t, own | inner, parts)
    words = sorted((x for x in parts if not isinstance(x, int)), key=lambda x: (len(repr(x)), repr(x)))[:WORDS]
    constants = [x for x in parts if isinstance(x, int) and 1 < x < 2**255]
    for i, p in enumerate(head.places):
        v = head.name(p)
        end.left[v] = guess(v, words, constants, [e for _, e in points]) if len(points) >= LEAST else None
    end.start = dict(zip(end.left, loop.end[3].values))


def fits(e, v, points):
    try:
        return all(number(e, p) == p[v] for p in points)
    except (Big, KeyError):
        return False


def guess(v, words, constants, points):
    """A short expression in WORDS that has the value of V at all points, or None."""
    seen = {p[v] for p in points}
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
        if fits(e, v, points[:12]) and fits(e, v, points):
            return e
    return choice(v, [*words, *pairs], [2, 10, *constants], points)


def polynomial(v, words, points):
    """V as a sum of products of the words, divided by a number."""
    products = {}
    for d in range(1, 4 if len(words) <= 3 else 3):
        def go(i, d, e):
            if not d:
                products[e if e == 1 else e] = True
                return
            for j in range(i, len(words)):
                go(j, d-1, times(e, words[j]))
        go(0, d, 1)
    columns, good = [*products, v], []
    for p in points:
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
    """V as the largest number z whose square, cube or power is at most a word, or the smallest where it is at least that."""
    def holds(test, z, p):
        a, b = (number(e, p | {Z: z}) for e in test)
        return a <= b
    for grown in [times(Z, Z), times(Z, Z, Z), *(("^", f, Z) for f in dict.fromkeys(factors) if f < 2**32)]:
        for x in words:
            for name, test, step in (("max", (grown, x), 1), ("min", (x, grown), -1)):
                try:
                    if all(p[v] < 2**200 and holds(test, p[v], p) and (p[v]+step < 0 or not holds(test, p[v]+step, p)) for p in points):
                        return name, *test
                except (Big, KeyError):
                    pass
    return None
