"""Combinations of the unknowns of a linear query whose values Z3 should look at.

Products modulo 2^256 and quotients lead to equations with coefficients near 2^256. Z3 then tries the
values of a quotient one after another, and there can be 2^196 of them. But some integer combination
of the unknowns has only one possible value: the difference of two numbers below 10^18, for example,
if it is a multiple of 10^18. This search finds such combinations.

The server gives each a name. That changes no answer, so nothing in this file has to be trusted. The
result depends only on the query."""
from math import gcd

import z3

ROWS = 160
STEPS = 40


def conditions(facts):
    """The conditions of all choices between two numbers, inner ones first."""
    seen, found = set(), []

    def visit(e):
        if e.get_id() not in seen:
            seen.add(e.get_id())
            for part in e.children():
                visit(part)
            if e.decl().kind() == z3.Z3_OP_ITE:
                found.append(e.arg(0))

    for fact in facts:
        visit(fact)
    return found


def linear(e):
    """A term as {unknown: coefficient}, its constant under "". None if it is not linear."""
    kind, parts = e.decl().kind(), e.children()
    if z3.is_int_value(e):
        return {"": e.as_long()}
    if kind == z3.Z3_OP_UNINTERPRETED and not parts:
        return {"": 0, e.decl().name(): 1}
    if kind not in (z3.Z3_OP_ADD, z3.Z3_OP_SUB, z3.Z3_OP_UMINUS, z3.Z3_OP_MUL):
        return None
    forms = [linear(part) for part in parts]
    if None in forms:
        return None
    if kind == z3.Z3_OP_MUL:
        out = {"": 1}
        for form in forms:
            if any(c for x, c in out.items() if x):
                out, form = form, out
            if any(c for x, c in out.items() if x):
                return None
            out = {x: c * out[""] for x, c in form.items()}
        return out
    out = {"": 0}
    for i, form in enumerate(forms):
        sign = -1 if kind == z3.Z3_OP_UMINUS or kind == z3.Z3_OP_SUB and i else 1
        for x, c in form.items():
            out[x] = out.get(x, 0) + sign * c
    return out


def comparisons(facts):
    """The forms f with f = 0, with f >= 0 and with f != 0. Other facts are left out."""
    zero, positive, other = [], [], []
    strict = {z3.Z3_OP_LE: 0, z3.Z3_OP_LT: 1, z3.Z3_OP_GE: 0, z3.Z3_OP_GT: 1}

    def read(e, holds):
        kind = e.decl().kind()
        if kind == z3.Z3_OP_NOT:
            return read(e.arg(0), not holds)
        if kind == (z3.Z3_OP_AND if holds else z3.Z3_OP_OR):
            for part in e.children():
                read(part, holds)
        if kind != z3.Z3_OP_EQ and kind not in strict or not z3.is_int(e.arg(0)):
            return
        a, b = linear(e.arg(0)), linear(e.arg(1))
        if a is None or b is None:
            return
        form = {x: b.get(x, 0) - a.get(x, 0) for x in {**a, **b}}
        if kind == z3.Z3_OP_EQ:
            (zero if holds else other).append(form)
            return
        if (kind in (z3.Z3_OP_LE, z3.Z3_OP_LT)) != holds:
            form = {x: -c for x, c in form.items()}
        form[""] -= strict[kind] if holds else 1 - strict[kind]
        positive.append(form)

    for fact in facts:
        read(fact, True)
    return zero, positive, other


def ranges(forms, names):
    """Bounds (low, high) of the unknowns from forms >= 0, one form at a time. None if one has no value."""
    low, high = dict.fromkeys(names, 0), dict.fromkeys(names)
    for _ in range(12):
        changed = False
        for form in forms:
            # The greatest value of each part. Without one, nothing follows for the others.
            most = {x: (None if high[x] is None else c * high[x]) if c > 0 else c * low[x]
                    for x, c in form.items() if x and c}
            unbounded = [x for x, m in most.items() if m is None]
            if len(unbounded) > 1:
                continue
            total = form[""] + sum(m for m in most.values() if m is not None)
            for x in unbounded or most:
                c, rest = form[x], total - (most[x] or 0)
                if c > 0 and -(rest // c) > low[x]:
                    low[x], changed = -(rest // c), True
                if c < 0 and (high[x] is None or rest // -c < high[x]):
                    high[x], changed = rest // -c, True
                if high[x] is not None and low[x] > high[x]:
                    return None
        if not changed:
            break
    return {x: (low[x], high[x]) for x in names}


class Lattice:
    """The integer solutions of equations: names = V t, where t = U names and some t have a fixed value."""

    def __init__(self, names):
        size = range(len(names))
        self.names, self.fixed = names, {}
        self.U, self.V = ([[int(i == j) for j in size] for i in size] for _ in "UV")

    def row(self, form):
        """A form over the names as coefficients of t and a constant."""
        out, constant = [0] * len(self.names), form[""]
        for x, line in zip(self.names, self.V):
            if c := form.get(x, 0):
                out = [a + c * b for a, b in zip(out, line)]
        for j, value in self.fixed.items():
            constant += out[j] * value
            out[j] = 0
        return out, constant

    def back(self, row):
        """Coefficients of t as coefficients of the names."""
        out = [0] * len(self.names)
        for c, line in zip(row, self.U):
            if c:
                out = [a + c * b for a, b in zip(out, line)]
        return out

    def equation(self, form):
        """Add form = 0. Return whether it has an integer solution."""
        row, constant = self.row(form)
        while True:
            left = sorted((abs(c), j) for j, c in enumerate(row) if c)
            if not left:
                return constant == 0
            _, a = left[0]
            if len(left) == 1:
                self.fixed[a] = -constant // row[a]
                return constant % row[a] == 0
            for _, b in left[1:]:
                k = (2 * row[b] + row[a]) // (2 * row[a])
                row[b] -= k * row[a]
                for line in self.V:
                    line[b] -= k * line[a]
                self.U[a] = [x + k * y for x, y in zip(self.U[a], self.U[b])]


def normal(row):
    """A row as m * key with a primitive key that starts with a positive number."""
    m = gcd(*row) * (1 if next(filter(None, row)) > 0 else -1)
    return m, tuple(c // m for c in row)


def scaled(m, low, high):
    """Bounds of m * x from those of x."""
    low, high = (None if v is None else m * v for v in (low, high))
    return (low, high) if m > 0 else (high, low)


def divided(m, low, high):
    """Bounds of the integer x from those of m * x."""
    if m < 0:
        m, low, high = -m, *scaled(-1, low, high)
    return None if low is None else -(-low // m), None if high is None else high // m


class Bounds(dict):
    """Bounds by primitive row, and the greatest factor with which the row occurs."""

    def __init__(self):
        self.scale = {}

    def add(self, key, low, high):
        """Return whether that says something new."""
        old = l, h = self.get(key, (None, None))
        l = low if l is None else l if low is None else max(l, low)
        h = high if h is None else h if high is None else min(h, high)
        self[key] = l, h
        return (l, h) != old

    def settled(self, key):
        low, high = self.get(key, (None, None))
        return low is not None and high is not None and low >= high


def settled(bounds):
    """A row with at most one possible value, from the bounds of a row or of the sum of two."""
    if key := next(filter(bounds.settled, bounds), None):
        return key
    rows, sums = list(bounds), []
    for i, p in enumerate(rows):
        for q in rows[:i]:
            for a, b in {(a, s * b): 0 for a in (1, bounds.scale[p]) for b in (1, bounds.scale[q]) for s in (1, -1)}:
                row = [a * x + b * y for x, y in zip(p, q)]
                if any(row):
                    m, key = normal(row)
                    # Other sums bound a combination that nothing else speaks about.
                    if abs(m) > 1 or key in bounds:
                        sums.append((p, a, q, b, m, key))
    for _ in range(4):
        changed = False
        for p, a, q, b, m, key in sums:
            (l1, h1), (l2, h2) = scaled(a, *bounds[p]), scaled(b, *bounds[q])
            low, high = divided(m, None if None in (l1, l2) else l1 + l2, None if None in (h1, h2) else h1 + h2)
            if key in bounds or None not in (low, high) and low >= high:
                changed |= bounds.add(key, low, high)
                if bounds.settled(key):
                    return key
        if not changed:
            return None


def combinations(facts, names):
    """Integer combinations of the names, as lists of coefficients, and the one value that each can
    have by the facts and the combinations before it. The last ones have no such value, None."""
    zero, positive, other = comparisons(facts)
    both = zero + [{x: -c for x, c in form.items()} for form in zero]
    lattice, found = Lattice(names), []

    def search():
        if len(positive) + len(names) > ROWS or not all(map(lattice.equation, zero)):
            return
        if (box := ranges(positive + both, names)) is None:
            return
        for x, (low, high) in box.items():
            positive.append({"": -low, x: 1})
            if high is not None:
                positive.append({"": high, x: -1})
        for _ in range(STEPS):
            bounds = Bounds()
            for form in positive:
                row, constant = lattice.row(form)
                if any(row):
                    m, key = normal(row)
                    bounds.add(key, *divided(m, -constant, None))
                    bounds.scale[key] = max(abs(m), bounds.scale.get(key, 1))
                elif constant < 0:
                    return
            if not (key := settled(bounds)):
                break
            low, high = bounds[key]
            row = lattice.back(key)
            found.append((row, low))
            if low > high or not lattice.equation({"": -low, **{x: c for x, c in zip(names, row) if c}}):
                return
        for form in other:
            row, _ = lattice.row(form)
            if any(row) and abs(normal(row)[0]) > 1:
                found.append((lattice.back(normal(row)[1]), None))

    search()
    return found
