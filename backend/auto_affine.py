"""Untrusted synthesis for simultaneous Nat equations. Only the generated
decoder and concrete instruction stream go to the independent checker."""
from fractions import Fraction

UNIT = ("lit", 1)
MAX = 2**256 - 1


def combine(dst, factor, src):
    for key, n in src.items():
        value = dst.get(key, 0) + n * factor
        if value:
            dst[key] = value
        else:
            dst.pop(key, None)


def expand(x, n, row):
    kind, a, *b = x
    if kind == "lit":
        combine(row, n, {UNIT: a})
    elif kind in ("add", "sub"):
        expand(a, n, row)
        expand(b[0], n if kind == "add" else -n, row)
    elif kind == "mul" and (a[0] == "lit" or b[0][0] == "lit"):
        f, t = (a, b[0]) if a[0] == "lit" else (b[0], a)
        expand(t, n * f[1], row)
    else:
        combine(row, n, {x: 1})


def equations(invariants):
    for test in invariants:
        if test[0] == "eq":
            row = {}
            expand(test[1], 1, row)
            expand(test[2], -1, row)
            if row and all(x == UNIT or x[0] == "scalar" for x in row):
                yield row


def eliminate(rows, targets):
    """Exact Gauss-Jordan reduction, with all nonpivot atoms as parameters."""
    rows = [dict(r) for r in rows]
    result = {}
    for key in targets:
        row = next((r for r in rows if key in r), None)
        if row is None:
            continue
        rows.remove(row)
        t = {}
        combine(t, Fraction(-1, row.pop(key)), row)
        for r in [*rows, *result.values()]:
            combine(r, r.pop(key, 0), t)
        result[key] = t
    return result


def render(row):
    plus, minus = [], []
    for atom, n in row.items():
        k = int(abs(n))
        if k != abs(n) or k > MAX:
            raise ValueError("affine solution needs a fractional or oversized coefficient")
        if atom == UNIT:
            term = ("lit", k)
        elif k == 1:
            term = atom
        else:
            term = ("mul", atom, ("lit", k))
        (plus if n > 0 else minus).append(term)

    def total(xs):
        value = xs[0] if xs else ("lit", 0)
        for t in xs[1:]:
            value = "add", value, t
        return value
    return ("sub", total(plus), total(minus)) if minus else total(plus)


def solve(writes, invariants):
    """Solve for the changes to all unknown fields at once. An unchanged
    scalar contributes zero. Nonlinear subterms of known changes are atoms."""
    keys = [("scalar", name) for name, x in writes.items() if x is None]
    if not keys:
        return {}
    # Use distinct symbols for output deltas and entry reads.
    goals = [("delta", k[1]) for k in keys]
    rows = []
    for equation in equations(invariants):
        row = {}
        for name, value in writes.items():
            field = "scalar", name
            if not (c := equation.get(field)):
                continue
            if value is None:
                row["delta", name] = c
            else:
                expand(value, c, row)
                expand(field, -c, row)
        rows.append(row)
    reduced = eliminate(rows, goals)
    missing = [k[1] for k in goals if k not in reduced]
    if missing:
        raise ValueError("no independent affine equation for " + ", ".join(missing))
    result = {}
    for goal in goals:
        name = goal[1]
        row = {("scalar", name): 1}
        combine(row, 1, reduced[goal])
        result[name] = render(row)
    return result


def project(invariants, fixed, groups, choices):
    """Find an integral simultaneous decoder. Leave one physical write in
    each writing method so STATICCALL keeps the same outcome."""
    rows = list(equations(invariants))
    selected = []
    layout = {}
    for name in sorted(choices - fixed):
        if any(g - layout.keys() == {name} for g in groups):
            continue
        trial = selected + [("scalar", name)]
        reduced = eliminate(rows, trial)
        if len(reduced) != len(trial):
            continue
        try:
            proposed = {k[1]: render(v) for k, v in reduced.items()}
        except ValueError:
            # A later pivot can turn a fractional answer into an integral
            # one. Keep looking at other choices with this basis.
            selected = trial
            continue
        if any(not g - proposed.keys() for g in groups):
            continue
        selected, layout = trial, proposed
    return layout
