"""Untrusted synthesis for simultaneous Nat equations. Only the generated
decoder and concrete instruction stream go to the independent checker."""
from fractions import Fraction
from math import lcm

from backend import auto_quadratic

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


def integral(row):
    return all(n.denominator == 1 for n in row.values())


def ratio(row):
    """For a derived slot the original equation must hold at every step.
    A floor alone cannot prove the equation. The independent checker still
    has to establish exactness on deployment and every successful update."""
    d = lcm(*(n.denominator for n in row.values()))
    if not 1 < d <= MAX:
        raise ValueError("unsupported decoder denominator")
    return ("div", render({x: n * d for x, n in row.items()}), ("lit", d))


def discharge(row, guards):
    """Look for an integral witness by eliminating fractional atoms using
    entry conditions, e.g. x = 3 * (x / 3). Guards stay in the actual code."""
    fractional = [x for x, n in row.items() if n.denominator != 1]
    if not fractional:
        return row
    equations = []
    for test in guards:
        if test[0] == "eq":
            known = {}
            expand(test[1], 1, known)
            expand(test[2], -1, known)
            equations.append(known)
    updated = row.copy()
    for atom, expression in eliminate(equations, fractional).items():
        combine(updated, updated.pop(atom, 0), expression)
    return updated if integral(updated) else row


def post(row, writes):
    """Express a linear form in entry values and unresolved post-variables."""
    if writes is None:
        return row
    result = {}
    for key, n in row.items():
        x = writes.get(key[1], key)
        if x is None:
            result["next", key[1]] = n
        else:
            expand(x, n, result)
    return result


def bounds(invariants, writes):
    """Inclusive constraints a.x + b <= 0, retaining the tightest b.
    A Nat-valued difference in the input is partial. As for equations,
    the prover still checks definedness against the original AST."""
    limits = {}
    for op, x, y in invariants:
        if op not in ("le", "lt"):
            continue
        row = {}
        expand(x, 1, row)
        expand(y, -1, row)
        if any(key != UNIT and key[0] != "scalar" for key in row):
            continue
        row = post(row, writes)
        constant = row.pop(UNIT, 0) + (op == "lt")
        key = frozenset(row.items())
        limits[key] = max(limits.get(key, constant), constant)
    return limits


def paired(limits, keys):
    """d*q <= F and F <= d*q+k, with 0 <= k < d, determine q
    whenever F mentions no other target. Use these known quotients
    to resolve chains of dependent fields in the same transition."""
    floors = {}
    edges = {}
    for plane, offset in limits.items():
        # Hash order must never influence generated arithmetic or bytecode.
        row = dict(sorted(plane))
        unknown = keys.intersection(row)
        if len(row) == len(unknown) == 2 and not offset:
            # d*dst <= src < d*(dst+1). Neither field is an entry read.
            src, dst = sorted(row, key=row.get)
            d = row[dst]
            if row[src] == -1 and 1 < d <= MAX:
                opposite = frozenset(((src, 1), (dst, -d)))
                if limits.get(opposite) == 1 - d:
                    edges.setdefault(src, []).append((dst, d))
            continue
        if len(unknown) != 1:
            continue
        q, = unknown
        d = row[q]
        if not 1 <= d <= MAX:
            continue
        opposite = limits.get(frozenset((k, -n) for k, n in plane))
        if opposite is None or not 0 <= -offset - opposite < d:
            continue
        if offset:
            row[UNIT] = offset
        if d == 1:
            yield row
        else:
            numerator = render({k: -n for k, n in row.items() if k != q})
            floors.setdefault(q, (numerator, d))
            yield {q: 1, ("div", numerator, ("lit", d)): -1}

    # floor(floor(n/a)/b) = floor(n/(a*b)) for positive integer widths.
    # Only start at independently determined fields. Each new pivot has
    # physical inputs only, so projection needs no recursive decoder.
    pending = list(floors)
    while pending:
        src = pending.pop()
        numerator, width = floors[src]
        for dst, d in edges.get(src, ()):
            if dst in floors:
                continue
            # A combined denominator may exceed the width of a PUSH32.
            if width * d > MAX:
                term, factor = ("div", numerator, ("lit", width)), d
            else:
                term, factor = numerator, width * d
            floors[dst] = term, factor
            pending.append(dst)
            yield {dst: 1, ("div", term, ("lit", factor)): -1}


def complete(rows, targets, invariants, writes=None):
    """Add pivots from narrow intervals. After eliminating the other goals,
    lo <= r <= hi < lo + d turns d*q = F - r into q = (F-lo)/d over Nat,
    and d*q = F + r into q = (F+hi)/d. In both cases the remainder after
    division is between zero and d-1. The original row recovers r. No new
    premise is passed to the checker. F must contain only known inputs."""
    keys = set(targets)
    if len(eliminate(rows, targets)) == len(targets):
        return rows
    limits = bounds(invariants, writes)
    rows += list(paired(limits, keys))
    for r in targets:
        upper = limits.get(frozenset([(r, 1)]))
        if upper is None:
            continue
        lo = max(0, limits.get(frozenset([(r, -1)]), 0))
        hi = -upper
        for q, eq in eliminate(rows, [k for k in targets if k != r]).items():
            factor = eq.get(r)
            if not factor or abs(factor.numerator) != 1 or keys.intersection(eq) != {r}:
                continue
            d = factor.denominator
            if not (1 < d <= MAX and lo <= hi < lo + d):
                continue
            numerator = {k: n * d for k, n in eq.items() if k != r}
            combine(numerator, -lo if factor < 0 else hi, {UNIT: 1})
            if not integral(numerator):
                continue
            term = ("div", render(numerator), ("lit", d))
            rows = rows + [{q: 1, term: -1}]
            break
    return rows


def expression(poly, writes, shared=None):
    """Substitute only known post-values. Multiply entry expressions as
    written, without multiplying out the terms of each proposed update."""
    row = {}
    for names, n in poly.items():
        term = UNIT
        for name in names:
            value = writes.get(name, ("scalar", name))
            if value is None:
                return None
            term = value if term == UNIT else ("mul", term, value)
        expand(term, n, row)
    if shared is not None and shared[0] == "add":
        # A ceiling often has the shape (N + D - 1) / D. Preserve the
        # common D in the numerator DAG so the stack planner can DUP it.
        # Only regroup terms on the positive side of the same subtraction.
        terms = {}
        expand(shared, 1, terms)
        if terms and all(row.get(k, 0) >= v > 0 for k, v in terms.items()):
            combine(row, -1, terms)
            row[shared] = 1
    return render(row)


def quotients(writes, invariants, goals):
    constraints = list(auto_quadratic.constraints(invariants, writes))
    for key in goals:
        for upper, coefficient in auto_quadratic.bands(constraints, key[1]):
            d = expression(coefficient, writes)
            n = expression(upper, writes, d)
            if n is not None and d is not None:
                yield key, n, d
                break


def absolute(writes, invariants, guards):
    """Resolve an underdetermined delta system using bounds on the final
    fields. Keep post-state variables distinct from all entry reads."""
    goals = [("next", k) for k, v in writes.items() if v is None]
    rows = [post(eq, writes) for eq in equations(invariants)]
    rows = complete(rows, goals, invariants, writes)
    reduced = eliminate(rows, goals)
    if len(reduced) != len(goals):
        rows.extend({key: 1, ("div", n, d): -1} for key, n, d in quotients(writes, invariants, goals))
        reduced = eliminate(rows, goals)
    missing = [k[1] for k in goals if k not in reduced]
    if missing:
        names = ", ".join(map(str, missing))
        raise ValueError("no independent affine equation or matching quotient bounds for " + names)
    return {k[1]: render(discharge(v, guards)) for k, v in reduced.items()}


def delta_equations(invariants, totals, writes):
    """Only the *change* of a bank total is local to the written keys.
    Alias splitting has grouped owners before this step. The remaining
    balances cancel, so this row is never an absolute constraint or guard.
    """
    yield from equations(invariants)
    for field, total in totals:
        row = {}
        expand(total, -1, row)
        if any(k != UNIT and (k[0] != "scalar" or not isinstance(k[1], str)) for k in row):
            continue
        for key in writes:
            if isinstance(key, tuple) and key[:2] == ("field", field):
                row["scalar", key] = 1
        yield row


def solve(writes, invariants, guards=(), *, totals=()):
    """Solve for the changes to all unknown fields at once. An unchanged
    scalar contributes zero. Nonlinear subterms of known changes are atoms."""
    keys = [("scalar", name) for name, x in writes.items() if x is None]
    if not keys:
        return {}
    # Use distinct symbols for output deltas and entry reads.
    goals = [("delta", k[1]) for k in keys]
    rows = []
    for equation in delta_equations(invariants, totals, writes):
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
    if len(reduced) != len(goals):
        return absolute(writes, invariants, guards)
    result = {}
    for goal in goals:
        name = goal[1]
        change = discharge(reduced[goal], guards)
        if not integral(change):
            # Replacing a total outright can leave old_total/d in the
            # delta system. Solve on post-values before giving up.
            return absolute(writes, invariants, guards)
        row = {("scalar", name): 1}
        combine(row, 1, change)
        result[name] = render(row)
    return result


def project(invariants, fixed, groups, choices, exact=()):
    """Find a simultaneous Nat decoder. Leave one physical write in
    each writing method so STATICCALL keeps the same outcome."""
    candidates = sorted(choices - fixed)
    targets = [("scalar", name) for name in candidates]
    rows = complete(list(equations(invariants)), targets, invariants)
    selected = []
    layout = {}
    for name in candidates:
        if any(g - layout.keys() == {name} for g in groups):
            continue
        trial = selected + [("scalar", name)]
        reduced = eliminate(rows, trial)
        if len(reduced) != len(trial):
            continue
        try:
            proposed = {k[1]: ratio(v) if k[1] in exact and not integral(v) else render(v)
                        for k, v in reduced.items()}
        except ValueError:
            # A later pivot can turn a fractional answer into an integral
            # one. Keep looking at other choices with this basis.
            selected = trial
            continue
        if any(not g - proposed.keys() for g in groups):
            continue
        selected, layout = trial, proposed
    # A variable-width floor band can also reconstruct a field. Use
    # only physical leaves (no cascaded decoders), and only when every
    # update of this field has already admitted a post-state witness.
    # The independent verifier must still prove positivity, the two band
    # inequalities, and equality to the decoded field for all outcomes.
    goals = [key for key in targets if key[1] in exact and key[1] not in layout]
    if not goals:
        return layout
    for key, n, d in quotients(dict.fromkeys(candidates), invariants, goals):
        name = key[1]
        if any(g - layout.keys() == {name} for g in groups):
            continue
        if any(depends_on(x, key) for x in layout.values()):
            continue
        if n[0] == "scalar" and positive_divisor(d, invariants):
            layout[name] = "div", n, d
    return layout


def depends_on(x, key):
    return x == key or len(x) == 3 and (depends_on(x[1], key) or depends_on(x[2], key))


def positive_divisor(d, invariants):
    if d[0] == "scalar":
        return ("lt", ("lit", 0), d) in invariants
    if d[0] == "add":
        return any(x[0] == "lit" and x[1] > 0 for x in d[1:]) and any(
            x[0] == "scalar" for x in d[1:])
    return False
