"""Find quotient witnesses in narrow quadratic bands over the final state.

Only an untrusted synthesis heuristic. The proof generator knows neither
these polynomials nor the result of this search. It checks both inequalities
from the source against the execution of the proposed byte sequence.
"""

LIMIT = 256  # cap expansion of products of large sums in this optional search


def add(row, sign, other):
    for key, n in other.items():
        value = row.get(key, 0) + sign * n
        if value:
            row[key] = value
        else:
            row.pop(key, None)


def polynomial(t):
    """A sparse map from (), (field,) or (field, field) to a coefficient."""
    kind, a, *rest = t
    if kind == "lit":
        return {(): a} if a else {}
    if kind == "scalar":
        return {(a,): 1}
    if kind not in ("add", "sub", "mul"):
        return None
    x, y = polynomial(a), polynomial(rest[0])
    if x is None or y is None:
        return None
    if kind != "mul":
        add(x, 1 if kind == "add" else -1, y)
        return x if len(x) <= LIMIT else None
    if len(x) * len(y) > LIMIT:
        return None
    row = {}
    for u, m in x.items():
        for v, n in y.items():
            if len(u) + len(v) > 2:
                return None
            add(row, m, {tuple(sorted(u + v)): n})
    return row


def constraints(invariants, writes):
    """Coalesce known fields with identical right sides, per method path.
    Never merge two unknowns, even if they are constrained by the same rows."""
    known = {}
    representatives = {k: known.setdefault(rhs, k)
                       for k, rhs in writes.items() if rhs is not None}
    for op, x, y in invariants:
        if op not in ("lt", "le"):
            continue
        row, rhs = polynomial(x), polynomial(y)
        if row is not None and rhs is not None:
            add(row, -1, rhs)
            if op == "lt":
                add(row, 1, {(): 1})
            normalized = {}
            for factors, k in row.items():
                names = tuple(sorted(representatives.get(t, t) for t in factors))
                add(normalized, k, {names: 1})
            yield normalized


def bands(rows, goal):
    """D*q <= N and N-D+1 <= D*q uniquely determine q for positive D.
    Match normalized *post*-state polynomials before substituting updates.
    Require a nonconstant denominator with nonnegative coefficients.
    The two limits are inconsistent when D = 0, so the verifier must
    exclude that case on every successful path.
    """
    lowers, uppers = set(), []
    for row in rows:
        d, rest = {}, {}
        for key, k in row.items():
            if goal in key:
                factors = tuple(t for t in key if t != goal)
                if len(factors) != len(key) - 1:
                    break  # squared goal
                d[factors] = k
            else:
                rest[key] = k
        else:
            if not d.keys() - {()}:  # constant divisors use the affine solver
                continue
            if all(k < 0 for k in d.values()):
                lowers.add((frozenset((t, -k) for t, k in d.items()), frozenset(rest.items())))
            elif all(k > 0 for k in d.values()):
                uppers.append((d, {t: -k for t, k in rest.items()}))
    for d, n in uppers:
        need = n.copy()
        add(need, -1, d)
        add(need, 1, {(): 1})
        if (frozenset(d.items()), frozenset(need.items())) in lowers:
            yield n, d
