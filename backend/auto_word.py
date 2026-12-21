"""Propose ABI range checks for Nat outputs.

A result which cannot be represented in one word fails *after* evaluation.
Only descend through operators for which the result dominates the operand.
For example (x + y) / 2 may fit even if x + y does not. Rejecting the
intermediate sum there would change the DSL. All emitted and omitted guards
are replayed against the original expression on both exits.
"""

from scripts.auto_ast import nat_step

MAX = (1 << 256) - 1


def constants(t, *, guarded=False):
    """Keep guard inputs defined. Return values can reuse earlier checks."""
    if len(t) != 3:
        return t
    op, x, y = t
    x, y = constants(x, guarded=guarded), constants(y, guarded=guarded)
    if (op == "sub" and x[0] == "add" and x[2][0] == y[0] == "lit"
            and x[2][1] >= y[1]):
        # x*y + d - 1 and x*y + (d-1) have identical definedness for d>0.
        return nat_step("add", x[1], ("lit", x[2][1] - y[1]), guarded=guarded)
    return nat_step(op, x, y, guarded=guarded)


def upper(t, bounds):
    """Inclusive cap. MAX+1 is the sentinel for an unknown large Nat."""
    op, x, *args = t
    cap = bounds.get(t, MAX + 1)
    if op == "lit":
        return min(x, cap)
    if not args:
        return min(MAX, cap)
    y, = args
    if op in ("add", "mul"):
        cap = min(cap, bounds.get((op, y, x), MAX + 1))
    if op == "div" and y[0] == "lit" and y[1] and x[0] == "mul":
        # A quotient can have a tight word bound even when its numerator
        # is wider. Retain 512 bits here: this avoids a spurious ABI
        # overflow test when adding several small fractions.
        a, b = upper(x[1], bounds), upper(x[2], bounds)
        limit = min(bounds.get(x, MAX + 1), bounds.get(("mul", x[2], x[1]), MAX + 1))
        if max(a, b) <= MAX:
            product = a*b
            if limit <= MAX:
                product = min(product, limit)
            return min(cap, product // y[1])
        return min(cap, limit // y[1] if limit <= MAX else limit)
    a = upper(x, bounds)
    if op == "mod" and (n := upper(y, bounds)):
        return min(a, n - 1, cap)
    if op == "sub":
        return min(cap, max(0, a - y[1]) if a <= MAX and y[0] == "lit" else a)
    if op == "div":
        return min(cap, a // y[1] if a <= MAX and y[0] == "lit" and y[1] else a)
    b = upper(y, bounds)
    if op == "add":
        return min(cap, a + b)
    if op == "mul":
        return min(cap, a * b)
    return cap


def ranges(premises):
    """Use guards already known on this exit, including reserve headroom."""
    premises = tuple(map(constants, premises))
    env = {}

    def tighten(t, n):
        if not 0 <= n < env.get(t, MAX + 1):
            return
        env[t] = n
        if t[0] == "add":
            tighten(t[1], n)
            tighten(t[2], n)
        if t[0] == "mul":
            _, x, y = t
            if x[0] == "lit":
                x, y = y, x
            if y[0] == "lit" and y[1]:
                tighten(x, n // y[1])

    def limit(x, y, strict):
        n = upper(y, env)
        if n <= MAX:
            tighten(x, n - strict)
        # x <= cap - held bounds both commutations of the sum at once.
        if y[0] == "sub" and (n := upper(y[1], env)) <= MAX:
            tighten(("add", x, y[2]), n - strict)

    # Descending or cyclic premises need not reach a fixed point. Stop
    # early and leave any remaining tests in the candidate code.
    for _ in range(min(8, len(premises) + 1)):
        old = env.copy()
        for op, x, y in premises:
            if op in ("le", "lt", "eq"):
                limit(x, y, op == "lt")
                if op == "eq":
                    limit(y, x, False)
        if env == old:
            break
    return env


def rate(t, bounds, premises):
    """Find (x*k+b)/d where x and (x%d)*k+b each fit one word."""
    if t[0] != "div" or (t[2][0] == "lit" and not 1 <= t[2][1] <= MAX):
        return
    _, body, d = t
    b = 0
    if body[0] == "add":
        _, body, bonus = body
        if body[0] == "lit":
            body, bonus = bonus, body
        if bonus[0] != "lit":
            return
        b = bonus[1]
    if body[0] != "mul":
        return
    _, x, k = body
    if x[0] == "lit":
        x, k = k, x
    for value, multiplier in ((x, k), (k, x)):
        n = upper(multiplier, bounds)
        if d[0] != "lit":
            # The original division still checks d != 0 before MOD.
            # A bounded divisor and k <= d suffice for a dynamic rate.
            if b or not any((op, multiplier, d) in premises for op in ("le", "lt", "eq")):
                continue
        elif multiplier[0] == "lit":
            if not 0 < multiplier[1] <= MAX:
                continue
        elif n > d[1] or b >= d[1]:
            continue
        if upper(value, bounds) <= MAX and (upper(d, bounds)-1)*n+b <= MAX:
            return value, multiplier, b, d


def limbs(t, bounds):
    """Expand both factors when neither can safely multiply the residue.

    For x = q*d+r, y = p*d+s and 0 <= b < d,
    floor((x*y+b)/d) = q*y + (p*r + floor((r*s+b)/d)).
    The parenthesized term is floor((r*y+b)/d), hence no larger than y.
    """
    if t[0] != "div":
        return
    _, body, d = t
    bias = None
    if body[0] == "add":
        _, body, bias = body
        if bias[0] == "mul":
            body, bias = bias, body
        if d[0] != "lit" or bias[0] != "lit" or bias[1] >= d[1]:
            return
    if body[0] != "mul":
        return
    _, x, y = body
    if not 2 <= upper(d, bounds) <= 2**128:
        return
    if upper(t[1], bounds) <= MAX or max(upper(x, bounds), upper(y, bounds)) > MAX:
        return
    if x[0] == "lit" or y[0] == "lit":
        return
    q, r = ("div", x, d), ("mod", x, d)
    p, s = ("div", y, d), ("mod", y, d)
    residue = "mul", r, s
    if bias:
        residue = "add", bias, residue
    return ("mul", q, y), ("add", ("mul", p, r), ("div", residue, d))


def scaled_debit(test, premises):
    """Check k*x <= balance as x <= balance/k before computing k*x.

    A successful comparison then bounds the original debit by the balance.
    Keep bounded products direct and leave the ABI overflow guard intact.
    """
    if test[0] != "le" or test[1][0] != "mul" or test[2] == ("lit", MAX):
        return test
    _, debit, balance = test
    _, x, k = debit
    if x[0] == "lit":
        x, k = k, x
    if k[0] == "lit" and 1 < k[1] <= MAX:
        bounds = ranges(premises)
        if upper(debit, bounds) > MAX >= max(upper(x, bounds), upper(balance, bounds)):
            return "le", x, ("div", balance, k)
    return test


def storage_bounds(result, premises):
    """Bounds on a final word *after* checking partial subexpressions.

    (a - n) + n = a on this branch. Its debit remains mandatory. Reuse
    the return-value lowering only for operations it can cover and retain
    an explicit test for other quotients. Lean checks every candidate.
    """
    while result[0] == "add":
        _, x, y = result
        if y[0] == "sub" and y[2] == x:
            x, y = y, x
        if x[0] != "sub" or x[2] != y:
            break
        result = x[1]
    bounds = ranges(premises)
    if upper(result, bounds) <= MAX:
        return
    if result[0] == "add":
        yield from checks(result, premises)
        return
    if result[0] == "div":
        if rate(result, bounds, premises) or limbs(result, bounds):
            yield from checks(result, premises)
            return
        _, numerator, d = result
        if (numerator[0] == "add" and d[0] == "lit" and d[1] >= 2
                and all(upper(x, bounds) <= MAX for x in numerator[1:])):
            return
    yield "le", result, ("lit", MAX)


def pair(t):
    """Static ABI tuple decoded by the DSL as high * 2^256 + low."""
    match t:
        case ("add", ("mul", ("arg", i) as hi, ("lit", base)), ("arg", j) as lo) if base == MAX + 1 and j == i+1:
            return hi, lo


def checks(result, premises):
    if parts := pair(result):
        yield "le", parts[0], ("lit", 0)
        return
    if result[0] not in ("add", "mul", "div"):
        return
    bounds = ranges(premises)

    def descend(t):
        if t[0] == "div" and (terms := rate(t, bounds, premises)):
            x, k, b, d = terms
            if k[0] != "lit" or d[0] != "lit":
                return  # k <= d and b < d imply floor((x*k+b)/d) <= x.
            cap = ((MAX+1)*d[1] - 1 - b) // k[1]
            if upper(x, bounds) > cap:
                yield "le", x, ("lit", cap)
            return
        if t[0] == "div" and (parts := limbs(t, bounds)):
            head, carry = parts
            yield "le", head, ("lit", MAX)
            yield "le", head, ("sub", ("lit", MAX), carry)
            return
        if t[0] not in ("add", "mul") or upper(t, bounds) <= MAX:
            return
        # Pull the ABI bound through a chain of literal coefficients.
        # (x + a) * k + b <= MAX has a single threshold on x. This is
        # valid also for nested x, whose own word safety is checked first.
        base, scale, bias = t, 1, 0
        while base[0] in ("add", "mul"):
            op, x, y = base
            if x[0] == "lit":
                x, y = y, x
            if y[0] != "lit":
                break
            if op == "add":
                bias = min(MAX + 1, bias + scale * y[1])
            else:
                scale = min(MAX + 1, scale * y[1])
            base = x

        if base != t:
            if bias > MAX:
                yield "le", ("lit", 1), ("lit", 0)
                return
            if not scale:
                return
            yield from descend(base)
            if scale == 1:
                if bias:
                    yield "le", base, ("sub", ("lit", MAX), ("lit", bias))
            elif scale == 2 and not bias:
                yield "le", base, ("sub", ("lit", MAX), base)
            else:
                yield "le", base, ("lit", (MAX - bias) // scale)
        elif t[0] == "add":
            _, x, y = t
            yield from descend(x)
            yield from descend(y)
            # The backend recognizes MAX - y as NOT(y).
            yield "le", x, ("sub", ("lit", MAX), y)

        elif t[0] == "mul":
            # Either factor may be zero. Do not reject an oversized child
            # solely on the strength of this product's output bound.
            yield "le", t, ("lit", MAX)

    yield from descend(result)


def quotient(t, premises):
    """Divide a wide product or sum without ever materializing it.

    Split both inputs into quotient and remainder. The partial quotients
    sum to at most 2*floor(MAX/d) and the carry numerator to 2*(d-1).
    Preserve the direct ADD/DIV if the premises already imply it is safe.
    """
    if t[0] in ("add", "sub", "lt", "le", "eq", "ne"):
        return t[0], quotient(t[1], premises), quotient(t[2], premises)
    if t[0] != "div" or t[1][0] not in ("add", "mul"):
        return t
    _, total, d = t
    bounds = ranges(premises)
    if upper(total, bounds) <= MAX:
        return t
    if terms := rate(t, bounds, premises):
        # Quotient times k is bounded by the final result. Only the
        # remainder is multiplied before division in the carry term.
        x, k, b, _ = terms
        part = "mul", ("div", x, d), k
        rem = "mul", ("mod", x, d), k
        if b:
            rem = "add", rem, ("lit", b)
        return "add", part, ("div", rem, d)
    if parts := limbs(t, bounds):
        # The dispatch may visit this expression earlier in a typed guard
        # or its failure payload, before the ABI range checks have run.
        head, carry = parts
        if (("le", head, ("lit", MAX)) in premises and
                ("le", head, ("sub", ("lit", MAX), carry)) in premises):
            return "add", *parts
        return t
    if total[0] != "add" or d[0] != "lit" or not 2 <= d[1] <= 2**255:
        return t
    _, x, y = total
    if max(upper(x, bounds), upper(y, bounds)) > MAX:
        return t
    parts = ("add", ("div", x, d), ("div", y, d))
    carry = ("div", ("add", ("mod", x, d), ("mod", y, d)), d)
    return "add", parts, carry
