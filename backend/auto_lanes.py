"""Propose one storage key for a pair of bounded Nat scalars.

The plan carries the exact partition, not assumptions on calls. All decoder
uses, word bounds and effects are rechecked from the installed bytecode.
"""
from scripts.auto_pack import Pair


def limits(invariants):
    bounds = {}
    for op, x, *ys in invariants:
        if op not in ("le", "lt", "eq"):
            continue
        y, = ys
        for a, b in ((x, y), (y, x)) if op == "eq" else ((x, y),):
            if a[0] == "scalar" and b[0] == "lit":
                r = bounds.setdefault(a[1], [0, 2**256])
                r[1] = min(r[1], b[1] - (op == "lt"))
            if a[0] == "lit" and b[0] == "scalar":
                r = bounds.setdefault(b[1], [0, 2**256])
                r[0] = max(r[0], a[1] + (op == "lt"))
    return bounds


def choose(names, invariants, fixed=()):
    """Keep prior partitions unchanged, even if the fields were reordered."""
    ranges = limits(invariants)

    def fits(p):
        if p.low not in names or p.high not in names or p.low not in ranges or p.high not in ranges:
            return False
        a, b = ranges[p.low]
        c, d = ranges[p.high]
        return (0 <= a <= b < p.radix and p.bias <= c <= d < 2**256
                and d - p.bias < 1 << (256 - p.bits))

    if fixed:
        if not all(fits(p) for p in fixed):
            raise ValueError("invariant bounds no longer fit the previous packed layout")
        return fixed

    # Prefer to put strictly positive fields above the split. An initial
    # lower bound in that lane then requires no storage at deployment.
    free = [k for k in names if k in ranges and 0 <= ranges[k][0] <= ranges[k][1] < 2**256]
    free.sort(key=lambda k: (ranges[k][0] != 0, ranges[k][1]))
    pairs = []
    while len(free) >= 2:
        x = free.pop(0)
        w = max(1, ranges[x][1].bit_length())
        if w >= 256:
            continue
        for y in reversed(free):
            p = Pair(x, y, w, ranges[y][0])
            if fits(p):
                pairs.append(p)
                free.remove(y)
                break
    if not pairs:
        raise ValueError("packing requires two scalar bounds fitting one word")
    return tuple(pairs)


def decoders(derived, packing):
    """Raw word leaves must not recurse back through the logical decoder."""
    data = dict(derived)
    for p in packing:
        word = ("word", p.low)
        data[p.low] = "mod", word, ("lit", p.radix)
        q = "div", word, ("lit", p.radix)
        data[p.high] = ("add", q, ("lit", p.bias)) if p.bias else q
    return data


def merge(writes, packing):
    """Combine simultaneous field effects, including a single-lane change."""
    for p in packing:
        if p.low not in writes and p.high not in writes:
            continue
        x, y = ("scalar", p.low), ("scalar", p.high)
        a = writes.get(p.low, x)
        b = writes.pop(p.high, y)
        # P + dx + radix * dy. Nonnegative increments only. Lean proves
        # absence of cross-lane carry from actual guards and invariants.
        if all(t == base or (t[0] == "add" and t[1] == base) for t, base in ((a, x), (b, y))):
            val = ("word", p.low)
            if a != x:
                val = "add", val, a[2]
            if b != y:
                val = "add", val, ("mul", ("lit", p.radix), b[2])
        else:
            high = ("sub", b, ("lit", p.bias)) if p.bias else b
            val = "add", a, ("mul", ("lit", p.radix), high)
        writes[p.low] = val
