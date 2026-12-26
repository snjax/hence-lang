"""Words that the code computes, as terms.

A term is an integer or a tuple with an operation first. Sums have one normal form, so equal pointers are equal terms:
("sum", c, ((t, k), ...)) is c + k*t + ... modulo 2^256. A comparison is always "lt", "slt" or "eq", and "iszero" is its
negation. Where a word is known to have few bits, a mask that keeps them all disappears.
"""
from functools import lru_cache

from ..core.evm import hash_words
from ..core.interp import arithmetic

WORD = 1 << 256
MAX = WORD - 1
TRUTH = "lt", "slt", "eq", "iszero"
WIDTH = {"caller": 160, "self": 160, "origin": 160, "coinbase": 160, "calldatasize": 64,
         "codesize": 64, "returndatasize": 64, "byte": 8, "chainid": 64, "gas": 64, "gaslimit": 64, "extcodesize": 64}


def signed(x):
    return x - WORD if x >> 255 else x


def linear(x):
    """The constant and the rest of a sum."""
    if isinstance(x, int):
        return x, {}
    if x[0] == "sum":
        return x[1], dict(x[2])
    return 0, {x: 1}


TEXTS = {}      # id -> (term, how it is written), for the order of sums


def written(part):
    t, k = part
    if (old := TEXTS.get(id(t))) is None:
        if len(TEXTS) > 1 << 14:
            TEXTS.clear()
        old = TEXTS[id(t)] = t, repr(t)     # T stays alive, so its id stays its own
    return f"({old[1]}, {k})"


def total(c, parts):
    c, parts = c % WORD, {t: k % WORD for t, k in parts.items() if k % WORD}
    if not parts:
        return c
    if not c and len(parts) == 1 and (t := next(iter(parts))) and parts[t] == 1:
        return t
    return "sum", c, tuple(sorted(parts.items(), key=written)) if len(parts) > 1 else tuple(parts.items())


def add(a, b, sign=1):
    c, left = linear(a)
    d, right = linear(b)
    for t, k in right.items():
        left[t] = left.get(t, 0) + sign*k
    return total(c + sign*d, left)


def scale(a, k):
    c, parts = linear(a)
    return total(c*k, {t: n*k for t, n in parts.items()})


def split(x):
    """A place in memory as a base and a distance."""
    c, parts = linear(x)
    return total(0, parts), signed(c)


@lru_cache(maxsize=1 << 16)
def bits(x):
    """No value of X has more bits."""
    if isinstance(x, int):
        return x.bit_length()
    if x[0] in TRUTH:
        return 1
    if x[0] in WIDTH:
        return WIDTH[x[0]]
    if x[0] == "and":
        return min(bits(x[1]), bits(x[2]))
    if x[0] in ("or", "xor"):
        return max(bits(x[1]), bits(x[2]))
    if x[0] == "shr" and isinstance(x[1], int):
        return max(0, bits(x[2]) - x[1])
    if x[0] == "shl" and isinstance(x[1], int):
        return min(256, bits(x[2]) + x[1])
    if x[0] == "div":
        return bits(x[1])
    if x[0] == "mod":
        return min(bits(x[1]), bits(x[2]))
    if (s := shifted(x)):
        return min(256, bits(s[0]) + s[1])
    return 256


def most(x):
    """No value of X is above this number."""
    c, parts = linear(x)
    top = c + sum(k * ((1 << bits(t)) - 1) for t, k in parts.items())
    return top if top < 1 << 256 and all(0 <= k < 1 << 255 for k in (c, *parts.values())) else (1 << bits(x)) - 1


def shifted(x):
    """The word and the distance if X is a word that was shifted to the left."""
    if x[0] == "shl" and isinstance(x[1], int):
        return x[2], x[1]
    if x[0] == "sum" and x[1] == 0 and len(x[2]) == 1 and (k := x[2][0][1]) & (k-1) == 0:
        return x[2][0][0], k.bit_length()-1
    return None


def mask(n):
    return (1 << n) - 1


def low(x):
    """The number of ones if X is 2^n - 1."""
    return x.bit_length() if isinstance(x, int) and x and x & (x+1) == 0 else None


def parts(x):
    """X and all words that it is made of."""
    todo = [x]
    while todo:
        x = todo.pop()
        if isinstance(x, tuple):
            if x and isinstance(x[0], str):
                yield x
            todo += [y for y in x if isinstance(y, tuple)]


ATOMS = {"calldataload", "calldatasize", "replysize", "replyword", "load", "tload", "phi", "unknown", "hashbytes", "hash", "ok", "created", "fixed", "extcodesize", "extcodehash"}


def leaves(x):
    """The words that X is computed from."""
    if isinstance(x, int):
        return set()
    if x[0] in ATOMS or len(x) == 1:
        return {x}
    return set().union(*(leaves(t) for t, _ in x[2])) if x[0] == "sum" else set().union(*(leaves(y) for y in x[1:]))


def negate(x):
    if isinstance(x, int):
        return int(x == 0)
    if x[0] == "iszero" and (isinstance(x[1], tuple) and x[1][0] in TRUTH):
        return x[1]
    if x[0] == "sum" and signed(x[1]) <= 0 and all(signed(k) < 0 for _, k in x[2]):
        return negate(scale(x, MAX))         # -a is zero exactly if a is
    if x[0] == "sum" and len(x[2]) <= 2:     # a difference is zero exactly if both sides are equal
        (t, k), rest = x[2][0], x[2][1:]
        if k in (1, MAX) and all(j in (1, MAX) for _, j in rest):
            other = total(x[1], dict(rest))
            return op("eq", t, scale(other, MAX) if k == 1 else other)
    if x[0] == "xor":
        return op("eq", x[1], x[2])
    if x[0] == "shr" and isinstance(x[1], int):
        return op("lt", x[2], 1 << x[1])
    if x[0] == "and" and isinstance(x[1], int) and not x[1] & 1 and (n := low(x[1] >> (z := (x[1] & -x[1]).bit_length()-1))):
        return op("iszero", op("and", mask(n), op("shr", z, x[2])))     # some bits in the middle of a word
    return "iszero", x


def op(name, *a):
    """The normal form of an operation without effect."""
    known = all(isinstance(x, int) for x in a)
    x, y = (*a, None, None)[:2]
    match name:
        case "add":
            return add(x, y)
        case "sub":
            return add(x, y, -1)
        case "mul":
            if isinstance(x, int):
                return scale(y, x)
            if isinstance(y, int):
                return scale(x, y)
            return "mul", *sorted(a, key=repr)
        case "not":
            return add(MAX, x, -1)
        case "gt":
            return op("lt", y, x)
        case "sgt":
            return op("slt", y, x)
        case "iszero":
            return negate(x)
        case "exp":
            if known:
                return pow(x, y, WORD)
            if isinstance(x, int) and x and x & (x-1) == 0 and bits(y) < 240:   # a power of two: this is how old code shifts
                return op("shl", scale(y, x.bit_length()-1), 1)
            return "exp", x, y
        case "addmod":
            return (x+y) % a[2] if known and a[2] else 0 if known else (name, *a)
        case "sar":
            if known:
                return (signed(y) >> min(x, 256)) % WORD
            return y if x == 0 else (name, *a)
        case "signextend":
            if known:
                n = 8*x+8
                return y if n >= 256 else ((y & mask(n)) ^ (1 << n-1)) - (1 << n-1) & MAX
            return (name, *a)
        case "sdiv" | "smod":
            if known:
                p, q = signed(x), signed(y)
                r = 0 if q == 0 else abs(p)//abs(q) if name == "sdiv" else abs(p) % abs(q)
                return (-r if (p < 0) != (q < 0 and name == "sdiv") else r) % WORD
            return (name, *a)
        case "clz":
            return 256 - x.bit_length() if known else (name, x)
    if known:
        return arithmetic(name, a)
    match name:
        case "div":
            if isinstance(y, int) and y and y & (y-1) == 0:
                return op("shr", y.bit_length()-1, x)
        case "mod":
            if isinstance(y, int) and y and y & (y-1) == 0:
                return op("and", y-1, x)
        case "and" | "or" | "xor":
            if x == y:
                return 0 if name == "xor" else x
            if isinstance(y, int) or not isinstance(x, int) and repr(y) < repr(x):
                x, y = y, x
            if x == 0:
                return 0 if name == "and" else y
            if isinstance(y, tuple) and y[0] == name and isinstance(x, int) and isinstance(y[1], int):
                return op(name, arithmetic(name, (x, y[1])), y[2])
            if name == "or" and isinstance(x, int) and x & mask(bits(y)) == mask(bits(y)):
                return x
            if name == "and":
                if isinstance(x, int):      # only the ones where Y can have some count
                    x &= mask(bits(y))
                    if x == 0 or x == mask(bits(y)):
                        return y if x else 0
                if isinstance(x, int) and isinstance(y, tuple) and y[0] == "or":    # a packed word: what the mask cuts off
                    left, right = op("and", x, y[1]), op("and", x, y[2])
                    if left == 0 or right == 0:
                        return op("or", left, right)
                if isinstance(x, int) and isinstance(y, tuple) and y[0] == "shl" and isinstance(y[1], int):
                    if x & mask(y[1]) == x:
                        return 0
                    if (x >> y[1]) & mask(min(256-y[1], bits(y[2]))) == mask(min(256-y[1], bits(y[2]))):
                        return y
            return name, x, y
        case "shl" | "shr":
            if x == 0 or y == 0:
                return y
            if isinstance(x, int) and x >= 256:
                return 0
            if isinstance(x, int) and isinstance(y, tuple):
                if name == "shl" and x <= 16:
                    return scale(y, 1 << x)
                if y[0] == name and isinstance(y[1], int):
                    return op(name, x+y[1], y[2])
                if name == "shr" and y[0] == "or":
                    return op("or", op(name, x, y[1]), op(name, x, y[2]))
                if name == "shr" and bits(y) <= x:
                    return 0
                if name == "shr" and (s := shifted(y)):     # the bits that the first shift pushes out are lost
                    return op("and", mask(256-x), op("shr", x-s[1], s[0]) if x >= s[1] else op("shl", s[1]-x, s[0]))
                if name == "shr" and y[0] == "and" and isinstance(y[1], int):
                    return op("and", y[1] >> x, op("shr", x, y[2]))
                if name == "shr" and bits(y) <= x:
                    return 0
        case "eq":
            if x == y:
                return 1
            if x == 0 or y == 0:
                return negate(y if x == 0 else x)
            if isinstance(y, int) or not isinstance(x, int) and repr(y) < repr(x):
                x, y = y, x
            return name, x, y
        case "lt":
            if x == y or y == 0:
                return 0
            if x == 0:
                return negate(negate(y))
            if y == 1:
                return negate(x)
            if isinstance(y, int) and y > mask(bits(x)):
                return 1
            if isinstance(x, tuple) and x[0] == "sum" and x[1] == MAX and len(x[2]) == 1 and x[2][0][1] == MAX:     # y > 2^256 - 1 - z
                return op("lt", add(y, x[2][0][0]), y) if isinstance(y, tuple) else op("lt", MAX-y, x[2][0][0])
            if isinstance(x, int):      # a constant stands on the right
                return 0 if x >= mask(bits(y)) else negate(op("lt", y, x+1))
        case "slt":
            # The number of bytes is far below 2^255, so the sign only says which side is larger.
            if isinstance(y, int) and y >> 255 == 0 and isinstance(x, tuple):
                c, parts = linear(x)
                if len(parts) == 1 and next(iter(parts.items())) == (("calldatasize",), 1) and signed(c) < 0:
                    return op("lt", ("calldatasize",), y - signed(c))
            if bits(x) < 256 and bits(y) < 256:
                return op("lt", x, y)
        case "byte":
            if isinstance(x, int):
                return op("and", 255, op("shr", 248-8*x, y)) if x < 32 else 0
    return name, *a


def literal(slot):
    """The number of a slot if it is known, also behind the hash of numbers. Otherwise None."""
    c, parts = linear(slot)
    for x, k in parts.items():
        if x[0] != "hash" or not all(isinstance(y, int) for y in x[1:]):
            return None
        c += k*hash_words(*x[1:])
    return c % WORD


def show(x):
    """A term for people."""
    if isinstance(x, int):
        return str(x) if x < 10**6 else f"2^{x.bit_length()-1}" if x & (x-1) == 0 else hex(x)
    if x[0] == "sum":
        out = [] if not x[1] else [str(signed(x[1])) if abs(signed(x[1])) < 10**6 else show(x[1])]
        for t, k in x[2]:
            out.append(("-" if signed(k) < 0 else "") + ("" if abs(signed(k)) == 1 else f"{show(abs(signed(k)))}*") + show(t))
        return "(" + " + ".join(reversed(out)).replace("+ -", "- ") + ")"
    if not isinstance(x[0], str) or x[0] == "":     # pieces of memory
        return " . ".join("0x"+y.hex() if isinstance(y, bytes) else show(y) for y in x)
    if len(x) == 1:
        return x[0]
    return f"{x[0]}({', '.join(show(y) if isinstance(y, (int, tuple)) and y != () else str(y) for y in x[1:])})"
