"""Products of two words and what code does with them, although the machine has no longer numbers.

The high word of a * b is `mulmod(a, b, 2^256 - 1) - a*b - (mulmod < a*b)`. The quotient of the whole product by a word is a long
formula with the inverse of an odd number, and every library has a version of its own. Here it is recognised by its values, not by
its shape: a word that is `a * b / d` for many numbers of all sizes is called that. This is a guess, as everything in a draft. The
comparison with the code tests it, and only the proof of the bytecode counts.
"""
import random
from functools import lru_cache

from . import term
from .term import MAX, WORD, op

TRIES, ENOUGH = 400, 12


def products(x):
    """The operations mulmod in X, each one once."""
    todo, seen, out = [x], set(), []
    while todo:
        x = todo.pop()
        if isinstance(x, tuple) and id(x) not in seen:
            seen.add(id(x))
            if x and x[0] == "mulmod" and x not in out:
                out.append(x)
            todo += x
    return out


def value(x, given):
    """The word X for these values of its leaves. Parts that stand in many places are computed once."""
    known = {}

    def go(x):
        if isinstance(x, int):
            return x
        if id(x) not in known:
            known[id(x)] = given[x] if x in given else (x[1] + sum(go(t)*k for t, k in x[2])) % WORD if x[0] == "sum" else op(x[0], *map(go, x[1:]))
        return known[id(x)]
    return go(x)


@lru_cache(maxsize=1 << 12)
def high(x):
    """(a, b, sign) if X is the high word of a * b, or its negative."""
    if isinstance(x, tuple) and x[0] == "sum" and len(x[2]) <= 4:
        for y in products(x):
            if y[3] == MAX:
                low = op("mul", y[1], y[2])
                word = op("sub", op("sub", y, low), op("lt", y, low))
                if x == word:
                    return y[1], y[2], 1
                if x == op("sub", 0, word):
                    return y[1], y[2], -1
    return None


@lru_cache(maxsize=1 << 12)
def quotient(x):
    """(a, b, d) if X is a * b / d wherever this is a word and a * b is none."""
    if isinstance(x, int) or x[0] not in ("mul", "sum", "or"):
        return None
    for y in products(x):
        if y[3] == MAX:
            continue
        leaves, chance, good = sorted(term.leaves(x) | term.leaves(y), key=repr), random.Random(1), 0
        for _ in range(TRIES):
            given = {t: chance.getrandbits(chance.choice((8, 64, 128, 200, 255, 256))) >> chance.randrange(8) for t in leaves}
            a, b, d = (value(t, given) for t in y[1:])
            if not a*b >> 256 < d or a*b < WORD:
                continue
            if value(x, given) != a*b//d:
                break
            good += 1
        else:
            if good >= ENOUGH:
                return y[1:]
    return None
