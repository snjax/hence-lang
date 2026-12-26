"""What the memory holds along one path.

A place is a base term and a distance. Places with different bases are taken as apart, which holds for code that takes
its memory from a free memory pointer. The content is a list of pieces, one after the other:

    bytes                       these bytes
    ("word", t, a, b)           the bytes a to b of the word t
    ("calldata", at, n)         n bytes of the calldata from the place `at`, with n an integer or a term
    ("reply", i, at, n)         the same of the reply of call i
    ("other", what, n)          n bytes nobody knows
"""
from functools import lru_cache

from . import term


def size(p):
    return len(p) if isinstance(p, bytes) else p[3]-p[2] if p[0] == "word" else p[-1]


def part(p, a, n):
    """N bytes of the piece P from its byte A."""
    if isinstance(p, bytes):
        return p[a:a+n]
    if p[0] == "word":
        return "word", p[1], p[2]+a, p[2]+a+n
    if p[0] == "other":
        return "other", p[1] if a == 0 else ("from", p[1], a), n
    return *p[:-2], term.add(p[-2], a), n


def cut(pieces, a, n):
    """N bytes from byte A of pieces with known lengths."""
    out, at = [], 0
    for p in pieces:
        lo, hi = max(a, at), min(a+n, at+size(p))
        if lo < hi:
            out.append(part(p, lo-at, hi-lo))
        at += size(p)
    return out


def tidy(pieces):
    """The same content with constants together, and a part of a word named after the word that its bytes come from."""
    out, names = [], []
    for p in pieces:
        part_of = not isinstance(p, bytes) and p[0] == "word" and p[3]-p[2] < 32 and isinstance(p[1], tuple) and p[1][0] in ("or", "and", "shl", "shr", "sum")
        names += cut(apart(p[1]), p[2], p[3]-p[2]) if part_of else [p]
    for p in names:
        if size(p) == 0:
            continue
        if not isinstance(p, bytes) and p[0] == "word" and isinstance(p[1], int):
            p = p[1].to_bytes(32, "big")[p[2]:p[3]]
        last = out[-1] if out else None
        if isinstance(p, bytes) and isinstance(last, bytes):
            out[-1] = last+p
        elif p[0] == "word" and isinstance(last, tuple) and last[0] == "word" and last[1] == p[1] and last[3] == p[2]:
            out[-1] = "word", p[1], last[2], p[3]
        elif p[0] in ("calldata", "reply") and isinstance(last, tuple) and last[:-2] == p[:-2] and term.add(last[-2], last[-1]) == p[-2]:
            out[-1] = *p[:-2], last[-2], term.add(last[-1], p[-1])
        else:
            out.append(p)
    return tuple(out)


@lru_cache(maxsize=1 << 14)
def apart(t):
    """The 32 bytes of the word T as pieces. Code that copies memory word by word at an odd place puts them together from two words."""
    if isinstance(t, int):
        return (t.to_bytes(32, "big"),)
    whole = (("word", t, 0, 32),)
    if t[0] == "or":
        out, left, right = [], *(list(apart(x)) for x in t[1:])
        while left:         # one of the two has to be zero at every byte
            n = min(size(left[0]), size(right[0]))
            a, b = part(left[0], 0, n), part(right[0], 0, n)
            if isinstance(a, bytes) and isinstance(b, bytes):
                out.append(bytes(x | y for x, y in zip(a, b)))
            elif isinstance(a, bytes) and not any(a):
                out.append(b)
            elif isinstance(b, bytes) and not any(b):
                out.append(a)
            else:
                return whole
            for x in (left, right):
                p = x.pop(0)
                if size(p) > n:
                    x.insert(0, part(p, n, size(p)-n))
        return tidy(out)
    if t[0] == "and" and isinstance(t[1], int):
        kept = t[1].to_bytes(32, "big")
        if all(x in (0, 255) for x in kept):
            out, at = [], 0
            for p in apart(t[2]):
                out += [part(p, i, 1) if kept[at+i] else b"\0" for i in range(size(p))]       # `tidy` puts the bytes together again
                at += size(p)
            return tidy(out)
    s = (t[2], -t[1]) if t[0] == "shr" and isinstance(t[1], int) else term.shifted(t)
    if s and s[1] % 8 == 0 and 0 < abs(s[1]) < 256:
        n, inner = abs(s[1])//8, apart(s[0])
        return tidy([*cut(inner, n, 32-n), bytes(n)] if s[1] > 0 else [bytes(n), *cut(inner, 0, 32-n)])
    return whole


def word(pieces):
    """The word that 32 bytes are."""
    pieces = tidy(pieces)
    if len(pieces) == 1:
        p = pieces[0]
        if isinstance(p, bytes):
            return int.from_bytes(p, "big")
        if p[0] == "word" and p[2] == 0:
            return p[1]
        if p[0] == "calldata":
            return "calldataload", p[1]
        if p[0] == "reply":
            return "replyword", p[1], p[2]
        if p[0] == "other":
            return "unknown", p[1]
    value, place = 0, 256
    for p in pieces:        # zeros and one part of a word are a shifted word
        place -= 8*size(p)
        if isinstance(p, bytes):
            here = int.from_bytes(p, "big")
        elif p[0] == "word":
            here = term.op("and", term.mask(8*size(p)), term.op("shr", 8*(32-p[3]), p[1]))
        elif p[0] == "calldata":
            here = term.op("shr", 256-8*size(p), ("calldataload", p[1]))
        elif p[0] == "reply":
            here = term.op("shr", 256-8*size(p), ("replyword", p[1], p[2]))
        else:
            here = "unknown", p[1]
        value = term.op("or", value, term.op("shl", place, here))
    return value


class Memory:
    def __init__(self, areas=None):
        self.areas = areas or {}     # base -> {distance: piece}
        self.notes = None       # a list for what is read and written, if somebody wants to know

    def copy(self):
        return Memory({b: dict(a) for b, a in self.areas.items()})

    @staticmethod
    def clear(area, at, n):
        """Make room for N bytes at AT. What a piece of unknown length may have lost is unknown afterwards, and never zero."""
        for start in list(area):
            p = area[start]
            m = size(p)
            end = start+m if isinstance(m, int) else None
            if end is not None and end <= at or isinstance(n, int) and start >= at+n:
                continue
            del area[start]
            if start < at:
                area[start] = part(p, 0, at-start)
            if isinstance(n, int) and (end is None or end > at+n):
                rest = max(start, at+n)
                area[rest] = ("other", ("behind", p, rest-start), "?") if end is None else part(p, rest-start, end-rest)

    def write(self, place, pieces):
        base, at = term.split(place)
        area, first = self.areas.setdefault(base, {}), at
        for p in pieces:
            n = size(p)
            if n == 0:
                continue
            self.clear(area, at, n)
            area[at] = p
            if not isinstance(n, int):
                break       # what follows a piece of unknown length has a base of its own
            at += n
        if self.notes is not None and at > first:
            self.notes.append(("wrote", (base, first), at))

    def read(self, place, n):
        """N bytes from PLACE as pieces."""
        base, at = term.split(place)
        area = self.areas.get(base, {})
        if self.notes is not None:
            self.notes.append(("read", (base, at), at+n if isinstance(n, int) else None))
        if not isinstance(n, int):
            p = area.get(at)
            if p is not None and size(p) == n:
                return (p,)
            # a head of known length and then the piece of that length
            out, here = [], at
            while (p := area.get(here)) is not None:
                out.append(p)
                if not isinstance(size(p), int):
                    rest = term.add(n, term.add(here-at, size(p)), -1)
                    if rest == 0:
                        return tidy(out)
                    if isinstance(rest, tuple) or rest < 1 << 32:
                        return tidy(out) + (("other", ("tail", place), rest),)
                    break
                here += size(p)
            return (("other", ("memory", place), n),)
        out, end = [], at+n
        while at < end:
            hit = next(((s, p) for s, p in area.items() if s <= at and (not isinstance(size(p), int) or at < s+size(p))), None)
            if hit:
                s, p = hit
                m = size(p)
                k = min(m-(at-s), end-at) if isinstance(m, int) else end-at
                out.append(part(p, at-s, k))
            else:
                k = min([s-at for s in area if s > at] + [end-at])
                # Memory that nobody has written is zero. At a distance that only the input knows, somebody may have.
                out.append(bytes(k) if base == 0 else ("other", ("memory", term.add(base, at)), k))
            at += k
        return tidy(out)

    def differences(self, other):
        """Where the two hold something else: (base, from, to), without an end if it is unknown."""
        out = set()
        for base in {*self.areas, *other.areas}:
            a, b = self.areas.get(base, {}), other.areas.get(base, {})
            for at in {*a, *b}:
                if a.get(at) != b.get(at):
                    ends = [at+size(x[at]) if isinstance(size(x[at]), int) else None for x in (a, b) if at in x]
                    out.add((base, at, None if None in ends else max(ends)))
        return frozenset(out)


def without(places, base, a, b):
    """PLACES as in `differences`, without the bytes from A to B."""
    out = set()
    for p in places:
        q, x, y = p
        if q != base or y is not None and y <= a or x >= b:
            out.add(p)
            continue
        if x < a:
            out.add((q, x, a))
        if y is None or y > b:
            out.add((q, b, y))
    return frozenset(out)
