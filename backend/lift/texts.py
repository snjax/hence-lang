"""Methods that get or keep texts.

Compilers copy a text in loops, each version in its own way, and Solidity has a short and a long form for it in the storage. Nothing of
that is recognised here. The code is walked again with texts of fixed lengths and unknown contents. Then every loop has a known number
of rounds, and what is stored, hashed, logged or given back are bytes that can be compared with the contents of the arguments. This is
done for several lengths, and only what comes out the same for all of them goes into the draft."""
import hashlib
import random

from .term import WORD, op

LENGTHS = (5, 31, 32, 40, 64, 33, 1)
MOST = 4096         # a text that may be longer than this has no limit that anybody meant


def words(n):
    return (n+31)//32


def coded(content, apart):
    """The words of a text in the storage: the first one, and the others by their number. With APART the length has a word of its own."""
    rest = {i: int.from_bytes(content[32*i:32*i+32].ljust(32, b"\0"), "big") for i in range(words(len(content)))}
    if apart:
        return len(content), rest
    return (int.from_bytes(content.ljust(31, b"\0")+bytes([2*len(content)]), "big"), {}) if len(content) < 32 else (2*len(content)+1, rest)


class Sample:
    """Contents for all unknown words. FIND gives the rows of the storage and the keys for a slot."""
    def __init__(self, case, seed, find):
        self.case, self.seed, self.find = case, seed, find
        draw = random.Random(seed)
        data = bytearray(draw.randbytes(case.end))
        for at, x in case.words.items():
            if at != "size":
                data[at:at+32] = x.to_bytes(32, "big")
        self.args = {}
        for name, (at, n) in case.places.items():
            data[at+n:at+32*words(n)] = bytes(32*words(n)-n)
            self.args[name] = bytes(data[at:at+n])
        self.data, self.kept = bytes(data), {name: draw.randbytes(n) for name, n in case.kept.items()}

    def leaf(self, t):
        return int.from_bytes(hashlib.sha256(f"{self.seed} {t}".encode()).digest(), "big")

    def number(self, t):
        if isinstance(t, int):
            return t
        if t[0] == "calldataload":
            at = self.number(t[1])
            return int.from_bytes(self.data[at:at+32].ljust(32, b"\0"), "big") if at <= len(self.data) else 0
        if t[0] == "sum":
            return (t[1]+sum(self.number(x)*k for x, k in t[2])) % WORD
        if t[0] == "load":
            found, keys = self.find(t[2])
            if found and found[0].get("of") in self.kept:
                i = self.number(keys[-1])
                return int.from_bytes(self.kept[found[0]["of"]][32*i:32*i+32].ljust(32, b"\0"), "big")
            return self.leaf(t)
        x = op(t[0], *(self.number(y) if isinstance(y, (int, tuple)) else y for y in t[1:])) if t[0] in ("and", "or", "xor", "not", "shl", "shr", "mul", "div", "mod", "byte") else t
        return x if isinstance(x, int) else self.leaf(t)

    def bytes(self, pieces):
        """The bytes of these pieces of memory, or None if somebody else decides what they are."""
        out = b""
        for p in pieces:
            if isinstance(p, bytes):
                out += p
            elif p[0] == "word":
                out += self.number(p[1]).to_bytes(32, "big")[p[2]:p[3]]
            elif p[0] == "calldata" and isinstance(p[2], int) and p[2] <= 1 << 16:
                at = self.number(p[1])
                out += self.data[at:at+p[2]].ljust(p[2], b"\0") if at <= len(self.data) else bytes(p[2])
            else:
                return None
        return out


class Case:
    """One choice of lengths. INPUTS is head -> (name, type), LENGTHS is name -> length, KEPT is field -> (its first slot, the length of what
    it holds before the call). Arguments are encoded in the usual way, one text behind the other."""
    def __init__(self, inputs, lengths, kept, apart, find):
        self.words, self.places, self.apart = {}, {}, apart
        at = 4+32*len(inputs)
        for head, (name, _) in inputs.items():
            if name in lengths:
                n = lengths[name]
                self.words |= {head: at-4, at: n}
                self.places[name] = at+32, n
                at += 32+32*words(n)
        self.end, self.kept = at, {name: n for name, (_, n) in kept.items()}
        self.words["size"] = at     # of the whole calldata
        # The first word of a long text says only its length. An empty one is zero in both forms.
        self.olds = {slot: n if apart or n == 0 else 2*n+1 for slot, n in kept.values()}
        self.samples = [Sample(self, seed, find) for seed in (1, 2)]

    def named(self, contents):
        """The argument or the field that has this content in every sample, as (kind, name), or ("text", its bytes), or None."""
        for kind in ("args", "kept"):
            for name in getattr(self.samples[0], kind):
                if all(getattr(s, kind)[name] == c for s, c in zip(self.samples, contents)):
                    return kind, name
        return ("text", contents[0]) if all(c == contents[0] for c in contents) else None

    def text(self, pieces):
        """What text these bytes of the memory are."""
        got = [s.bytes(pieces) for s in self.samples]
        return None if None in got else self.named(got)

    def coded(self, pieces, which):
        """The texts at the places WHICH of an encoded answer or event, or None if the whole of it does not have the usual form: the
        texts in their order behind the first words, each one filled up with zeros. The event of an old compiler ends with its text."""
        out = []
        for s in self.samples:
            raw, texts = s.bytes(pieces), []
            if raw is None or 32*(max(which)+1) > len(raw) or (end := int.from_bytes(raw[32*which[0]:32*which[0]+32], "big")) % 32 or end <= 32*max(which):
                return None
            for i in which:
                n = int.from_bytes(raw[end:end+32], "big")
                if raw[32*i:32*i+32] != end.to_bytes(32, "big") or end+32+32*words(n) > len(raw) or any(raw[end+32+n:end+32+32*words(n)]):
                    return None
                texts.append(raw[end+32:end+32+n])
                end += 32+32*words(n)
            if end != len(raw):
                return None
            out.append(texts)
        return [self.named(x) for x in zip(*out)]

    def stored(self, first, rest):
        """The text that a field holds after its first word became FIRST and its other words REST, number -> word."""
        out = []
        for s in self.samples:
            head = s.number(first)
            n = head if self.apart else head >> 1 if head & 1 else (head & 255) >> 1
            if n > MOST:
                return None
            put = {i: s.number(x) for i, x in rest.items()}
            whole = b"".join(put.get(i, 0).to_bytes(32, "big") for i in range(words(n)))
            content = whole[:n] if self.apart or head & 1 else head.to_bytes(32, "big")[:n]
            want, others = coded(content, self.apart)
            # The length that stands apart may have old bytes behind the text, which nobody reads.
            if want != head or any(i not in put or put[i] != x and not self.apart for i, x in others.items()):
                return None
            out.append(content)
        return self.named(out)


def cases(inputs, limits, kept, apart, find):
    """The choices of lengths that a method has to treat alike. LIMITS is what each text may have at most, None for any length, and KEPT is
    field -> (its slot, the longest text that it can hold)."""
    lengths = list(dict.fromkeys(n for n in (*LENGTHS, *(m for x in limits.values() if x for m in (x, x-1))) if n >= 0 and any(x is None or n <= x for x in limits.values())))
    held = lambda n: {f: (slot, n if most is None else min(n, most)) for f, (slot, most) in kept.items()}

    def chosen(i):
        """A length for each text, no two the same, so that nobody takes one for the other."""
        out = {}
        for x, most in limits.items():
            out[x] = next((n for n in lengths[i:]+lengths[:i] if n not in out.values() and (most is None or n <= most)), None)
        return out
    for i in range(max(len(lengths), 2)):
        if None in chosen(i).values():
            return
        yield Case(inputs, chosen(i), held(40*(i % 2)), apart, find)
    for x in limits:
        yield Case(inputs, chosen(0) | {x: 0}, held(40), apart, find)


def limit(refused):
    """The greatest length that REFUSED does not hold for, or None if there is no such limit."""
    high = 32
    while not refused(high):
        if high >= MOST:
            return None
        high *= 2
    low = -1
    while high-low > 1:
        mid = (low+high)//2
        low, high = (low, mid) if refused(mid) else (mid, high)
    return low
