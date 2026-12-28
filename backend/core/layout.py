"""One storage layout scheme: scalars, direct banks, rectangular tables and flat hashes.

Bit 161 is clear in every direct slot and set in every hashed slot, so the
regions are disjoint for any hash function. Offsets of record fields are
combined by XOR, which cannot carry into that bit.
"""
from dataclasses import dataclass, replace

from .evm import hash_words
from .ir import IRError, scalar_bits
from .upgrade import NAME, SEAT

FORCED = 1 << 161
WINDOW = 32         # field offsets stay below this


@dataclass(frozen=True)
class Field:
    name: str
    offset: int     # word offset within a hashed record, or bank index within a direct one
    shift: int
    bits: int


@dataclass(frozen=True)
class Place:
    name: str
    kind: str       # scalar, direct, row, hashed or code
    base: int       # slot, bank base or tag
    keys: tuple
    fields: tuple
    transient: bool = False
    stride: int = 1 << 162  # distance between the banks of a direct record
    code: tuple = ()        # fields that stand in the code: (name, number of the first hole, sizes of the keys, bytes, copied), see fixed.py
    joined: bool = False    # the tag occupies the 12 bytes above a first key of 160 bits

    def field(self, name):
        return next(f for f in self.fields if f.name == name)

    def hole(self, name):
        """The number of its first hole, the sizes of its keys, its bytes and whether every read copies it from one place behind the
        code, if the field stands in the code."""
        return next((f[1:] for f in self.code if f[0] == name), None)

    def slot(self, keys, field):
        """Concrete slot of a field, for tests and explanations."""
        f = self.field(field)
        if self.kind == "scalar":
            return self.base + f.offset
        if self.kind == "direct":
            return self.base + self.stride*f.offset + keys[0]
        if self.kind == "row":
            return self.base + self.stride*f.offset + sum(k << shift for k, shift in zip(keys, self.shifts(), strict=True))
        return (FORCED | hash_words(*self.preimage(keys))) ^ f.offset

    def shifts(self):
        """A coordinate is followed by the full widths of all later coordinates."""
        at, shifts = 0, []
        for key in reversed(self.keys):
            shifts.append(at)
            at += scalar_bits(key)
        return shifts[::-1]

    def preimage(self, keys):
        if self.joined:
            return (self.base << 160 | keys[0], *keys[1:])
        return (self.base, *keys)

    def json(self):
        d = {"name": self.name, "class": self.kind, "fields": [f.__dict__ for f in self.fields]}
        if self.kind == "scalar":
            return d | {"slot": self.base}
        if self.kind == "direct":
            return d | {"base": hex(self.base), "stride": hex(self.stride), "keyBits": scalar_bits(self.keys[0])}
        if self.kind == "row":
            return d | {"base": hex(self.base), "stride": hex(self.stride), "keyBits": list(map(scalar_bits, self.keys))}
        return d | {"tag": self.base, "keys": list(self.keys), "tagBytes": 12 if self.joined else 32,
                    "widths": [20 if self.joined and i == 0 else 32 for i in range(len(self.keys))]}


STRIDE = 1 << 162   # consecutive banks keep bit 161 clear


SMALL = 16          # key bits of a bank that lives among the scalars


def narrow(type):
    return scalar_bits(type) <= 160 and not type.startswith(("int", "bytes"))


def pack(fields, enabled, words=()):
    """Assign (offset, shift). Without a choice of `words` it is the first fit in declaration order."""
    out, used = [], []
    home = {x: i for i, w in enumerate(words) for x in w}
    if words:
        used = [0]*len(words)
        fields = sorted(fields, key=lambda f: (home[f[0]], words[home[f[0]]].index(f[0])))
    for name, bits in fields:
        at = home[name] if words else next((i for i, u in enumerate(used) if enabled and u+bits <= 256), None)
        if at is None:
            at = len(used)
            used.append(0)
        out.append(Field(name, at, used[at], bits))
        used[at] += bits
    # A field that has a word for itself owns all of it.
    alone = [sum(f.offset == i for f in out) == 1 for i in range(len(used))]
    out = [Field(f.name, f.offset, 0, 256) if alone[f.offset] else f for f in out]
    if words:       # nothing lives above the last field of a word, so it needs no mask
        out = [replace(f, bits=256-f.shift) if f.name == words[f.offset][-1] else f for f in out]
    if len(used) > WINDOW:
        raise IRError(f"a record of {fields[0][0].split('.')[0]} needs {len(used)} words, and it can have at most {WINDOW}")
    return tuple(out), len(used)


def allocate(families, weights=None, packing=True, fixed=None, rows=()):
    """Choose a class for every family. Heavier families get cheaper places. The fields in `fixed` need none, those in `rows`
    have one place in the code for all reads, see fixed.py."""
    weights, families = weights or {}, list(families)
    from .fixed import entries
    first, code = entries(fixed or {})[1], {}
    for i, f in enumerate(families):
        code[f.name] = tuple((x, first[f.name, x], fixed[f.name, x], (bits+7)//8, (f.name, x) in rows)
                             for x, bits in f.fields if (f.name, x) in first)
        words = (tuple(x for x in w if (f.name, x) not in first) for w in f.words)
        families[i] = replace(f, fields=tuple(x for x in f.fields if (f.name, x[0]) not in first), words=tuple(w for w in words if w))
    places = {f.name: Place(f.name, "code", 0, f.keys, ()) for f in families if not f.fields}
    families = [f for f in families if f.fields]
    for transient in (False, True):
        group = [f for f in families if f.transient == transient and f.name != NAME]
        group.sort(key=lambda f: -weights.get(f.name, 0))
        single = [f for f in group if len(f.keys) == 1 and narrow(f.keys[0])]
        small = [f for f in single if scalar_bits(f.keys[0]) <= SMALL]
        direct = [f for f in single if f not in small]
        bank = 0
        for f in direct:
            fields, words = pack(f.fields, packing, f.words)
            places[f.name] = Place(f.name, "direct", bank*STRIDE, f.keys, fields, transient)
            bank += words
        # Scalars sit just above the first bank when it starts at zero.
        slot = 1 << 160 if direct else 0
        for f in group:
            if not f.keys:
                fields, words = pack(f.fields, packing, f.words)
                places[f.name] = Place(f.name, "scalar", slot, (), fields, transient)
                slot += words
        # An enumeration key adds to a short bank among the scalars.
        for f in small:
            fields, words = pack(f.fields, packing, f.words)
            size = 1 << scalar_bits(f.keys[0])
            slot = (slot+size-1)//size*size     # a key is combined with its bank by OR
            places[f.name] = Place(f.name, "direct", slot, f.keys, fields, transient, size)
            slot += size*words
        # One complete rectangle per word. Use addition, so no alignment or gaps are needed.
        # Keep long tuples on the hash path to bound the work of recovering a slot expression.
        for f in group:
            if transient or not 2 <= len(f.keys) <= 4 or not all(map(narrow, f.keys)):
                continue
            size = 1 << sum(map(scalar_bits, f.keys))
            if slot + size > SEAT:
                continue
            fields, words = pack(f.fields, packing, f.words)
            if slot + size*words <= SEAT:
                places[f.name] = Place(f.name, "row", slot, f.keys, fields, stride=size)
                slot += size*words
        tag = 0
        hashed = [f for f in group if f.name not in places]
        # The tag width is one choice for all hashed families.
        joined = all(narrow(f.keys[0]) for f in hashed)
        for f in hashed:
            fields, _ = pack(f.fields, packing, f.words)
            places[f.name] = Place(f.name, "hashed", tag, f.keys, fields, transient, joined=joined)
            tag += 1
    # Every version of a contract has to find this word, so it never depends on the rest.
    for f in families:
        if f.name == NAME:
            places[f.name] = Place(f.name, "scalar", SEAT, (), pack(f.fields, False)[0])
    check(places.values())
    return {n: replace(p, code=code.get(n, ())) for n, p in places.items()}


def check(places):
    """The decidable well-formedness condition of the layout."""
    for transient in (False, True):
        group = [p for p in places if p.transient == transient and p.kind != "code"]
        spans, tags = [], set()
        for p in group:
            masks = {}
            for f in p.fields:
                if f.shift < 0 or f.bits <= 0 or f.shift+f.bits > 256 or not 0 <= f.offset < WINDOW:
                    raise IRError(f"field {p.name}.{f.name} does not fit")
                mask = ((1 << f.bits)-1) << f.shift
                if masks.get(f.offset, 0) & mask:
                    raise IRError(f"field {p.name}.{f.name} overlaps another field")
                masks[f.offset] = masks.get(f.offset, 0) | mask
            offsets = set(masks)
            if p.kind == "hashed":
                if p.base in tags:
                    raise IRError(f"duplicate tag {p.base}")
                tags.add(p.base)
            elif p.kind == "row":
                if len(p.keys) < 2 or not all(map(narrow, p.keys)) or p.stride != 1 << sum(map(scalar_bits, p.keys)):
                    raise IRError(f"invalid row dimensions for {p.name}")
                spans += [(p.base+p.stride*o, p.base+p.stride*(o+1)) for o in offsets]
            else:
                size = 1 if p.kind == "scalar" else 1 << scalar_bits(p.keys[0])
                step = 1 if p.kind == "scalar" else p.stride
                spans += [(p.base+step*o, p.base+step*o+size) for o in offsets]
                if any((p.base+step*o) % size for o in offsets):
                    raise IRError(f"the bank of {p.name} is not aligned")
        spans.sort()
        for (a, b), (c, _) in zip(spans, spans[1:]):
            if c < b:
                raise IRError("direct storage intervals overlap")
        for a, b in spans:
            if a < 0 or (a >> 161) & 1 or a >> 161 != (b-1) >> 161 or b > 1 << 256:
                raise IRError("a direct slot sets the forced bit")
