"""Fields that only the constructor writes stand in the code and not in the storage.

A read is a PUSH whose data the constructor fills in, a hole, as wide as the type
of the field. A key that is known only during the call selects one of the holes in
a table behind the code: there every hole is the data of a PUSH32, so whatever the
constructor writes, the same places of the code can be jumped to. A wide value that many
methods read may stand there as well, once instead of in each of them.

The compiler finds these fields on its own, and nothing in a source asks for
them. The certificate accepts a field without a slot only if no method writes it
and the constructor fills every hole with it, see `Package.Fixed` in Lean. A
mistake here gives no wrong certificate.
"""
from dataclasses import replace
from hashlib import sha256
from math import prod

from .ir import Node

MOST = 8        # entries of one table with keys
STEP = 33       # from one hole of a table to the next


TAG = sha256(b"hence hole").digest()[:24]
KINDS = "hole", "table"


def label(first):
    return f"table~{first}"


def mark(kind, k, width=32):
    """A PUSH32 that stands for hole `k`, or for the address of the table that begins with it, until the code is linked."""
    return b"\x7f" + TAG + bytes([KINDS.index(kind), width]) + k.to_bytes(6, "big")


def parts(code):
    """Splits bytes where such a mark stands: ("hole", number, width) or a reference to a table."""
    out = []
    while (at := code.find(b"\x7f"+TAG)) >= 0:
        kind, width, k = code[at+25], code[at+26], int.from_bytes(code[at+27:at+33], "big")
        out += [code[:at], ("hole", k, width) if KINDS[kind] == "hole" else ("ref", label(k), 1)]
        code = code[at+33:]
    return [x for x in [*out, code] if x]


def written(program, bodies):
    """The fields that these bodies write, directly or through functions."""
    out, seen = set(), set()

    def scan(nodes):
        for n in nodes:
            if n.op == "sstore":
                out.add((n.attrs["family"], n.attrs.get("field", "")))
            elif n.op == "invoke" and n.attrs["function"] not in seen:
                seen.add(n.attrs["function"])
                scan(program.functions[n.attrs["function"]].body)
            for b in n.blocks:
                scan(b)
    for b in bodies:
        scan(b)
    return out


def asks_library(nodes):
    return any("library" in n.attrs or any(map(asks_library, n.blocks)) for n in nodes)


def candidates(program):
    """The fields that no method writes: (family, field) -> the number of values of each key."""
    bodies = [m.body for m in [*program.methods, program.receive] if m]
    # Another version may write the field, and the certificate of a library has no place for holes.
    if program.version or program.follows or any(map(asks_library, [*bodies, *(f.body for f in program.functions.values())])):
        return {}
    later, out = written(program, bodies), {}
    for f in program.families.values():
        for name, _ in f.fields if not f.transient else ():
            sizes = program.sizes.get(name) if f.keys else ()
            if sizes is not None and prod(sizes) <= MOST and (f.name, name) not in later:
                out[f.name, name] = sizes
    return out


class Unfit(Exception):
    """A field whose last value the constructor finds in a way that this pass does not follow."""


def bytes_of(program, family, field):
    """How many bytes hold every value of the field."""
    return (dict(program.families[family].fields)[field]+7)//8


def entries(fields):
    """Every hole as (family, field, keys), in the order of their numbers, and the number of the first one of each field."""
    out, first = [], {}
    for (family, field), sizes in fields.items():
        first[family, field] = len(out)
        for i in range(prod(sizes)):
            keys = []
            for n in reversed(sizes):
                i, k = divmod(i, n)
                keys.insert(0, k)
            out.append((family, field, tuple(keys)))
    return out, first


def settle(nodes, fields, names):
    """The constructor without its writes to `fields`. Its returns have their last values as arguments."""
    order = entries(fields)[0]

    def place(n):
        where = n.attrs["family"], n.attrs.get("field", "")
        if where not in fields:
            return None
        keys = n.args[:len(fields[where])]
        if not all(isinstance(k, int) and k < size for k, size in zip(keys, fields[where])):
            raise Unfit(where)
        return *where, keys

    def walk(nodes, env):
        out = []
        for n in nodes:
            at = place(n) if n.op in ("sload", "sstore") else None
            if at and n.op == "sstore":
                env[at] = n.args[-1]
            elif at:
                out.append(Node("copy", n.out, (env[at],), line=n.line))
            elif n.op == "return":
                out.append(replace(n, args=tuple(env[x] for x in order)))
            elif n.op == "loop":
                if (hit := next((x for x in stores(n.blocks[0]) if x in fields), None)):
                    raise Unfit(hit)
                out.append(replace(n, blocks=(walk(n.blocks[0], dict(env)),)))
            elif n.op == "if":
                ends = [dict(env) for _ in n.blocks]
                blocks = [walk(b, e) for b, e in zip(n.blocks, ends)]
                falls = [k for k, b in enumerate(blocks) if b and b[-1].op == "yield"]
                if len(falls) == 1:         # its names are visible behind the conditional
                    env.update(ends[falls[0]])
                elif falls:
                    new = [x for x in env if len({ends[k][x] for k in falls}) > 1]
                    env.update(ends[falls[0]])
                    outs = {x: names("fixed") for x in new}
                    for k in falls:
                        blocks[k][-1] = replace(blocks[k][-1], args=(*blocks[k][-1].args, *(ends[k][x] for x in new)))
                    env.update(outs)
                    n = replace(n, out=(*n.out, *outs.values()))
                out.append(replace(n, blocks=tuple(blocks)))
            else:
                out.append(n)
        return out
    return walk(nodes, dict.fromkeys(order, 0))


def stores(nodes):
    for n in nodes:
        if n.op == "sstore":
            yield n.attrs["family"], n.attrs.get("field", "")
        for b in n.blocks:
            yield from stores(b)


def choose(program, constructor, names, stored=()):
    """The fields that stand in the code, none of `stored`. `constructor` is its body with all functions expanded."""
    fields = {f: sizes for f, sizes in candidates(program).items() if f not in stored}
    # Both digits of a wide constructor constant must have the same home.
    # A retry may move only one physical field back into storage.
    while fields:
        for t in program.limbs:
            pair = [(f, f) for f in (t+".lo", t+".hi")]
            if not all(f in fields for f in pair):
                for f in pair:
                    fields.pop(f, None)
        try:
            settle(constructor, fields, names)
            return fields
        except Unfit as exc:
            del fields[exc.args[0]]
    return fields


def missing(items, widths, tables):
    """What stands behind the code: the tables, and a hole for each entry that the code never reads. The certificate reads
    from the code of a contract what every field holds, so none may be absent. `widths` has the bytes of each entry, and
    `tables` are (first hole, number of them)."""
    out = []
    for first, n in sorted(set(tables)):
        if any(("ref", label(k), 1) in items for k in range(first, first+n)):
            out += [x for k in range(first, first+n) for x in (("data", label(k)), ("hole", k, 32))]
    there = {i[1] for i in [*items, *out] if isinstance(i, tuple) and i[0] == "hole"}
    return out + [("hole", k, w) for k, w in enumerate(widths) if k not in there]
