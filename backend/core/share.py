"""Which fields live together in one storage word.

The width of a field follows from its type and from the invariants. Fields with the same keys may share a word if
their widths fit it. Whether they do is decided by an estimate of the gas over all methods: a word that a method
touches costs once, however many of its fields the method uses, and each field needs a mask and a shift instead.

A field that nothing limits keeps a word for itself. The certificate proves the limits again from the invariants,
so a mistake here gives no wrong certificate.
"""
from collections import Counter
from dataclasses import replace
from itertools import combinations

from . import codegen, ir, opt
from .evm import MAX

COLD, WRITE, NEW = 2100, 2900, 20000    # the first access to a slot, a change of it, and a change from zero
CUT, PUT = 11, 22                       # taking one field out of a word, and putting it back


# Widths

# The same rules as in Hence/Core/Spec/Bounds.lean, which proves them.

def least(e):
    """A number that the value of an expression never goes below, whatever the fields are."""
    if isinstance(e, int):
        return e
    if e[0] in ("add", "mul"):
        a, b = least(e[1]), least(e[2])
        return a+b if e[0] == "add" else a*b
    return 0


def place(e):
    """The table of a read and its keys, if they are numbers. A variable stands for every key of its type."""
    return e[1], tuple(k if isinstance(k, int) else None if k[0] == "var" else "?" for k in e[2])


def limit(e, top, out):
    """Note what `e <= top` says about the values that e reads."""
    if isinstance(e, int) or top < 0:
        return
    op, a = e[0], e[1:]
    if op == "read":
        p = place(e)
        if "?" not in p[1] and len({str(k) for k in e[2] if isinstance(k, list)}) == sum(isinstance(k, list) for k in e[2]):
            out[p] = min(out.get(p, MAX), top)
    elif op == "add":
        limit(a[0], top-least(a[1]), out)
        limit(a[1], top-least(a[0]), out)
    elif op == "mul":
        for x, y in (a, a[::-1]):
            if n := least(y):
                limit(x, top//n, out)
    elif op == "div" and isinstance(a[1], int) and a[1]:
        limit(a[0], (top+1)*a[1]-1, out)


def most(e, tops):
    """A number that an expression never exceeds, or None."""
    if isinstance(e, int):
        return e
    if e[0] == "read":
        t, ks = place(e)
        found = [tops[p] for p in ((t, ks), (t, (None,)*len(ks))) if p in tops]
        return min(found, default=None)
    if e[0] == "sub":
        return most(e[1], tops)
    if e[0] not in ("add", "mul", "ite", "div", "mod"):
        return None
    a, b = (most(x, tops) for x in e[-2:])
    if None in (a, b):
        return a if e[0] == "div" else None
    return {"add": a+b, "mul": a*b, "ite": max(a, b), "div": a, "mod": max(a, b)}.get(e[0])


def widths(spec, strings=(), coordinates=None):
    """The largest value of every table that types and invariants limit below a word. The length of a string has a word of its
    own, since Lean knows no other place for it."""
    from .stock import Stock, bound_of
    from .texts import is_text
    tables = {t["name"]: t for t in spec["tables"] if not is_text(t["value"])}
    typed = {n: bound_of(t["value"]) for n, t in tables.items()}
    claims = [c for i in spec["invariants"] if i["rule"][0] in ("holds", "every")
              for c in Stock.conjuncts(i["rule"][-1]) if isinstance(c, list) and c[0] in ("le", "lt", "eq")]
    tops = {(n, (None,)*len(tables[n]["keys"])): b for n, b in typed.items() if b is not None}
    for _ in range(3):      # a bound of one field can bound the next
        for c in claims:
            for a, b in ((c[1], c[2]), (c[2], c[1]))[:1+(c[0] == "eq")]:
                if (top := most(b, tops)) is not None:
                    limit(a, top-(c[0] == "lt"), tops)
        for i in spec["invariants"]:        # no part of a sum exceeds it
            if i["rule"][0] == "sum" and (top := most(i["rule"][2], tops)) is not None:
                p = i["rule"][1], (None,)*len(tables[i["rule"][1]]["keys"])
                tops[p] = min(tops.get(p, MAX), top)
    out = {}
    for n, t in tables.items():
        free = tops.get((n, (None,)*len(t["keys"])), MAX)
        # Rules can speak about each member of an enumeration in turn.
        ends = [bound_of(k) for k in t["keys"]]
        if len(ends) == 1 and ends[0] is not None and ends[0] < 64:
            limits = tuple(min(free, tops.get((n, (k,)), MAX)) for k in range(ends[0]+1))
            if coordinates is not None and isinstance(t["keys"][0], list) and t["keys"][0][0] == "index" and "." not in n:
                coordinates[n] = limits
            free = max(limits)
        if free < MAX >> 1 and n.rpartition(".")[0] not in strings:
            out[n] = free
    return out


# Uses

def uses(program, method, names):
    """What a method reads and writes: (table field, keys) -> how probable it is."""
    nodes = opt.simplify(opt.inline(program, method.body, names), names)
    reads, writes = {}, {}

    def note(out, n, keys, p):
        at = (n.attrs["family"], n.attrs.get("field", "")), keys
        out[at] = max(out.get(at, 0), p)

    def dead(b):
        return bool(b) and (b[-1].op == "revert" or b[-1].op == "if" and all(map(dead, b[-1].blocks)))

    def walk(nodes, p):
        for n in nodes:
            if n.op == "sload":
                note(reads, n, n.args, p)
            elif n.op == "sstore":
                note(writes, n, n.args[:-1], p)
            live = [b for b in n.blocks if not dead(b)]
            for b in live:
                walk(b, p/len(live) if n.op == "if" else p)
    walk(nodes, 1)
    return reads, writes


def price(group, profile):
    """The gas of the word that these fields share, over all methods. A set of one field needs no mask."""
    total = 0
    for scale, first, reads, writes in profile:
        at = {}
        for kind, table in enumerate((reads, writes)):
            for (f, keys), p in table.items():
                if f in group:
                    at.setdefault(keys, ({}, {}))[kind][f] = p
        for r, w in at.values():
            pr, pw = max(r.values(), default=0), max(w.values(), default=0)
            cost = max(pr, pw)*COLD + pw*(NEW if first else WRITE)
            if len(group) > 1:
                cost += CUT*sum(r.values()) + PUT*sum(w.values())
            total += scale*cost
    return total


def groups(fields, profile):
    """A partition of these fields into words. `fields` gives the width of each."""
    cost = {}

    def of(g):
        if g not in cost:
            cost[g] = price(g, profile)
        return cost[g]
    fits = lambda g: sum(fields[f] for f in g) <= 256
    # Two exchanges can save equally much. The order of a set changes from run to run, and the code must not.
    words = [frozenset([f]) for f in fields]
    while True:
        # Two words become one, one field moves, or two fields change places: whatever saves most.
        best = 0, None
        for a, b in combinations(words, 2):
            now = of(a)+of(b)
            left, right = sorted(a), sorted(b)
            offers = [(a | b,)] + [(a-{x}, b | {x}) for x in left] + [(a | {x}, b-{x}) for x in right] + [
                (a-{x} | {y}, b-{y} | {x}) for x in left for y in right]
            for new in offers:
                new = tuple(g for g in new if g)
                if all(map(fits, new)) and (gain := now-sum(map(of, new))) > best[0]+1e-6:
                    best = gain, (a, b, new)
        if best[1] is None:
            return words
        a, b, new = best[1]
        words = [w for w in words if w not in (a, b)]+list(new)


# The change of the program

def engraved(program, options):
    """The fields that stand in the code. They need no slot."""
    return codegen.engraved(program, opt.Names(), options.stored) if options.fixed else {}


def accesses(program, options):
    """What each method and the constructor read and write, with their weights."""
    names = opt.Names()
    methods = [*program.methods, *([program.receive] if program.receive else [])]
    weight = lambda m: options.weights.get(m.signature, 1)
    profile = [(weight(m), False, *uses(program, m, names)) for m in methods]
    if program.constructor:
        profile.append((1/options.runs, True, *uses(program, program.constructor, names)))
    return profile


def sizes(program, tops, code):
    """The bits of every field if `tops` has the largest values. Only fields of one entry of this answer can share a word, except for those in `code`."""
    kinds = {}
    for f in program.families.values():
        for x, bits in f.fields:
            if (f.name, x) in code:             # its place in the code is as wide as its type
                kinds.setdefault((f.keys, f.transient), {})[f.name, x] = bits
                continue
            top = tops.get(x)
            if program.logical and x not in tops:
                bits = 256
            kinds.setdefault((f.keys, f.transient), {})[f.name, x] = min(bits, 256 if top is None else max(1, top.bit_length()))
    return kinds


def share(program, options):
    """The program with fields that share words."""
    if program.version or program.follows:      # the next version has to find each field where it is
        return program
    code, profile = engraved(program, options), accesses(program, options)
    kinds, homes = sizes(program, program.tops, code), {(f.name, x): f for f in program.families.values() for x, _ in f.fields}
    rename, families = {}, {n: [] for n in program.families}
    for (_, transient), fields in kinds.items():
        # Raw IR field names are local to a family. Moving two namesakes
        # to the same family would alias them, even in different words.
        counts = Counter(name for _, name in fields)
        fixed = {f for f in fields if transient or f in code or counts[f[1]] > 1}
        words = [frozenset([f]) for f in fields if f in fixed]
        words += groups({f: n for f, n in fields.items() if f not in fixed}, profile)
        order = list(fields)
        used = {f: sum(s*t.get(k, 0) for s, _, r, w in profile for t in (r, w) for k in t if k[0] == f) for f in fields}
        for w in sorted(words, key=lambda w: min(map(order.index, w))):
            # The ends of a word need only a shift or only a mask.
            inner = sorted(w, key=lambda f: (-used[f], order.index(f)))
            inner = inner[1:2]+inner[2:]+inner[:1]
            home = homes[min(w, key=order.index)].name
            rename |= {f: home for f in w}
            families[home].append(tuple((x, fields[_f, x]) for _f, x in inner))
    if all(len(w) == 1 for ws in families.values() for w in ws):
        return program

    def body(nodes):
        out = []
        for n in nodes:
            attrs = n.attrs
            if "family" in attrs:
                attrs = attrs | {"family": rename[attrs["family"], attrs.get("field", "")]}
            if n.op == "note":
                attrs = attrs | {"loads": [w | {"family": rename[w["family"], w["field"]]} for w in attrs["loads"]]}
            out.append(replace(n, attrs=attrs, blocks=tuple(map(body, n.blocks))))
        return out
    move = lambda m: m and replace(m, body=body(m.body))
    out = replace(program, methods=[move(m) for m in program.methods], receive=move(program.receive),
                  constructor=move(program.constructor), functions={k: move(f) for k, f in program.functions.items()})
    out.families = {n: replace(program.families[n], fields=tuple(x for w in ws for x in w), words=tuple(tuple(x for x, _ in w) for w in ws))
                    for n, ws in families.items() if ws}
    ir.validate(out)
    return out


# Limits that need one bit too many

def spared(e, pick, found):
    """The condition e with `x < 2^n` for `x <= 2^n` where `pick` says so. `found` gets the n of all such limits, also of the others."""
    if isinstance(e, list) and e[0] == "ite" and e[3] == 0:
        return ["ite", spared(e[1], pick, found), spared(e[2], pick, found), 0]
    if isinstance(e, list) and e[0] == "le" and isinstance(e[1], list) and isinstance(e[2], int) and e[2] > 1 and e[2] & (e[2]-1) == 0:
        found.append(e[2].bit_length()-1)
        return ["le", e[1], e[2]-1] if pick(len(found)-1) else e
    return e


def closer(program, options, source):
    """Fields that would share a word if limits such as `x <= 2^128` did not allow 2^128 itself, which needs one more bit.

    Rows of these limits, each with its line and its power of two, and the fields of each such slot. PROGRAM is what the
    compiler has made of SOURCE. A row is there only if the calls get cheaper, by the estimate that chooses the slots. A field
    that would just move from one shared slot into another saves nothing. Only a hint for the author: a contract that allows one
    value less is another contract."""
    from . import texts
    if program.version or program.follows:
        return []
    spec, strings = texts.rewrite(source), [t["name"] for t in source["tables"] if texts.is_text(t["value"])]

    def tops(pick):
        """The largest values if the limits in `pick` allow one value less, and all limits of this kind."""
        rules, limits = [], []
        for n, i in enumerate(spec["invariants"]):
            if i["rule"][0] in ("holds", "every"):
                found = []
                i = i | {"rule": [*i["rule"][:-1], spared(i["rule"][-1], lambda k: pick is None or (n, k) in pick, found)]}
                limits += [((n, k), i["line"], bits) for k, bits in enumerate(found)]
            rules.append(i)
        return widths(spec | {"invariants": rules}, strings), limits
    code = engraved(program, options)

    def slots(tops):
        """The fields that need a slot."""
        return {kind: {f: n for f, n in fields.items() if f not in code} for kind, fields in sizes(program, tops, code).items()}
    lower, limits = tops(None)
    now, then = slots(program.tops), slots(lower)
    if now == then:
        return []
    profile, rows = accesses(program, options), {}
    words = [frozenset((f.name, x) for x in w) for f in program.families.values() if not f.transient for w in f.words or [(x,) for x, _ in f.fields] if (f.name, w[0]) not in code]
    fits = lambda w, kind, fields: sum(fields[kind][f] for f in w) <= 256
    for kind, fields in then.items():
        for w in () if kind[1] or fields == now[kind] else groups(fields, profile):
            if fits(w, kind, now):
                continue
            need = {at for at, _, _ in limits}
            for at, _, _ in limits:     # leave out every limit that these fields can do without
                if fits(w, kind, slots(tops(need-{at})[0])):
                    need.remove(at)
            rows[frozenset(need)] = None
    for need in rows:
        after = {kind: groups(fields, profile) for kind, fields in slots(tops(need)[0]).items() if not kind[1]}
        saved = sum(price(w, profile) for w in words)-sum(price(w, profile) for ws in after.values() for w in ws)
        rows[need] = [[x for f, x in now[kind] if (f, x) in w] for kind, ws in after.items() for w in ws if not fits(w, kind, now)] \
            if saved > COLD/2 else []
    return [dict(limits=[dict(line=line, power=bits) for at, line, bits in limits if at in need], slots=found) for need, found in rows.items() if found]
