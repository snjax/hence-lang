"""Pack frequently read times without giving their values a smaller domain.

The common path holds a time beside other fields. The escape and the full word
together represent all other values, including the escape itself. See Piece.of.
"""
from dataclasses import replace
from math import prod
import re

from . import choose, fixed, identity, ir, opt, share, upgrade
from .ir import Node

BITS = 65
ESCAPE = (1 << BITS) - 1


def candidates(program):
    """A direct assignment of the block time suggests a clock field. It proves no bound."""
    for body in upgrade.bodies(program):
        times = {x for n in identity.walk(body) if n.op == "timestamp" for x in n.out}
        if times:
            for n in identity.walk(body):
                if n.op == "sstore" and len(n.args) == 1 and n.args[0] in times:
                    f = n.attrs.get("field")
                    if (f in program.assignments and f == n.attrs["family"] and f not in program.tops and "." not in f
                            and program.families[f] == ir.Family(f, fields=((f, 256),))
                            and f+".low" not in program.families and f+".spill" not in program.families):
                        yield f, f


def select(program, options):
    """Try the two most read candidates. Charge a cold secondary store even on the direct path.
    Keep only a saving on the common path, where the two short values can share a word."""
    if not program.logical or program.version or program.follows:
        return (), program
    possible = set(candidates(program))
    if not possible:
        return (), program
    code = share.engraved(program, options)
    widths = {k: b for k, b in share.sizes(program, program.tops, code)[(), False].items() if k not in code}
    profile = share.accesses(program, options)

    def reads(k):
        return sum(w*r.get((k, ()), 0) for w, _, r, _ in profile)

    def cost(fields):
        words = share.groups(fields, profile)
        return sum(share.price(g, profile) for g in words), words

    price, _ = cost(widths)
    chosen = []
    for k in sorted(possible & widths.keys(), key=lambda f: (-reads(f), f))[:2]:
        if not reads(k):
            continue
        trial = widths | {k: BITS}
        estimate, words = cost(trial)
        writes = sum(w*d.get((k, ()), 0) for w, _, _, d in profile)
        overhead = (share.COLD + 100)*writes + 50*reads(k)
        if price > estimate + overhead and any(len(g) > 1 and k in g and g.issuperset(chosen) for g in words):
            widths, price = trial, estimate
            chosen.append(k)
    if chosen and not options.search and choose.length(program) > choose.SMALL:
        # On large contracts gather() skips recompiling. Offset the size of the
        # decoders by pooling repeated constants, using the same cost per copy.
        rows = set(program.rows)
        for k, dims in code.items():
            uses = sum(p for _, first, r, _ in profile if not first for (f, _), p in r.items() if f == k)
            saved = uses*(fixed.bytes_of(program, *k)+1-choose.COPY) - fixed.STEP*prod(dims)
            if saved*choose.BYTE > options.runs*choose.PULL:
                rows.add(k)
        program = replace(program, rows=frozenset(rows))
    return tuple(k for k, _ in chosen), program


def at(field):
    return dict(family=field, field=field)


def note(node, fields):
    """Loop facts refer to logical values. Expand the load, preserving all other indices."""
    loads, terms = node.attrs["loads"].copy(), {}
    for i, load in enumerate(node.attrs["loads"]):
        f = load["field"]
        if f in fields:
            loads[i] = load | at(f+".low")
            terms[str(i)] = f"ite($l{i} = {ESCAPE}, $l{len(loads)}, $l{i})"
            loads.append(load | at(f+".spill"))
    law = re.sub(r"\$l(\d+)", lambda m: terms.get(m[1], m[0]), node.attrs["law"])
    return replace(node, attrs=node.attrs | dict(loads=loads, law=law))


def encode(program, fields):
    """Lower the two pieces before ordinary packing. Cache decoded values only within a read epoch."""
    names = opt.Names()

    def access(n, times):
        f, line = n.attrs["field"], n.line
        lo, hi, test = names("lo"), names("hi"), names("flag")
        short, full = at(f+".low"), at(f+".spill")
        if n.op == "sload":
            yield Node("sload", (lo,), attrs=short, line=line)
            yield Node("eq", (test,), (lo, ESCAPE), line=line)
            wide = [Node("sload", (hi,), attrs=full, line=line), Node("yield", args=(hi,))]
            yield Node("if", n.out, (test,), blocks=(wide, [Node("yield", args=(lo,))]), line=line)
        else:
            x, = n.args
            direct = x in times and program.clock is not None and program.clock < BITS
            if direct:
                lo, hi = x, 0
            else:
                yield Node("lt", (test,), (x, ESCAPE), line=line)
                branches = ([Node("yield", args=(x, 0))], [Node("yield", args=(ESCAPE, x))])
                yield Node("if", (lo, hi), (test,), blocks=branches, line=line)
            # The secondary word is zero while the primary word is short.
            # On a wide-to-short transition it must be cleared exactly once.
            old, wide, more = names("old"), names("wide"), names("more")
            yield Node("sload", (old,), attrs=short, line=line)
            yield Node("eq", (wide,), (old, ESCAPE), line=line)
            need = wide
            if not direct:
                need = test + "guard"
                yield Node("iszero", (more,), (test,), line=line)
                yield Node("or", (need,), (more, wide), line=line)
            store = [Node("sstore", args=(hi,), attrs=full, line=line), Node("yield")]
            yield Node("if", args=(need,), blocks=(store, [Node("yield")]), line=line)
            yield Node("sstore", args=(lo,), attrs=short, line=line)

    def block(nodes, known, timestamps):
        cache, times, out = known.copy(), timestamps.copy(), []
        for n in nodes:
            f = n.attrs.get("field")
            if n.op == "timestamp":
                times.update(n.out)
            if n.op == "loop":
                cache.clear()
            if n.op in ("sload", "sstore") and f in fields:
                if n.op == "sload" and f in cache:
                    out.append(Node("copy", n.out, (cache[f],), line=n.line))
                else:
                    out.extend(access(n, times))
                    cache[f] = n.out[0] if n.op == "sload" else n.args[0]
                continue
            if n.op == "note":
                out.append(note(n, fields))
                continue
            writes = opt.conflicts(n)
            if cache and n.op == "if" and writes == set() and all(b and b[-1].op == "yield" for b in n.blocks):
                # The shared word is already hot. Decode its other field once
                # above a pure choice, so several arms and their join can use it.
                used = {m.attrs.get("field") for b in n.blocks for m in identity.walk(b) if m.op == "sload"}
                for k in sorted(used.intersection(fields) - cache.keys()):
                    cache[k] = names("pre")
                    out.extend(access(Node("sload", (cache[k],), attrs=at(k), line=n.line), times))
            out.append(replace(n, blocks=tuple(block(b, cache, times) for b in n.blocks)))
            if writes is None or writes:
                cache.clear()
        return out

    def move(m):
        return m and replace(m, body=block(m.body, {}, set()))

    families = {k: v for k, v in program.families.items() if k not in fields}
    for f in fields:
        for k in (f+".low", f+".spill"):
            families[k] = ir.Family(k, fields=((k, 256),))
    result = replace(program, families=families, tops=program.tops | {f+".low": ESCAPE for f in fields},
                     methods=list(map(move, program.methods)), constructor=move(program.constructor),
                     receive=move(program.receive), functions={k: move(m) for k, m in program.functions.items()})
    ir.validate(result)
    return result
