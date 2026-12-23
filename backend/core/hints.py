"""Hints for the checker. See design/CoreHints.md."""
import hashlib
import re

from . import gas
from .cfg import FAIL
from .evm import MAX, disassemble


def digest(code):
    return {"size": len(code), "sha256": hashlib.sha256(code).hexdigest()}


# Expressions in loop annotations

TOKENS = re.compile(r"\s*(?:(\d+|0x[0-9a-fA-F]+)|([A-Za-z_$][\w$.'~]*)|(<=|>=|!=|=>|[-+*/%^()<>=,]))")
LEVELS = [["=>"], ["or"], ["and"], ["=", "!=", "<=", ">=", "<", ">"], ["+", "-"], ["*", "/", "%"], ["^"]]


def formula(text, name):
    """Parse a mathematical annotation into arrays. `name` resolves identifiers."""
    toks, pos = [], 0
    while pos < len(text.rstrip()):
        m = TOKENS.match(text, pos)
        if not m:
            raise ValueError(f"cannot read annotation {text!r}")
        toks.append(m.group().strip())
        pos = m.end()
    toks.append("")
    at = 0

    def atom():
        nonlocal at
        t = toks[at]
        at += 1
        if t == "(":
            e = level(0)
            if toks[at] != ")":
                raise ValueError(f"missing parenthesis in {text!r}")
            at += 1
            return e
        if t == "not":
            return ["not", atom()]
        if t == "MAX":
            return MAX
        if t[:1].isdigit():
            return int(t, 0)
        if toks[at] == "(":
            at += 1
            args = []
            while toks[at] != ")":
                args.append(level(0))
                if toks[at] == ",":
                    at += 1
            at += 1
            return [t, *args]
        return name(t)

    def level(k):
        nonlocal at
        if k == len(LEVELS):
            return atom()
        left = level(k+1)
        while toks[at] in LEVELS[k]:
            op = toks[at]
            at += 1
            right = level(k if op in ("=>", "^") else k+1)
            left = ["<=", right, left] if op == ">=" else ["<", right, left] if op == ">" else [op, left, right]
        return left
    e = level(0)
    if toks[at]:
        raise ValueError(f"unexpected {toks[at]!r} in {text!r}")
    return e


class Terms:
    """SSA names of one routine as expressions over the call and earlier state."""
    def __init__(self, routine, selector):
        self.r, self.selector = routine, selector
        self.defs = {i.out: i for b in routine.g.blocks.values() for i in b.insts if i.out}
        self.free = {p for b in routine.source.blocks.values() for p in b.params}

    def term(self, a, depth=0):
        if isinstance(a, int):
            return a
        if a == "$sel":
            return self.selector
        kind = self.r.source.leaves.get(a)
        if kind:
            return list(kind)
        i = self.defs.get(a)
        if i is None or a in self.free or depth > 12 or i.op in ("call", "staticcall", "create", "mload", "returndatasize"):
            return a
        if i.op == "load":
            n = i.attrs["logical"]
            return ["load", n.attrs["family"], [self.term(k, depth+1) for k in n.args], n.attrs.get("field", "")]
        if i.op == "keccak":
            return a
        return [i.op, *(self.term(x, depth+1) for x in i.args)]


def natural(b, block):
    """Blocks of the natural loop with this head."""
    g = b.g
    preds, inside, todo = g.preds(), {block}, []
    order = {x: k for k, x in enumerate(g.order())}
    todo = [p for p in preds[block] if order[p] >= order[block]]
    while todo:
        x = todo.pop()
        if x not in inside:
            inside.add(x)
            todo += preds[x]
    return inside


def cut(routine, b, marks, selector):
    """The state at a loop head or a join. Positions outside `vars` keep their incoming terms."""
    g, block = routine.g, routine.g.blocks[b]
    terms = Terms(routine, selector)
    layout = routine.layouts[b]
    source = routine.source.blocks[b]
    out = []
    for p in source.params:
        at = ["memory", routine.spilled[p]] if p in routine.spilled else ["stack", layout.index(p)] if p in layout else None
        if at:
            out.append({"name": p, "at": at})
    # Words that hold nothing useful can differ between incoming paths.
    out += [{"name": f"_{i}", "at": ["stack", i]} for i, x in enumerate(layout) if x is None]
    d = {"id": routine.label(b), "pc": marks[routine.label(b)], "kind": "loop" if block.loop is not None else "join",
         "method": routine.prefix, "line": block.line, "vars": out, "depth": len(layout),
         "stack": [f"_{i}" if x is None else terms.term(x) for i, x in enumerate(layout)]}
    if block.loop is None:
        # Everything some branch may have changed since it left the common path.
        d["memory"] = [[w, terms.term(x)] for w, x in sorted(g.known[b].items()) if x is not None]
        return d, None
    inside = natural(routine, b)
    writes = sorted({i.write for x in inside for i in g.blocks[x].insts if i.write})
    d["clobbers"] = [list(w) for w in writes if not any(v["at"] == ["memory", w[0]] for v in out)]
    d["stores"] = sorted({i.attrs["family"].split("+")[0] for x in inside for i in g.blocks[x].insts if i.op == "store"})
    d["logs"] = any(i.op == "log" for x in inside for i in g.blocks[x].insts)
    scope = block.loop.get("scope", {})

    def name(t):
        x = scope.get(t, t)
        return terms.term(routine.source.sub(x)) if isinstance(x, str) else x
    loop = {"cut": d["id"]}
    if "invariant" in block.loop:
        loop["invariant"] = [formula(x, name) for x in block.loop["invariant"].split(";")]
    if "measure" in block.loop:
        m = block.loop["measure"]
        loop["measure"] = formula(m, name) if isinstance(m, str) else m
    if "bound" in block.loop:
        n = block.loop["bound"]
        loop["bound"] = formula(n, name) if isinstance(n, str) else n
    if "solver" in block.loop:
        loop["solver"] = block.loop["solver"]
    return d, loop


def entries(places, logical):
    """The Lean layout and the place of every storage family field."""
    layout, index = [], {}
    for k, p in enumerate(q for q in places.values() if not q.transient):
        words = len({f.offset for f in p.fields})
        if p.kind == "scalar":
            layout.append({"scalar": [p.base+i for i in range(words)]})
        elif p.kind == "direct":
            layout.append({"direct": [hex(p.base + p.stride*i) for i in range(words)], "bits": p.json()["keyBits"]})
        else:
            layout.append({"hashed": p.base, "widths": p.json()["widths"], "fields": words})
        for f in p.fields:
            index[f.name if logical else f"{p.name}.{f.name}" if f.name else p.name] = {"entry": k, "field": f.offset,
                                                                 "shift": f.shift, "bits": f.bits}
    hashed = [p for p in places.values() if p.kind == "hashed" and not p.transient]
    fields = max((len({f.offset for f in p.fields}) for p in hashed), default=1)
    return {"entries": layout, "tagBytes": 12 if hashed and hashed[0].joined else 32,
            "fieldBits": (fields-1).bit_length()}, index


def describe(program, places, routines, shares, runtime, creation, start, marks, spots, shared):
    layout, index = entries(places, program.logical)
    out = {"format": "hence-core-hints/1", "name": program.name, "runtime": digest(runtime),
           "creation": digest(creation) | {"runtimeOffset": start, "argsOffset": start+len(runtime)},
           "layout": layout, "places": index,
           "families": [p.json() for p in places.values() if not p.transient],
           "transient": [p.json() for p in places.values() if p.transient],
           "methods": [], "functions": [], "cuts": [], "loops": [], "calls": []}
    heads, tops, meets = {}, {}, {}
    tags = {m.signature: m.selector for m in program.methods}
    for name, r in [*routines.items(), *shares.items()]:
        tag = tags.get(name, 0)
        tops[name] = r.g.top
        for b in r.g.order():
            block = r.g.blocks[b]
            joins = len(r.g.preds()[b]) > 1
            if b == r.g.entry or not (block.loop is not None or joins):
                continue
            d, loop = cut(r, b, marks, tag)
            out["cuts"].append(d)
            meets[d["pc"]] = [v["at"][1] for v in d["vars"] if v["at"][0] == "stack"]
            if loop:
                out["loops"].append(loop)
                heads[d["pc"]] = loop.get("bound"), [v["at"][1] for v in d["vars"] if v["at"][0] == "stack"]
    for pc, op, inst, stack in spots:
        if op in ("call", "staticcall", "create"):
            n = inst.attrs.get("logical")
            out["calls"].append({"pc": pc, "kind": op, "line": inst.line,
                                 "signature": inst.attrs.get("signature"), "results": list(n.out) if n else []}
                                | ({"creates": inst.attrs["name"]} if op == "create" else {}))
    if program.library:
        out["library"] = {name: digest(code) | {"offset": len(runtime)-distance, "size": len(code)}
                          for name, (code, distance) in program.library.items()}
    bounds, idle = gas.claims(runtime, program, heads, tops, meets,
                              {marks[f"{f}/entry"]: len(r.params)-1 for f, r in shares.items()})
    for m in program.methods:
        r = routines[m.signature]
        out["methods"].append({"name": m.name, "signature": m.signature, "selector": f"0x{m.selector:08x}",
                               "entry": marks[r.label(r.g.entry)], "line": m.line, "gas": bounds[m.signature]})
    for name, r in shares.items():
        # The caller pushes the return address on top of the arguments.
        out["functions"].append({"name": name, "entry": marks[f"{name}/entry"], "stack": ["$ret", *r.params[1:]],
                                 "results": r.g.method.results, "memory": r.g.top})
    if program.receive:
        r = routines["receive"]
        out["receive"] = {"entry": marks[r.label(r.g.entry)], "line": program.receive.line, "gas": bounds["receive"]}
    out["idle"] = idle
    lines = {marks[r.label(b)]: r.g.blocks[b].line for r in [*routines.values(), *shares.values()]
             for b in r.g.order()}
    lines |= {pc: inst.line for pc, op, inst, _ in spots if inst.line}
    out["lines"] = [[pc, n] for pc, n in sorted(lines.items()) if n]
    out["fail"] = marks[FAIL]
    return out
