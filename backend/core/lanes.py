"""Pack small enumerations with different per-key bounds into fixed slices.

Each physical field has a distinct name. The checker binds it back to the
original table and key and checks the cap, coverage and disjointness.
"""
from dataclasses import replace

from . import fixed, ir, layout, opt
from .evm import MAX
from .ir import Node


def plan(program, family, written):
    if family.transient or len(family.keys) != 1:
        return
    fields = []
    count = None
    uneven = False
    for table, _ in family.fields:
        limits = program.coordinates.get(table)
        if not limits or not 2 <= len(limits) <= 4 or max(limits) >= MAX or (family.name, table) not in written:
            return
        if count is not None and count != len(limits):
            return
        count = len(limits)
        widths = [1 << (max(1, v.bit_length())-1).bit_length() for v in limits]
        uneven |= len(set(widths)) > 1
        fields.extend((f"{table}.@{i}", width) for i, width in enumerate(widths))
    if not uneven:
        return
    fields.sort(key=lambda x: -x[1])
    placed, size = layout.pack(fields, True)
    if size >= count * len(family.words or family.fields):
        return
    words = tuple(tuple(f.name for f in placed if f.offset == i) for i in range(size))
    return ir.Family(family.name, fields=tuple(fields), words=words)


def encode(program):
    if not program.logical or program.version or program.follows or not program.coordinates:
        return program
    written = fixed.written(program, [m.body for m in [*program.methods, program.receive] if m])
    plans = {k: p for k, f in program.families.items() if (p := plan(program, f, written))}
    if not plans:
        return program
    names = opt.Names()

    def dispatch(n, i, out):
        table = n.attrs["field"]
        key, *values = n.args
        attrs = n.attrs | {"field": f"{table}.@{i}"}
        if isinstance(key, int) or i == len(program.coordinates[table])-1:
            return [replace(n, out=out, args=tuple(values), attrs=attrs)]
        flag = names("index")
        a, b = (tuple(names("lane") for _ in out) for _ in range(2))
        yes = [replace(n, out=a, args=tuple(values), attrs=attrs), Node("yield", args=a)]
        no = [*dispatch(n, i+1, b), Node("yield", args=b)]
        return [Node("eq", (flag,), (key, i), line=n.line),
                Node("if", out, (flag,), blocks=(yes, no), line=n.line)]

    def load(w):
        if w["family"] not in plans:
            return w
        k, = w["keys"]
        table = w["field"]
        if isinstance(k, int):
            return w | {"field": f"{table}.@{k}", "keys": []}
        return w | {"lanes": [f"{table}.@{i}" for i in range(len(program.coordinates[table]))]}

    # Lower each dynamic selector once. A store sees the current word in the
    # selected branch, including writes made through other keys or fields.
    extras = {}
    def accessor(n):
        name = ("writeLane" if n.op == "sstore" else "readLane") + n.attrs["field"]
        while name in program.functions:
            name += "_"
        if name not in extras:
            params = tuple(names("p") for _ in n.args)
            result = tuple(names("o") for _ in n.out)
            impl = dispatch(replace(n, args=params), 0, result)
            impl.append(Node("return", args=result))
            extras[name] = ir.Function(name, params, len(result), impl, shared=True)
        return Node("invoke", n.out, n.args, {"function": name}, line=n.line)

    def body(nodes):
        out = []
        for n in nodes:
            if n.op in ("sload", "sstore") and n.attrs["family"] in plans:
                if isinstance(n.args[0], int):
                    out.extend(dispatch(n, n.args[0], n.out))
                else:
                    out.append(accessor(n))
            elif n.op == "note":
                out.append(replace(n, attrs=n.attrs | {"loads": list(map(load, n.attrs["loads"]))}))
            else:
                out.append(replace(n, blocks=tuple(map(body, n.blocks))))
        return out

    def move(m):
        if m:
            names.reserve(m.body)
            return replace(m, body=body(m.body))

    out = replace(program, families=program.families | plans, methods=list(map(move, program.methods)),
                  constructor=move(program.constructor), receive=move(program.receive),
                  functions={k: move(f) for k, f in program.functions.items()})
    out.functions.update(extras)
    ir.validate(out)
    return out
