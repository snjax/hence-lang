"""Bypass storage when a zero argument leaves only the event and the reply."""
from dataclasses import replace

from . import ir, opt


def walk(nodes):
    for n in nodes:
        yield n
        for branch in n.blocks:
            yield from walk(branch)


def uses(nodes):
    for n in walk(nodes):
        yield from n.args
        if n.op == "loop":
            yield from opt.mentioned(n.attrs)
            yield from n.attrs.get("scope", {}).values()
        if n.op == "note":
            for load in n.attrs["loads"]:
                yield from load["keys"]


def identity(method):
    """Keep the log, including its effect in a static frame, and all checks outside the region."""
    body = method.body
    start = next((i for i, n in enumerate(body) if n.op == "sload"), None)
    end = next((i for i, n in enumerate(body) if n.op == "log"), None)
    if start is None or end is None or end <= start:
        return method
    # Argument preparation belongs to the event as well (e.g. CALLER).
    while end > start and (body[end-1].op in ir.ENV or body[end-1].op in ir.PURE):
        end -= 1
    region = body[start:end]
    allowed = set(ir.PURE) | {"sload", "sstore", "if", "yield", "revert"}
    if any(n.op not in allowed for n in walk(region)):
        return method
    if not any(n.op == "sstore" for n in walk(region)):
        return method
    if set(uses(body[end:])).intersection(v for n in walk(region) for v in n.out):
        return method
    for typ, name in method.words():
        if not typ.startswith("uint"):
            continue
        s = opt.Simplify(opt.Names())
        s.sub[name] = 0
        reduced = s.block(region, {}, {})
        # Check before dead code elimination. A comparison against zero can
        # fold even when its other operand must be defined in the UInt spec.
        # In particular MAX - balance lowers to NOT balance. Keep the read
        # supplying its range proof. A debit by zero has already folded away.
        if any(n.op in {"sub", "not", "div", "mod"} for n in walk(reduced)):
            continue
        if not opt.clean(reduced):
            # A terminal log and return need no join or stack shuffle. The linker
            # can share their common instructions after scheduling both paths.
            tail = body[end:]
            line = body[start].line
            if len(tail) == 2 and tail[1].op == "return":
                finish, tail = tail, []
            else:
                finish = [ir.Node("yield", line=line)]
            guard = ir.Node("if", args=(name,), blocks=([*region, *finish], finish), line=line)
            return replace(method, body=[*body[:start], guard, *tail])
    return method


def specialize(program):
    methods = list(map(identity, program.methods))
    if all(a is b for a, b in zip(methods, program.methods)):
        return program
    return replace(program, methods=methods)
