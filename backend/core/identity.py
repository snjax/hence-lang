"""Experimental specialization of effect-free updates at zero."""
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


class Specialize(opt.Simplify):
    def pure(self, op, args, out, line, seen, emit):
        # OR with true is true on flags. This catches a disjunctive spend guard.
        if op == "or" and 1 in args:
            a = args[1 - args.index(1)]
            if self.defs.get(a, (None,))[0] in opt.FLAGS:
                return 1
        return super().pure(op, args, out, line, seen, emit)


def identity(method):
    """Keep the log, including its effect in a static frame, and all checks outside the region."""
    body = method.body
    start = next((i for i, n in enumerate(body) if n.op == "sload"), None)
    end = next((i for i, n in enumerate(body) if n.op == "log"), None)
    if start is None or end is None or end <= start:
        return method
    region = body[start:end]
    allowed = set(ir.PURE) | {"sload", "sstore", "if", "yield", "revert"}
    if any(n.op not in allowed for n in walk(region)):
        return method
    if sum(n.op == "sstore" for n in walk(region)) < 2:
        return method
    if set(uses(body[end:])).intersection(v for n in walk(region) for v in n.out):
        return method
    for typ, name in method.words():
        if typ != "uint256":
            continue
        s = Specialize(opt.Names())
        s.sub[name] = 0
        if not opt.clean(s.block(region, {}, {})):
            done = ir.Node("yield", line=body[start].line)
            guard = ir.Node("if", args=(name,), blocks=([*region, done], [done]), line=done.line)
            return replace(method, body=[*body[:start], guard, *body[end:]])
    return method


def specialize(program):
    return replace(program, methods=list(map(identity, program.methods)))
