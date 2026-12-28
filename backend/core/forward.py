"""Pass one already shared storage word through internal calls, before stack scheduling."""
from dataclasses import dataclass, replace

from . import ir, opt
from .identity import uses
from .outline import INPUTS, bodies


@dataclass
class Plan:
    params: tuple
    guards: list
    body: list
    load: ir.Node


def word(n, places):
    if n.op == "sload":
        p = places[n.attrs["family"]]
        name = n.attrs.get("field", "")
        if p.kind == "scalar" and not p.transient and not p.hole(name):
            f = p.field(name)
            return p.base + f.offset
    return None


def entry(nodes, plans, places):
    """Words read even on the shortest path, before a possible exit. Never speculate a cold read."""
    reads = {}
    for n in nodes:
        slot = word(n, places)
        if slot is not None:
            reads[slot] = n
        elif n.op == "if":
            (left, a), (right, b) = [entry(block, plans, places) for block in n.blocks]
            reads.update((k, v) for k, v in left.items() if k in right)
            if not (a and b):
                break
        elif n.op == "invoke":
            if (plan := plans.get(n.attrs["function"])) and not plan.guards:
                reads[plan.load.args[0]] = plan.load.attrs["logical"]
            break
        elif n.op == "yield":
            return reads, True
        elif n.op not in ir.PURE and n.op not in ir.ENV and n.op != "note":
            break
    return reads, False


def split(body):
    """A short argument check can move to each call site, before the read. Its temporaries must be private."""
    start = 0
    while start < len(body) and body[start].op == "note":
        start += 1
    for i in range(start, min(start+4, len(body))):
        n = body[i]
        if opt.guard(n):
            guard = body[start:i+1]
            rest = body[:start]+body[i+1:]
            if not set(uses(rest)).intersection(x for g in guard for x in g.out):
                return guard, rest
            break
        if n.op not in ir.PURE or n.op in ("muldiv", "divwide", "mulhi"):
            break
    return [], body


def plan(program, places, shared):
    """Callees first. Only add an argument if a caller can share the word with another read."""
    if not shared:
        return {}
    sites = {}
    for caller in bodies(program).values():
        for i, n in enumerate(caller):
            if n.op == "invoke":
                sites.setdefault(n.attrs["function"], []).append((caller, i))
    plans = {}
    for name in shared:
        if name == opt.EXACT or name not in sites:
            continue
        f = program.functions[name]
        if f.states or len(f.params) >= INPUTS or not opt.quiet(program, f.body):
            continue
        guards, body = split(f.body)
        names = opt.Names()
        seen = opt.inline(program, body, names, shared=shared)
        reads, _ = entry(opt.optimize(seen, names), plans, places)
        if not reads:
            continue
        score = dict.fromkeys(reads, 0)
        for caller, i in sites[name]:
            for direction in (range(i-1, -1, -1), range(i+1, len(caller))):
                for j in direction:
                    other = caller[j]
                    if opt.conflicts(other) != set():
                        break
                    slot = word(other, places)
                    if slot in score:
                        score[slot] += 1
                        break
        best = max(score, key=score.get)
        if score[best]:
            load = opt.lower([reads[best]], places, opt.Names())[0]
            plans[name] = Plan(f.params, guards, body, load)
    return plans


def rewrite(nodes, plans, names):
    """Introduce a real load at each internal call. Only ordinary storage CSE can remove it."""
    out = []
    for n in nodes:
        if n.op == "invoke" and (plan := plans.get(n.attrs["function"])):
            out += opt.rename(plan.guards, dict(zip(plan.params, n.args)), names)
            x = names("word")
            out.append(replace(plan.load, out=(x,), line=n.line))
            n = replace(n, args=(*n.args, x))
        if n.blocks:
            n = replace(n, blocks=tuple(rewrite(b, plans, names) for b in n.blocks))
        out.append(n)
    return out
