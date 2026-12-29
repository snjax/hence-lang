"""The universal IR to EVM compiler: passes, scheduling, dispatch and creation code."""
from concurrent.futures import ProcessPoolExecutor
from contextlib import contextmanager
from copy import copy, deepcopy
from dataclasses import dataclass, field, replace
from math import prod
from multiprocessing import current_process, get_all_start_methods, get_context
import os
import threading

from . import cfg, compact, evm, fixed, forward, ir, layout, opt, upgrade
from .cfg import FAIL, RET
from .evm import OPS, constant
from .stack import Scheduler, Spill

SELECTOR = "$sel"       # the word a dispatcher leaves under every method
DISPATCH = b"\x5f\x35\x60\xe0\x1c"
LIMIT = 24576           # the longest runtime that can be deployed
START = 2*LIMIT         # the longest creation code with its arguments, by EIP-3860


@dataclass
class Options:
    runs: int = 200             # expected calls per deployment, sets the price of a byte
    width: int = 48
    packing: bool = True
    weights: dict = field(default_factory=dict)     # expected calls per method
    search: bool = False        # compile at several prices of a byte and keep the best for each method
    fixed: bool = True          # fields that only the constructor writes stand in the code
    stored: tuple = ()          # except these, each as its family and its field
    failures: bool = True       # share refusal tails and common guards
    sparse: bool = True         # construct literals with a long internal gap
    outline: bool = True        # share repeated expressions and blocks
    identity: bool = True       # skip updates that simplify to an empty block for a zero argument
    aliases: bool = True        # equal ends of a call stand once, without a jump
    void_returns: bool = True   # functions without a result hand nothing back
    order_calls: bool = True    # functions take their arguments in the order in which most callers have them
    swaps: dict = field(default_factory=dict)       # function -> the argument that changes places with the first one
    adjoin: bool = True         # labels directly behind each other are one place
    byte_price: float = 0       # gas for a byte of code. Without it `runs` sets the price, for each method
    results: int = 2            # words that a repeated piece may hand back, up to 6
    forward: bool = True        # pass a shared storage word across internal calls
    compact_lanes: bool = False  # share short field access sequences in large programs
    deadlines: bool = True      # pack time fields with a full-width escape

    @property
    def weight(self):
        """Gas per byte of code, spread over the expected calls."""
        return self.byte_price or max(0.05, min(4.0, 216/self.runs))


@dataclass
class Output:
    creation: bytes
    runtime: bytes
    places: dict
    hints: dict
    program: ir.Program
    spills: int = 0
    holes: tuple = ()       # (first byte, bytes, (family, field, keys)) of every hole in the runtime, see fixed.py
    left: tuple = ()        # "fixed" and "packing", the options that this code does without because the chain would refuse it
    bare: ir.Program = None # the program before its repeated pieces became functions, for whoever changes it further


NARROW = 4              # states that the search for values in memory keeps
KEPT = 11, 9, 13        # values that stay on the stack where it is too deep, one form of the routine for each


def fitted(routine, kept):
    """The routine with this many values kept, or None if that leads nowhere."""
    try:
        routine.fit(kept)
        return routine
    except ir.IRError:
        return None


def can_fork():
    """Keep compilation in this process when another thread could hold a lock across fork."""
    return (threading.current_thread() is threading.main_thread() and threading.active_count() == 1
            and not current_process().daemon and "fork" in get_all_start_methods())


def forms(routine):
    """The routine for each number in KEPT, made side by side if this system can start processes."""
    each = []
    for _ in KEPT:
        each.append(copy(routine))
        each[-1].spilled = {}
    if can_fork():
        try:
            with ProcessPoolExecutor(min(len(KEPT), os.cpu_count() or 1), mp_context=get_context("fork")) as pool:
                return list(pool.map(fitted, each, KEPT))
        except (OSError, ImportError, ValueError):          # no fork here, or no semaphores
            pass
    return list(map(fitted, each, KEPT))


class Routine:
    """A scheduled method or constructor before linking."""
    def __init__(self, graph, prefix, options, base):
        self.source, self.prefix, self.o = graph, prefix, options
        self.base, self.spilled = base, {}
        self.params = base
        width = min(NARROW, options.width)
        try:
            self.attempt(width)
            self.widen(width, options.width)
        except Spill:
            # Which values go to memory first decides about all that follows, and no rule finds the best ones.
            found = [r for r in forms(self) if r]
            if not found:
                raise ir.IRError(f"{graph.method.name}: cannot schedule the stack")
            self.__dict__ = min(found, key=lambda r: r.cost).__dict__
        self.audit()

    def fit(self, kept):
        """Move values into memory until every block has its stack. `kept` values stay at a place that is too deep.

        A narrow search finds the values. Only then is the full width worth its time.
        """
        width = min(NARROW, self.o.width)
        while True:
            try:
                self.attempt(width)
                break
            except Spill as s:
                live = {x for x in s.stack if x and x not in (SELECTOR, RET)}
                self.evict(s.stack, max(1, len(live)-kept))
        self.reclaim(width)
        self.widen(width, self.o.width)

    def attempt(self, width):
        self.g = touch(spill(self.source, self.spilled))
        if RET in self.params:
            self.enter()
        self.compile(width)

    def effort(self):
        """The length of the code, where a loop counts more."""
        return sum(len(items) * 8**self.g.blocks[b].depth for b, items in self.code.items())

    def reclaim(self, width):
        """Return values to the stack that a loop reads, if the code allows it and gets better.

        The search moves values out at the first place that is too deep, and that may be far
        from the loops that pay for it.
        """
        inside = {}
        for b in self.source.blocks.values():
            for i in b.insts if b.depth else ():
                for a in i.args:
                    if a in self.spilled:
                        inside[a] = inside.get(a, 0) + 8**b.depth
        best = self.g, self.layouts, self.code, self.spilled, self.base
        effort = self.effort()
        for v in sorted(inside, key=lambda v: (-inside[v], self.spilled[v])):
            kept = [x for x in best[3] if x != v]
            self.spilled = {x: self.source.top + 32*k for k, x in enumerate(kept)}
            try:
                self.attempt(width)
            except Spill:
                continue
            if self.effort() < effort:
                best, effort = (self.g, self.layouts, self.code, self.spilled, self.base), self.effort()
        self.g, self.layouts, self.code, self.spilled, self.base = best

    def widen(self, narrow, wide):
        """Search again with the full width, with the same values in memory.

        The cheapest stack of one block can be too deep for a later one. Then the later block is searched narrowly, and
        if it is too deep still, the block that gave it this stack, and so on back to the entry. The narrow search finds
        a way through all blocks, so this ends. Then each of these blocks gets its width back if that is cheaper.
        """
        known, slim = {}, set()
        try:
            return self.compile(wide, known)
        except Spill as s:
            slim.add(s.block)
        self.compile(narrow, known)
        found = [(self.cost, self.layouts, self.code)]

        def attempt(slim):
            self.compile(wide, known, narrow, slim)
            found.append((self.cost, self.layouts, self.code))
            return self.cost
        cost = None
        while cost is None:
            try:
                cost = attempt(slim)
            except Spill as s:
                b = s.block
                while b in slim:
                    b = self.origin.get(b)
                # The stack that a jump has to meet can come from elsewhere. Without any block left this is the narrow result.
                slim |= {b} if b is not None else set(self.g.blocks)
        for b in sorted(slim, key=lambda b: -self.g.blocks[b].depth) if len(slim) > 1 else ():
            try:
                if (c := attempt(slim - {b})) < cost:
                    cost, slim = c, slim - {b}
            except Spill:
                pass
        self.cost, self.layouts, self.code = min(found, key=lambda x: x[0])

    def enter(self):
        """Parameters that live in memory are stored first. Their stack names differ."""
        g = self.g
        self.base = tuple(f"{x}'in" if x in self.spilled else x for x in self.params)
        first = [cfg.Inst("mstore", None, (self.spilled[x], y), write=(self.spilled[x], self.spilled[x]+32))
                 for x, y in zip(self.params, self.base) if x != y]
        if first:
            entry = g.blocks[g.entry]
            g.blocks[g.entry] = replace(entry, insts=first+entry.insts)

    def audit(self):
        """Replay stack depths over the emitted bytes against the planned layouts."""
        def fail(b, why):
            raise AssertionError(f"{self.prefix}/{b}: {why}")
        for b, items in self.code.items():
            depth = len(self.layouts[b])
            for i in items:
                if isinstance(i, tuple):
                    if i[0] == "guard":
                        depth -= 1
                        want = len(i[2])
                    else:
                        if i[1] in ("invoke", "perform"):
                            depth += (i[2].out is not None)-len(i[2].args)
                        elif i[2].attrs.get("handover"):
                            pass    # a jump to a fixed label, and nothing comes after it
                        else:
                            code = [x for x in self.machine(i[1], i[2], i[3]) if isinstance(x, bytes)]
                            depth = evm.effect(code[0], depth) if code else depth
                        want = len(i[3]) + (i[2].out is not None)
                    if depth != want:
                        fail(b, f"depth {depth}, planned {want}")
                else:
                    depth = evm.effect(i, depth)
                if depth is None or depth > 1000:
                    fail(b, "stack underflow or overflow")
            term = self.g.blocks[b].term
            depth -= term[0] == "branch"
            if term[0] == "leave" and depth != 1+len(term[1]):
                fail(b, f"leaves at depth {depth}")
            for t in self.g.targets(self.g.blocks[b]):
                if depth != len(self.layouts[t]):
                    fail(b, f"enters {t} at depth {depth}")

    def evict(self, stack, count):
        """Move values into memory, preferring those rarely used inside loops."""
        g = self.source
        uses = {}
        for b in g.blocks.values():
            for a in [a for i in b.insts for a in i.args] + list(
                    b.term[2] if b.term[0] == "jump" else [b.term[1]] if b.term[0] == "branch" else
                    b.term[1] if b.term[0] == "leave" else []):
                uses[a] = uses.get(a, 0) + 8**b.depth
        known = {i.out for b in g.blocks.values() for i in b.insts} | {
            p for b in g.blocks.values() for p in b.params} | {x for x in self.params if x not in (SELECTOR, RET)}
        stack = [x[:-3] if x and x.endswith("'in") else x for x in stack]
        options = [x for x in dict.fromkeys(stack) if x and x in known and x not in self.spilled]
        if not options:
            raise ir.IRError(f"{g.method.name}: cannot schedule the stack")
        options.sort(key=lambda x: (uses.get(x, 0), -stack.index(x)))
        for v in options[:count]:
            self.spilled[v] = g.top + 32*len(self.spilled)

    def compile(self, width, known=None, narrow=None, slim=()):
        """Schedule all blocks, those in `slim` with the width `narrow`. `known` keeps the answers for the same graph."""
        g = self.g
        s = self.s = Scheduler(g, self.o.weight, width, self.o.sparse, self.o.failures)
        self.layouts, self.code, self.cost = {g.entry: self.base}, {}, 0
        self.origin = {}            # the block that decided the layout of another one
        for b in g.order():
            block = g.blocks[b]
            entry = self.layouts[b]
            target = self.layouts.get(block.term[1]) if block.term[0] == "jump" else None
            s.width = narrow if b in slim else width
            key = b, entry, target, s.width
            if known is None or key not in known:
                try:
                    found = s.schedule(block, entry, target)
                except Spill as e:
                    e.block = b
                    raise
                if known is not None:
                    known[key] = found
            else:
                found = known[key]
            cost, items, final = found
            self.cost += cost * 8**block.depth
            self.code[b] = items
            for i in items:
                if isinstance(i, tuple) and i[0] == "guard" and i[1] != FAIL and i[1] not in self.layouts:
                    self.layouts[i[1]] = i[2]
                    self.origin[i[1]] = b
            if block.term[0] == "jump":
                if block.term[1] not in self.layouts:
                    self.layouts[block.term[1]] = final
                    self.origin[block.term[1]] = b
            elif block.term[0] == "branch":
                self.layouts["end", b] = final
                for t in block.term[2:]:
                    keep = s.live[t]
                    self.layouts[t] = tuple(x if x in keep or x == SELECTOR else None for x in final)
                    self.origin[t] = b

    # Linking
    def label(self, b):
        return FAIL if b == FAIL else f"{self.prefix}/{b}"

    def items(self):
        """Assembly of all blocks, following fallthrough edges where possible."""
        g = self.g
        order, placed, out = g.order(), set(), []
        used = set()
        body = []
        queue = [g.entry]
        rest = [b for b in order if b != g.entry]
        while queue or rest:
            b = queue.pop() if queue else rest.pop(0)
            if b in placed:
                continue
            placed.add(b)
            if b in rest:
                rest.remove(b)
            block = g.blocks[b]
            body.append(("block", b))
            for i in self.code[b]:
                if isinstance(i, bytes):
                    body.append(i)
                elif i[0] == "guard":
                    body += [("ref", self.label(i[1])), ("at", "guard", i[3], i[2]), b"\x57"]
                    used.add(i[1])
                else:
                    body += self.machine(i[1], i[2], i[3])
            t = block.term
            if t[0] == "leave":
                body.append(b"\x56")
            if t[0] == "jump":
                if t[1] in placed:
                    body += [("ref", self.label(t[1])), b"\x56"]
                    used.add(t[1])
                else:
                    queue.append(t[1])
            elif t[0] == "branch":
                body += [("ref", self.label(t[2])), ("at", "branch", cfg.Inst("branch", None), self.label(b)), b"\x57"]
                used.add(t[2])
                if t[3] in placed:
                    body += [("ref", self.label(t[3])), b"\x56"]
                    used.add(t[3])
                else:
                    queue.append(t[3])
        for i in body:
            if isinstance(i, tuple) and i[0] == "block":
                kind = "label" if i[1] in used or i[1] == g.entry and self.base is not None else "data"
                out.append((kind, self.label(i[1])))
            elif isinstance(i, bytes):
                out += fixed.parts(i)
            else:
                out.append(i)
        return out

    def machine(self, op, inst, stack):
        if op in ("invoke", "perform"):
            back = f"{self.prefix}/back~{inst.out or inst.attrs['continuation']}"
            return [("ref", back), ("ref", f"{inst.attrs['function']}/entry"), b"\x56", ("label", back)]
        if op in ("load", "store"):
            name = ("t" if inst.attrs.get("transient") else "s") + op
        elif op == "log":
            name = f"log{len(inst.args)-2}"
        elif op == "deploy":
            return [("deploy",)]
        elif op == "stop" and inst.attrs.get("handover"):
            return [("ref", upgrade.HANDOVER), b"\x56"]
        else:
            name = op
        code = bytes([OPS[name][0]])
        if op in ("call", "staticcall", "create") or inst.attrs.get("transient"):
            return [("at", op, inst, stack), code]
        return [code]


def spill(graph, spilled):
    """A copy of the graph in which the given values live in memory words."""
    if not spilled:
        return graph
    g = copy(graph)
    g.leaves = graph.leaves | {v: ("mem", at) for v, at in spilled.items()}
    g.blocks, g.spilled = {}, spilled
    g.top = graph.top + 32*len(spilled)
    cell = lambda v: (spilled[v], spilled[v]+32)

    def store(v, x):
        return cfg.Inst("mstore", None, (spilled[v], x), write=cell(v))
    for name, b in graph.blocks.items():
        insts = []
        for i in b.insts:
            if i.out in spilled:
                d = g.names("d")
                insts += [replace(i, out=d), store(i.out, d)]
            else:
                insts.append(i)
        term = b.term
        if term[0] == "jump":
            params = graph.blocks[term[1]].params
            moves = [(p, x) for p, x in zip(params, term[2]) if p in spilled and p != x]
            # The edge is a parallel move: read each word before overwriting it.
            lost = {p for p, _ in moves}
            temps = {x: g.names("s") for x in dict.fromkeys(term[2]) if x in lost}
            insts += [cfg.Inst("mload", t, (spilled[x],), read=cell(x)) for x, t in temps.items()]
            insts += [store(p, temps.get(x, x)) for p, x in moves]
            term = "jump", term[1], tuple(temps.get(x, x) for p, x in zip(params, term[2]) if p not in spilled)
        g.blocks[name] = replace(b, params=tuple(p for p in b.params if p not in spilled), insts=insts, term=term,
                                 keeps=tuple(x for x in b.keeps if x not in spilled))
    return g


def touch(graph):
    """Let every memory word that a loop changes exist before the loop.

    Otherwise the first round grows the memory, so it costs more than the others and starts
    from another state. A word that needs this holds nothing: storing a value would have
    grown the memory already.
    """
    heads = [b for b in graph.order() if graph.blocks[b].loop is not None]
    if not heads and not graph.meets:
        return graph
    g = copy(graph)
    g.blocks = dict(graph.blocks)

    def fill(ends, blocks):
        top = max((i.write[1] for b in blocks for i in g.blocks[b].insts if i.write), default=0)
        size = grown(g)
        for p in ends:
            if size[p] < top:
                at = (top+31)//32*32 - 32
                b = g.blocks[p]
                g.blocks[p] = replace(b, insts=[*b.insts, cfg.Inst("mstore", None, (at, 0), write=(at, at+32))])
    for head in heads:
        inside = g.natural(head)
        fill([p for p in g.preds()[head] if p not in inside], inside)
    # Paths that meet go on from one state, so the memory grows before they part.
    for split, between, _ in g.shared().values():
        fill([split], between)
    return g


def grown(g):
    """The memory that certainly exists at the end of every block."""
    order, preds = g.order(), g.preds()
    own = {b: max((i.args[0]+32 for i in g.blocks[b].insts if i.op == "mstore" and isinstance(i.args[0], int)),
                  default=0) for b in order}
    size = dict.fromkeys(order, float("inf"))
    while True:
        new = {b: max(own[b], 0 if b == g.entry else min((size[p] for p in preds[b]), default=0)) for b in order}
        if new == size:
            return size
        size = new


PATHS = 8          # a routine with more paths shares some of them
TWICE = 2          # so many times the paths may come from joins with simple statements in place of a nested one
WORTH = 4          # the code keeps words for a join that saves so many paths: each costs a proof, a word a few gas


def ends(graph, meets):
    """The paths of a routine. The callers of a function go on after each return, with as many paths as a routine may have."""
    return graph.paths(meets, back=PATHS)


def choose_meets(graph, unsaid=frozenset()):
    """Joins whose paths should go on as one: those that save most, until the routine has few paths. Nobody can say what
    the paths to those in `unsaid` have in common."""
    told = [b for b in graph.told() if b not in unsaid]
    # A proof needs some statements whatever the number of paths.
    graph.meets |= {b for b in told if needed(graph, b)}
    graph.meets &= graph.shared().keys()
    told = [b for b in told if b not in graph.meets]
    left = ends(graph, graph.meets)
    while left > PATHS and told:
        best, b = min((ends(graph, graph.meets | {b}), b) for b in told)
        if best >= left:
            break
        graph.meets |= {b}
        left = best
        told.remove(b)
        if b not in graph.shared():
            graph.meets -= {b}
            left = ends(graph, graph.meets)


def needed(graph, b):
    return any(n.attrs.get("needed") for n in graph.blocks[b].notes)


def held(graph, lost):
    """The words that the code has to keep for the statements of joins, for those joins that are worth it."""
    out, left = {}, ends(graph, graph.meets)
    for b, words in lost.items():
        keeps = tuple(sorted({*graph.blocks[b].keeps, *(x for x in words if x not in graph.leaves)}))
        if keeps != graph.blocks[b].keeps and (needed(graph, b) or ends(graph, graph.meets - {b})-left >= WORTH):
            out[b] = keeps
    return out


def compile_body(program, places, method, names, options, prefix, base, guard_value, frames, ways=None, words=None):
    with ir.located(lambda: (method.name, getattr(method, "line", 0))):
        return assembled(program, places, method, names, options, prefix, base, guard_value, frames, ways, words)


def assembled(program, places, method, names, options, prefix, base, guard_value, frames, ways, words):
    given = words.get(prefix) if words and isinstance(method, ir.Function) else None
    body = given.body if given else method.body
    nodes = opt.inline(program, body, names, shared=frames.keys())
    nodes = opt.simplify(nodes, names)
    nodes = opt.lower(nodes, places, names, opt.EXACT in frames)
    available = {}
    if given:
        base = (*base, names("word"))
        method = replace(method, params=base[1:])
        available[opt.Simplify.key(given.load, given.load.args)] = base[-1]
    if words:
        nodes = forward.rewrite(nodes, words, names)
    nodes = opt.optimize(nodes, names, available)
    graph = cfg.build(program, method, nodes, names, guard_value, frames=frames)
    if options.void_returns:
        cfg.void_returns(program, graph)
    if options.swaps:
        if graph.function:
            base = (RET, *compact.swap_top(base[1:], options.swaps.get(prefix)))
        for block in graph.blocks.values():
            for inst in block.insts:
                if inst.op in ("invoke", "perform"):
                    inst.args = compact.swap_top(inst.args, options.swaps.get(inst.attrs["function"]))
    graph.ways = ways or {}
    graph.quiet = options.outline
    from .hints import missing, unsaid
    own = {b: x.keeps for b, x in graph.blocks.items()}
    graph.apart = graph.differing()

    def made(meets, more):
        """The routine with these joins, whose statements need `more` words in reach."""
        graph.meets = meets
        for b, keeps in own.items():
            graph.blocks[b].keeps = more.get(b, keeps)
        graph.apart = graph.differing()
        return Routine(graph, prefix, options, base)

    def chosen(without):
        """The best joins that somebody can describe, without some, and those of them with a choice in a condition."""
        more = {}
        while True:
            graph.meets = frozenset()
            choose_meets(graph, without)
            meets, more = graph.meets, {b: x for b, x in more.items() if b in graph.meets}
            try:
                routine = made(meets, more)
            except ir.IRError:      # so many words are out of the reach of the stack
                if not more:
                    raise
                without, more = without | more.keys(), {}
                continue
            lost, tangled = unsaid(routine) if meets else ({}, frozenset())
            if not lost:
                return routine, meets, more, without, tangled
            # Without the others another choice can be better.
            new = held(graph, lost)
            without, more = without | (lost.keys() - new.keys()), more | new

    routine, meets, more, without, tangled = chosen(frozenset())
    if tangled:
        # The solvers can need minutes for such a statement. Joins further inside say the same in small steps, but they
        # save fewer paths, so they have to be worth it.
        few = ends(graph, meets)
        while tangled:
            other, _, _, without, tangled = chosen(without | tangled)
        if ends(graph, graph.meets) < TWICE*few:
            routine = other
        else:
            routine = made(meets, more)
    while lost := missing(routine):
        new = {b: tuple(sorted({*graph.blocks[b].keeps, *(x for x in xs if x not in graph.leaves)})) for b, xs in lost.items()}
        if all(xs == graph.blocks[b].keeps for b, xs in new.items()):
            break
        for b, xs in new.items():
            graph.blocks[b].keeps = xs
        graph.apart = graph.differing()
        routine = Routine(graph, prefix, options, base)
    return routine


def invoked(nodes, out):
    """Count the calls of each function in a body."""
    for n in nodes:
        if n.op == "invoke":
            name = n.attrs["function"]
            out[name] = out.get(name, 0)+1
        for b in n.blocks:
            invoked(b, out)
    return out


def functions(program):
    """The functions that are called more than once, callees first."""
    count = {}
    for m in [*program.methods, *([program.receive] if program.receive else [])]:
        invoked(m.body, count)
    todo = list(count)
    for f in todo:
        for g, k in invoked(program.functions[f].body, {}).items():
            count[g] = count.get(g, 0)+k
            if g not in todo:
                todo.append(g)
    wanted = {f for f, k in count.items() if k > 1 and program.functions[f].shared}
    out = []
    bodies = [m.body for m in [*program.methods, *([program.receive] if program.receive else [])]]
    if sum(map(opt.divisions, bodies + [program.functions[f].body for f in todo])) > 1:
        out.append(opt.EXACT)

    def visit(name, path=()):
        if name in path:
            raise ir.IRError(f"function {name} is recursive")
        for g in invoked(program.functions[name].body, {}):
            visit(g, (*path, name))
        if name in wanted and name not in out:
            out.append(name)
    for f in todo:
        visit(f)
    return out


def dispatcher(methods, options, fallback):
    """Selector search. Small sets are compared in sequence, larger ones split first."""
    weight = lambda m: options.weights.get(m.signature, 1)
    last = []

    def search(ms, items):
        if len(ms) <= 5:
            ms = sorted(ms, key=lambda m: -weight(m))
            for m in ms[:-1]:
                items += [b"\x80" + evm.push(m.selector) + b"\x14", ("ref", f"{m.signature}/{entry[m.signature]}"), b"\x57"]
            m = ms[-1]
            items += [evm.push(m.selector) + b"\x18", ("ref", fallback), b"\x57", ("fall", m.signature)]
            last.append(m.signature)
            return
        ms = sorted(ms, key=lambda m: m.selector)
        half = len(ms)//2
        name = f"split{ms[half].selector:x}"
        items += [b"\x80" + evm.push(ms[half].selector) + b"\x11", ("ref", name), b"\x57"]  # selector < mid
        search(ms[half:], items)
        items.append(("label", name))
        search(ms[:half], items)
    entry = {}
    return search, entry, last


def usage(program):
    """Static access counts, loops weighted, to order storage families."""
    counts = {}

    def scan(nodes, scale):
        for n in nodes:
            if n.op in ("sload", "sstore", "tload", "tstore"):
                counts[n.attrs["family"]] = counts.get(n.attrs["family"], 0) + scale
            if n.op == "invoke":
                scan(program.functions[n.attrs["function"]].body, scale)
            for b in n.blocks:
                scan(b, scale*(8 if n.op == "loop" else 1))
    for m in program.methods:
        scan(m.body, 1)
    return counts


def created(nodes):
    """Contracts that a body creates."""
    return {n.attrs["name"] for n in nodes if n.op == "create"} | {x for n in nodes for b in n.blocks for x in created(b)}


def children(program):
    """Contracts that a program creates."""
    bodies = [*program.methods, *program.functions.values(), *([program.receive] if program.receive else [])]
    return sorted(set().union(*(created(b.body) for b in bodies)))


def unlocked(program):
    """The question for the lock and all methods without it, if each of them asks it first and never looks at the answer
    again. Else nothing. Checks of the arguments may come before it: they refuse in the same way, so nobody sees the order."""
    out, first = {}, None
    for name, m in [*([("receive", program.receive)] if program.receive else []), *((m.signature, m) for m in program.methods)]:
        k = 0
        while k < len(m.body) and (m.body[k].op in ir.PURE or opt.guard(m.body[k])):
            k += 1
        load, free, test = (*m.body[k:k+3], None, None, None)[:3]
        if not (test and load.op == "tload" and load.attrs["family"] == ir.LOCK and free.op == "iszero" and free.args == load.out
                and opt.guard(test) and test.args == free.out):
            return None, None
        rest = m.body[:k]+m.body[k+3:]
        if not rest or {load.out[0], free.out[0]} & named(rest):
            return None, None
        first = first or load
        out[name] = replace(m, body=rest)
    return first, out or None


def reserved(program):
    """The program without the common question for the lock, and a function that puts it back in front of every method.

    A piece could begin with the test behind this question. Then the methods would no longer ask in the same words, and each
    would ask on its own.
    """
    bare = unlocked(program)[1]
    if not bare:
        return program, lambda other: other
    title = lambda m, whole: "receive" if m is whole.receive else m.signature
    every = lambda whole, change: replace(whole, methods=[change(m, title(m, whole)) for m in whole.methods],
                                          receive=whole.receive and change(whole.receive, "receive"))
    asked = {}

    def without(m, name):
        rest = {id(n) for n in bare[name].body}
        asked[name] = [n for n in m.body if id(n) not in rest]
        return bare[name]
    return every(program, without), lambda other: every(other, lambda m, name: replace(m, body=asked[name]+m.body))


def named(nodes):
    """All words that these nodes read."""
    return {a for n in nodes for a in n.args} | {a for n in nodes for b in n.blocks for a in named(b)}


class Build:
    """One contract, whose routines can be compiled apart from each other and linked in any combination."""
    def __init__(self, program, options, places, library):
        self.program, self.options, self.names = program, options, opt.Names()
        self.tail = b""
        program.library = {}
        for name in children(program):
            if name not in (library or {}):
                raise ir.IRError(f"{program.name} creates {name}, which is not in the library")
            self.tail = library[name].creation + self.tail
            program.library[name] = library[name].creation, len(self.tail)
        self.fixed = {}         # fields that stand in the code, see fixed.py
        if places is None and options.fixed:
            self.fixed = engraved(program, self.names, options.stored)
        self.places = places or layout.allocate(program.families.values(), usage(program), options.packing, self.fixed, program.rows)
        # One shared value check is cheaper to deploy, one per method is cheaper to run.
        free = [m for m in program.methods if m.mutability != "payable"]
        self.shared = (len(free) == len(program.methods) and not program.receive
                       and (2*len(free)-4)*216 > 10*options.runs)
        self.functions = functions(program)
        self.words = forward.plan(program, self.places, self.functions) if options.forward else {}
        self.ways = {}
        self.closed, bare = unlocked(program) if options.failures else (False, None)
        # The method reached by falling through has consumed the selector.
        search, entry, self.last = dispatcher(program.methods, options, FAIL)
        if program.methods:
            entry.update({m.signature: "?" for m in program.methods})
            search(program.methods, [])
        self.methods = bare or {**({"receive": program.receive} if program.receive else {}), **{m.signature: m for m in program.methods}}

    def function(self, name, frames, options):
        if name == opt.EXACT:
            params = "hi", "lo", "d", "r"
            body = opt.exact("q", *params, self.names, 0) + [ir.Node("return", args=("q",))]
            f = ir.Function(opt.EXACT, params, 1, body, shared=True)
        else:
            f = self.program.functions[name]
        with part("function", name):
            return compile_body(self.program, self.places, f, self.names, options, name, (RET, *f.params),
                                False, frames, self.ways if options.outline else {}, self.words)

    def method(self, name, frames, options):
        m = self.methods[name]
        base = () if name == "receive" or name in self.last else (SELECTOR,)
        with part(*(("receive", "") if name == "receive" else ("method", name))):
            return compile_body(self.program, self.places, m, self.names, options, name, base,
                                name != "receive" and m.mutability != "payable" and not self.shared, frames,
                                self.ways if options.outline else {}, self.words)

    def link(self, routines, shares, weight):
        """The contract made of these routines. `weight` is the price of a byte."""
        program = self.program
        items = [b"\x34", ("ref", FAIL), b"\x57"] if self.shared else []
        unnamed = FAIL
        if self.closed:
            # All of them refuse a call while the lock is set, so this is asked once.
            node = self.closed
            slot = self.places[ir.LOCK].base
            look = cfg.Inst("load", node.out[0], (slot,), attrs={"family": f"{ir.LOCK}+0", "transient": True, "logical": node}, line=node.line)
            items += [evm.push(slot), ("at", "load", look, ()), b"\x5c", ("ref", FAIL), b"\x57"]
        if program.receive:
            receiver = routines["receive"]
            plain = receiver.label(receiver.g.entry)
            if program.any:
                unnamed = plain
            # Less than four bytes name no method, even if zeros behind them would.
            items += [b"\x60\x04\x36\x10" if program.any else b"\x36\x15", ("ref", plain), b"\x57"]
        search, entry, last = dispatcher(program.methods, self.options, unnamed)
        entry.update({m.signature: routines[m.signature].g.entry for m in program.methods})
        prologue = []
        if program.methods:
            items.append(DISPATCH)
            search(program.methods, prologue)
        else:
            prologue += [("ref", unnamed), b"\x56"]
        placed, falls = set(), None
        for i in prologue:
            if i[0] == "fall" if isinstance(i, tuple) else False:
                body = routines[i[1]].items()
                items += [("data", body[0][1])] + body[1:]
                placed.add(i[1])
                if FAIL not in placed:
                    falls = body[0][1]
                    items += [("label", FAIL), b"\x5f\x5f\xfd"]
                    placed.add(FAIL)
            else:
                items.append(i)
        if FAIL not in placed:
            items += [("label", FAIL), b"\x5f\x5f\xfd"]
        for m in program.methods:
            if m.signature not in placed:
                items += routines[m.signature].items()
        if program.receive:
            items += receiver.items()
        for name, r in shares.items():
            body = r.items()
            items += [("label", f"{name}/entry"), ("data", body[0][1])] + body[1:]
        items = (upgrade.prologue(program.version) if program.version else []) + share_tails(items, weight, self.options.failures)
        items, moved = straight(items) if self.options.failures else (items, {})
        if self.options.aliases and not program.version and not self.options.search:
            items = compact.returns(items, {r.label(r.g.entry) for r in routines.values()})
        graves = fixed.entries(self.fixed)[0]
        items += fixed.missing(items, [fixed.bytes_of(program, *g[:2]) for g in graves],
                               [(k, n) for p in self.places.values() for _, k, sizes, *_ in p.code if (n := prod(sizes))])
        items += [("data", "library"), self.tail] if self.tail else []
        items = near(items, falls, weight) if self.options.failures else items
        items = compact.adjacent(items) if self.options.adjoin else items
        runtime, marks, spots = link(items)
        marks |= {x: marks[y] for x, y in moved.items()}
        holes, spots = [(x[0], *x[1][1:]) for x in spots if len(x) == 2], [x for x in spots if len(x) > 2]
        creation, start = construct(program, self.places, self.names, self.options, runtime, self.fixed, holes)
        out = Output(creation, runtime, self.places, None, program,
                     sum(len(r.spilled) for r in [*routines.values(), *shares.values()]),
                     tuple((at, w, graves[k]) for at, k, w in holes))
        from .hints import describe
        out.hints = describe(program, self.places, routines, shares, runtime, creation, start, marks, spots, self.shared,
                             out.holes, {k: (at, w) for at, k, w in reversed(holes)})
        for f in program.limbs:
            out.hints["places"][f+".lo"]["part"] = "limbLow"
            out.hints["places"][f+".hi"]["part"] = "limbHigh"
        return out


def engraved(program, names, stored=()):
    """The fields that stand in the code, see fixed.py."""
    return fixed.choose(program, opt.simplify(opt.inline(program, founder(program).body, names), names), names, stored)


def compile(program, options=None, places=None, library=None):
    """`library` gives the outputs of the contracts that this one creates.

    A field can take more bytes in the code than its reads from a slot do, and so can fields that share a slot. If the chain
    would not accept the contract, the first ones go back into the storage, and then each field gets a slot of its own."""
    options = options or Options()
    room = START - 32*len(founder(program).words())
    engraves = options.fixed and bool(program.others or fixed.candidates(program))
    ways = [(), *[("fixed",)]*engraves]
    if options.packing and places is None and not program.version:
        ways.append((*ways[-1], "packing"))
    if engraves and not program.others:
        # Every value takes its bytes in the code, whatever form that has.
        if sum(prod(sizes)*fixed.bytes_of(program, *f) for f, sizes in engraved(program, opt.Names(), options.stored).items()) > LIMIT:
            ways = ways[1:]
    long, short = None, []
    for left in ways:
        try:
            out = composed(program, replace(options, **dict.fromkeys(left, False)), places, library)
        except ir.TooLong as exc:
            short.append(exc)
            continue
        out.left = left
        if len(out.creation) <= room:
            return out
        long = long or out
    if long:
        return long
    raise min(short, key=lambda exc: exc.bytes)


def composed(program, options, places, library):
    if program.others and places is None:
        from .choose import reduce
        program = reduce(program, options, library)
    if options.fixed and places is None:
        from .choose import gather
        program = gather(program, options, library)
    if options.packing and places is None and options.deadlines:
        from . import deadlines
        fields, candidate = deadlines.select(program, options)
        if fields:
            # Repeated escape tests make sharing code more valuable.
            price = options.byte_price or min(4, 3*Options.runs/options.runs)
            try:
                out = packed(deadlines.encode(candidate, fields), replace(options, byte_price=price), places, library)
            except ir.IRError:
                pass
            else:
                if len(out.creation) <= START - 32*len(founder(program).words()):
                    for f in fields:
                        out.hints["places"][f+".low"]["part"] = "compact"
                        out.hints["places"][f+".spill"]["part"] = "spill"
                    return out
    return packed(program, options, places, library)


def packed(program, options, places, library):
    if options.packing and places is None:
        from .choose import length, SMALL
        from .share import share
        from .lanes import encode
        shared = share(program, options)
        program = encode(shared)
        # Large selectors repeat masks and read-modify-write sequences. Share
        # even small blocks, without pricing every instruction as a cold path.
        if program is not shared and not options.search and length(program) > SMALL:
            options = replace(options, byte_price=5, results=4, compact_lanes=True)
    if options.identity:
        from .identity import specialize
        specialized = specialize(program)
        if specialized is not program:
            # Keep the layout if the extra branch would cross either size limit.
            try:
                out = compiled(specialized, replace(options, adjoin=True), places, library)
            except ir.TooLong:
                pass
            else:
                if len(out.creation) <= START - 32*len(founder(program).words()):
                    return out
    return compiled(program, options, places, library)


def compiled(program, options, places, library):
    out = outlined(program, options, places, library)
    out.bare = program
    return out


def outlined(program, options, places, library):
    if not options.outline:
        return formed(program, options, places, library)
    from .outline import bodies, share
    price, least = (22, 8) if options.compact_lanes else (options.weight, 20)
    barred, (bare, whole) = set(), reserved(program) if options.failures else (program, lambda other: other)
    while True:
        # A call needs its words in reach of the stack. A routine that has no room for that keeps its statements.
        try:
            short = whole(share(bare, price, barred, least=least, results=options.results, once=options.failures))
        except ir.IRError:
            return formed(program, options, places, library)
        try:
            return formed(short, options, places, library)
        except ir.IRError as exc:
            new = set(short.functions)-set(program.functions)
            if not new:
                raise
            part = getattr(exc, "part", None)
            barred |= {part} if part and part not in barred and part[1] not in new else set(bodies(program))


@contextmanager
def part(kind, name):
    """Notes in a refusal which body of the program it is about."""
    try:
        yield
    except ir.IRError as exc:
        exc.part = kind, name
        raise


def scheduled(build, options):
    """All methods and shared functions, a second time if another order of arguments saves moves on the stack."""
    shares, frames = {}, {}
    for name in build.functions:
        shares[name] = build.function(name, frames, options)
        frames[name] = shares[name].g.top
        build.ways[name] = shares[name].source.through()
    methods = {m: build.method(m, frames, options) for m in build.methods}
    if options.order_calls and not options.swaps and (swaps := compact.argument_order(methods, shares)):
        return scheduled(build, replace(options, swaps=swaps))
    return methods, shares


def formed(program, options, places, library):
    build = Build(program, options, places, library)
    if not options.search:
        out = build.link(*scheduled(build, options), options.weight)
        if len(out.runtime) <= LIMIT:
            return out
    from .choose import choose
    return choose(build)


ENDS = {b"\xf3", b"\xfd", b"\x00", b"\x56", b"\xfe"}


def straight(items):
    """Leave out blocks that only jump on. Who jumps there goes to the end of the way at once.

    A block that several others enter stays, since the hints may describe it.
    """
    seen = [k for k, i in enumerate(items) if not (isinstance(i, tuple) and i[0] == "at")]
    count, moved, gone = {}, {}, set()
    for i in items:
        if isinstance(i, tuple) and i[0] == "ref":
            count[i[1]] = count.get(i[1], 0)+1
    for a, b, c, d in zip(seen, seen[1:], seen[2:], seen[3:]):
        before, label, ref, jump = (items[k] for k in (a, b, c, d))
        if before in ENDS and label[0] == "label" and count.get(label[1]) == 1 and ref[0] == "ref" and jump == b"\x56" and ref[1] != label[1]:
            moved[label[1]] = ref[1]
            gone |= set(range(b, d+1))

    def end(x):
        seen = set()
        while x in moved:
            if x in seen:
                return None
            seen.add(x)
            x = moved[x]
        return x
    if any(end(x) is None for x in moved):
        return items, {}
    out = [("ref", end(i[1]), *i[2:]) if isinstance(i, tuple) and i[0] == "ref" else i for k, i in enumerate(items) if k not in gone]
    return out, {x: end(x) for x in moved}


def near(items, start, weight):
    """Let the refusal without a reason stand on the first page if that saves bytes, so that every check reaches it by a
    short jump. Then the method that the dispatcher falls into is entered by a jump, too. `start` is its entry.
    """
    if start is None:
        return items
    code, marks, _ = link(items)
    i, j = items.index(("data", start)), items.index(("label", FAIL))
    if (marks[FAIL] < 256 or j <= i or items[i-2:i] != [("ref", FAIL), b"\x57"] or items[i-3][-1:] != b"\x18"
            or items[j+1:j+4] != [b"\x5f", b"\x5f", b"\xfd"]):
        return items
    test = [items[i-3][:-1]] if len(items[i-3]) > 1 else []
    other = [*items[:i-3], *test, b"\x14", ("ref", start), b"\x57", *items[j:j+4], ("label", start), *items[i+1:j], *items[j+4:]]
    return other if weight*(len(code)-len(link(other)[0])) > 1 else items


def share_tails(items, weight, failures=False):
    """Let straight code that ends in the same instructions as another piece jump into it.

    The bytes after the jump are the same, so nothing else has to be compared.
    A jump costs 12 gas, and `weight` is the price of a byte. Before a revert only the bytes count.
    """
    price = lambda saved, last: saved if failures and last == b"\xfd" else saved*weight - 12
    runs, run, k = [], [], 0        # lists of tokens, labels stand alone
    for i in items:
        if isinstance(i, bytes):
            at = 0
            while at < len(i):
                n = 1 + (i[at]-0x5f if 0x60 <= i[at] <= 0x7f else 0)
                run.append(i[at:at+n])
                at += n
                if run[-1] in ENDS:
                    runs.append(run)
                    run = []
        elif i[0] in ("label", "data"):
            runs += [run, [i]]
            run = []
        else:
            run.append(i)
    runs.append(run)
    seen = lambda x: not (isinstance(x, tuple) and x[0] == "at")
    size = lambda x: len(x) if isinstance(x, bytes) else 3 if x[0] == "ref" else x[2]+1 if x[0] == "hole" else 0
    tails = {}
    for r in range(len(runs)):
        if runs[r] and runs[r][-1] in ENDS:
            tails[r] = [x for x in runs[r] if seen(x)][::-1]
    while True:
        order = sorted(tails, key=lambda r: [repr(x) for x in tails[r]])
        best = 0, None
        for a, b in zip(order, order[1:]):
            n = saved = 0
            for x, y in zip(tails[a], tails[b]):
                if x != y or x[0] == "label":
                    break
                n, saved = n+1, saved+size(x)
            # The last jump of a merged pair is no gain by itself.
            if n < len(tails[b]) or n < len(tails[a]) or failures and tails[a][0] == b"\xfd":
                best = max(best, (price(saved-5, tails[a][0]), (a, b, n)), key=lambda x: x[0])
        if best[1] is None:
            break
        _, (a, b, n) = best
        if n == len(tails[b]):
            a, b = b, a
        k += 1
        name = f"tail~{k}"

        def cut(run):
            """Position of the shared part, markers that belong to it included."""
            at, left = len(run), n
            while left:
                at -= 1
                left -= seen(run[at])
            while at and not seen(run[at-1]):
                at -= 1
            return at
        # The surviving copy is split, so that later rounds may share its tail as well.
        i = cut(runs[a])
        runs[a][i:i] = [("label", name)]
        j = cut(runs[b])
        runs[b][j:] = [("ref", name), b"\x56"]
        tails[a] = [x for x in runs[a] if seen(x)][::-1]
        tails[b] = [x for x in runs[b] if seen(x)][::-1]
    return [x for r in runs for x in r]


def link(items, extra=()):
    """Assemble, and locate the ("at", …) markers, which occupy no bytes, and the first byte of every ("hole", …)."""
    plain, spots = [], []
    for k, i in enumerate(items):
        if isinstance(i, tuple) and i[0] == "at":
            plain.append(("data", f"@{k}"))
            spots.append((f"@{k}", i))
        elif isinstance(i, tuple) and i[0] == "hole":
            plain += [bytes([0x5f+i[2]]), ("data", f"@{k}"), bytes(i[2])]
            spots.append((f"@{k}", (None, i)))
        elif i != b"":
            plain.append(i)
    code, labels = evm.assemble(plain)
    return code, labels, [(labels[name], *i[1:]) for name, i in spots]


def founder(program):
    return program.constructor or ir.Method("constructor", body=[ir.Node("return")])


def construct(program, places, names, options, runtime, fields={}, holes=()):
    """The creation code. It fills the `holes` of the runtime with the last values of `fields`, see fixed.py."""
    m = founder(program)
    words = m.words()
    nodes = opt.simplify(opt.inline(program, m.body, names), names)
    if fields:
        nodes = fixed.settle(nodes, fields, names)
    nodes = opt.simplify(opt.lower(nodes, places, names), names)
    b = cfg.Builder(program, names, m, True)
    b.graves = (len(runtime), holes) if holes else None
    prologue = []
    if m.mutability != "payable":
        b.leaves["callvalue"] = "callvalue",
        b.guard("callvalue", FAIL, m.line)
    if words:
        # Arguments follow the runtime. Copy them above everything the body uses.
        base = 32*8
        for k, (t, n) in enumerate(words):
            b.leaves[n] = "mem", base+32*k
        b.leaves["codesize"] = "codesize",
        b.guard(b.add("lt", "codesize", ("end",), out=True), FAIL, m.line)
        prologue = [evm.push(32*len(words)), ("ref", "args"), evm.push(base), b"\x39"]
        bad = []
        for t, n in words:
            b.check_type(t, n, bad)
        for x in bad:
            b.guard(x, FAIL, m.line)
    b.body(nodes)
    size = len(runtime)
    # ("end",) is only known after layout, so iterate on the total length.
    end = size+32*len(words)+64
    top = None      # where the copy of the runtime begins whose holes are filled
    tried = set()
    while True:
        g = fresh_graph(b, end, size, top)
        r = Routine(g, "init", options, ())
        if holes and r.g.top > (top or g.top):      # above the words that the stack has no room for
            top = r.g.top
            continue
        items = [i for i in prologue]
        body = r.items()
        items += [("data", body[0][1])] + body[1:]
        final = []
        for i in items:
            if i == ("deploy",):
                n, off = evm.push(size), ("ref", "runtime")
                final += [n, b"\x80", off, b"\x5f\x39\x5f\xf3"]
            else:
                final.append(i)
        final += [("label", FAIL), b"\x5f\x5f\xfd"] if any(i == ("ref", FAIL) for i in final) else []
        tail = [("data", "runtime"), runtime, ("data", "args")] if runtime else [("data", "runtime"), ("data", "args")]
        code, marks, _ = link(final+tail)
        got = marks["args"]+32*len(words)
        if got < end and got in tried:
            # An address can equal another number of the code, which makes the code shorter, and then it is another
            # address. Bytes that nobody reaches keep it where it is.
            code, marks, _ = link(final+[bytes(end-got)]+tail)
            if marks["args"]+32*len(words) != end:
                raise ir.IRError("the length of the creation code does not settle")
            got = end
        if got == end or not (words or holes):
            return code, marks["runtime"]
        tried.add(end)
        end = got


def fresh_graph(b, end, size=0, top=None):
    b = deepcopy(b)
    if b.scratch > 256:
        raise ir.IRError("constructor needs more scratch memory than reserved")
    b.scratch = max(b.scratch, 256+32*len(b.m.words())) if b.m.words() else b.scratch
    top = top or b.scratch + 32*sum(b.arrays.values())
    args = end-32*len(b.m.words())
    known = {("end",): end, ("args",): args, ("runtime",): args-size}

    def settled(a):
        return top+a[1] if isinstance(a, tuple) and a[0] == "image" else known.get(a, a)
    for block in b.blocks.values():
        for i in block.insts:
            i.args = tuple(map(settled, i.args))
            i.read, i.write = i.read and tuple(map(settled, i.read)), i.write and tuple(map(settled, i.write))
    g = cfg.Graph(b)
    g.resolve()
    g.tidy()
    return g
