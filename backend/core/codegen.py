"""The universal IR to EVM compiler: passes, scheduling, dispatch and creation code."""
from dataclasses import dataclass, field
import hashlib

from . import cfg, evm, ir, layout, opt
from .cfg import FAIL
from .evm import OPS, constant
from .stack import Scheduler, Spill

SELECTOR = "$sel"       # the word a dispatcher leaves under every method
DISPATCH = b"\x5f\x35\x60\xe0\x1c"


@dataclass
class Options:
    runs: int = 200             # expected calls per deployment, sets the price of a byte
    width: int = 48
    packing: bool = True
    weights: dict = field(default_factory=dict)     # expected calls per method

    @property
    def weight(self):
        """Gas per byte of code, spread over the expected calls."""
        return max(0.05, min(4.0, 216/self.runs))


@dataclass
class Output:
    creation: bytes
    runtime: bytes
    places: dict
    hints: dict
    program: ir.Program


class Routine:
    """A scheduled method or constructor before linking."""
    def __init__(self, graph, prefix, options, base):
        self.g, self.prefix, self.o = graph, prefix, options
        self.base = base
        while True:
            try:
                self.compile()
                return
            except Spill as s:
                self.spill(s.stack)

    def compile(self):
        g = self.g
        s = self.s = Scheduler(g, self.o.weight, self.o.width)
        self.layouts, self.code = {g.entry: self.base}, {}
        for b in g.order():
            block = g.blocks[b]
            entry = self.layouts[b]
            target = self.layouts.get(block.term[1]) if block.term[0] == "jump" else None
            cost, items, final = s.schedule(block, entry, target)
            self.code[b] = items
            for i in items:
                if isinstance(i, tuple) and i[0] == "guard" and i[1] != FAIL and i[1] not in self.layouts:
                    self.layouts[i[1]] = i[2]
            if block.term[0] == "jump":
                self.layouts.setdefault(block.term[1], final)
            elif block.term[0] == "branch":
                for t in block.term[2:]:
                    keep = s.live[t]
                    self.layouts[t] = tuple(x if x in keep or x == SELECTOR else None for x in final)

    def spill(self, stack):
        """Move one value into memory, preferring values rarely used inside loops."""
        g = self.g
        uses = {}
        for b in g.blocks.values():
            for a in [a for i in b.insts for a in i.args] + list(
                    b.term[2] if b.term[0] == "jump" else [b.term[1]] if b.term[0] == "branch" else []):
                uses[a] = uses.get(a, 0) + 8**b.depth
        options = [x for x in dict.fromkeys(stack) if x and x != SELECTOR and x not in g.leaves]
        if not options:
            raise ir.IRError(f"{g.method.name}: cannot schedule the stack")
        v = min(options, key=lambda x: (uses.get(x, 0), -stack.index(x)))
        at = g.top
        g.top += 32
        g.leaves[v] = "mem", at
        g.spilled[v] = at
        cell = (at, at+32)
        for b in g.blocks.values():
            if v in b.params:
                k = b.params.index(v)
                b.params = b.params[:k] + b.params[k+1:]
                for c in g.blocks.values():
                    if c.term[0] == "jump" and c.term[1] == b.id:
                        args = list(c.term[2])
                        x = args.pop(k)
                        # Read every spilled argument before this store can change it.
                        for j, y in enumerate(args):
                            if y == v:
                                args[j] = g.names("s")
                                c.insts.append(cfg.Inst("mload", args[j], (at,), read=cell))
                        if x != v:
                            c.insts.append(cfg.Inst("mstore", None, (at, x), write=cell))
                        c.term = "jump", b.id, tuple(args)
                return self.reads()
            for k, i in enumerate(b.insts):
                if i.out == v:
                    i.out = g.names("d")
                    b.insts.insert(k+1, cfg.Inst("mstore", None, (at, i.out), write=cell))
                    return self.reads()
        raise ir.IRError(f"{g.method.name}: cannot spill {v}")

    def reads(self):
        """Uses of a spilled value depend on its stores, so order them explicitly."""
        spans = {v: (at, at+32) for v, at in self.g.spilled.items()}
        for b in self.g.blocks.values():
            stores = {i.write for i in b.insts if i.op == "mstore" and i.write in spans.values()}
            if not stores:
                continue
            out = []
            fresh = {}
            for i in b.insts:
                args = []
                for a in i.args:
                    if a in spans and spans[a] in stores and i.op != "mload":
                        if a not in fresh:
                            fresh[a] = self.g.names("s")
                            out.append(cfg.Inst("mload", fresh[a], (spans[a][0],), read=spans[a]))
                        a = fresh[a]
                    args.append(a)
                i.args = tuple(args)
                if i.op == "mstore" and i.write in stores:
                    fresh = {a: n for a, n in fresh.items() if spans[a] != i.write}
                out.append(i)
            b.insts = out
            t = b.term
            sub = lambda a: fresh.get(a, a)
            if t[0] == "jump":
                b.term = "jump", t[1], tuple(sub(a) for a in t[2])
            elif t[0] == "branch":
                b.term = "branch", sub(t[1]), *t[2:]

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
            if t[0] == "jump":
                if t[1] in placed:
                    body += [("ref", self.label(t[1])), b"\x56"]
                    used.add(t[1])
                else:
                    queue.append(t[1])
            elif t[0] == "branch":
                body += [("ref", self.label(t[2])), b"\x57"]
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
            else:
                out.append(i)
        return out

    @staticmethod
    def machine(op, inst, stack):
        if op in ("load", "store"):
            name = ("t" if inst.attrs.get("transient") else "s") + op
        elif op == "log":
            name = f"log{len(inst.args)-2}"
        elif op == "deploy":
            return [("deploy",)]
        else:
            name = op
        code = bytes([OPS[name][0]])
        return [("at", op, inst, stack), code] if op in ("call", "staticcall", "create") else [code]


def compile_body(program, places, method, names, options, prefix, base, guard_value, constructor=False):
    nodes = opt.inline(program, method.body, names)
    nodes = opt.simplify(nodes, names)
    nodes = opt.simplify(opt.lower(nodes, places, names), names)
    graph = cfg.build(program, method, nodes, names, guard_value, constructor)
    return Routine(graph, prefix, options, base)


def dispatcher(methods, options, fallback):
    """Selector search. Small sets are compared in sequence, larger ones split first."""
    weight = lambda m: options.weights.get(m.name, 1)
    last = []

    def search(ms, items):
        if len(ms) <= 5:
            ms = sorted(ms, key=lambda m: -weight(m))
            for m in ms[:-1]:
                items += [b"\x80" + evm.push(m.selector) + b"\x14", ("ref", f"{m.name}/{entry[m.name]}"), b"\x57"]
            m = ms[-1]
            items += [evm.push(m.selector) + b"\x18", ("ref", fallback), b"\x57", ("fall", m.name)]
            last.append(m.name)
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


def compile(program, options=None, places=None):
    options = options or Options()
    names = opt.Names()
    places = places or layout.allocate(program.families.values(), usage(program), options.packing)
    # One shared value check is cheaper to deploy, one per method is cheaper to run.
    free = [m for m in program.methods if m.mutability != "payable"]
    shared = (len(free) == len(program.methods) and not program.receive
              and (2*len(free)-4)*216 > 10*options.runs)
    search, entry, last = dispatcher(program.methods, options, FAIL)
    items = [b"\x34", ("ref", FAIL), b"\x57"] if shared else []
    if program.receive:
        items += [b"\x36\x15", ("ref", "receive/entry"), b"\x57"]
    routines = {}
    # The method reached by falling through has consumed the selector.
    trial = []
    if program.methods:
        entry.update({m.name: "?" for m in program.methods})
        search(program.methods, trial)
    for m in program.methods:
        base = () if m.name in last else (SELECTOR,)
        r = compile_body(program, places, m, names, options, m.name, base,
                         m.mutability != "payable" and not shared)
        routines[m.name] = r
        entry[m.name] = r.g.entry
    prologue = []
    last.clear()
    if program.methods:
        items.append(DISPATCH)
        search(program.methods, prologue)
    else:
        prologue.append(("ref", FAIL))
        prologue.append(b"\x56")
    placed = set()
    for i in prologue:
        if i[0] == "fall" if isinstance(i, tuple) else False:
            body = routines[i[1]].items()
            items += [("data", body[0][1])] + body[1:]
            placed.add(i[1])
            if FAIL not in placed:
                items += [("label", FAIL), b"\x5f\x5f\xfd"]
                placed.add(FAIL)
        else:
            items.append(i)
    if FAIL not in placed:
        items += [("label", FAIL), b"\x5f\x5f\xfd"]
    for m in program.methods:
        if m.name not in placed:
            items += routines[m.name].items()
    if program.receive:
        r = routines["receive"] = compile_body(program, places, program.receive, names, options, "receive", (), False)
        body = r.items()
        items += [("label", "receive/entry")] + body[1:]
    runtime, marks, spots = link(items)
    creation, start = construct(program, places, names, options, runtime)
    out = Output(creation, runtime, places, None, program)
    from .hints import describe
    out.hints = describe(program, places, routines, runtime, creation, start, marks, spots, shared)
    return out


def link(items, extra=()):
    """Assemble, and locate the ("at", …) markers. They occupy no bytes."""
    plain, spots = [], []
    for k, i in enumerate(items):
        if isinstance(i, tuple) and i[0] == "at":
            plain.append(("data", f"@{k}"))
            spots.append((f"@{k}", i))
        elif i != b"":
            plain.append(i)
    code, labels = evm.assemble(plain)
    return code, labels, [(labels[name], *i[1:]) for name, i in spots]


def construct(program, places, names, options, runtime):
    m = program.constructor or ir.Method("constructor", body=[ir.Node("return")])
    words = m.words()
    nodes = opt.simplify(opt.inline(program, m.body, names), names)
    nodes = opt.simplify(opt.lower(nodes, places, names), names)
    b = cfg.Builder(program, names, m, True)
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
        b.guard(b.pure("lt", "codesize", ("end",)) if False else b.add("lt", "codesize", ("end",), out=True), FAIL, m.line)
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
    while True:
        g = fresh_graph(b, end)
        r = Routine(g, "init", options, ())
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
        final += [("data", "runtime"), runtime, ("data", "args")] if runtime else [("data", "runtime"), ("data", "args")]
        code, marks, _ = link(final)
        if marks["args"]+32*len(words) == end or not words:
            return code, marks["runtime"]
        end = marks["args"]+32*len(words)


def fresh_graph(b, end):
    from copy import deepcopy
    b = deepcopy(b)
    for block in b.blocks.values():
        for i in block.insts:
            i.args = tuple(end if a == ("end",) else a for a in i.args)
    if b.scratch > 256:
        raise ir.IRError("constructor needs more scratch memory than reserved")
    b.scratch = max(b.scratch, 256+32*len(b.m.words())) if b.m.words() else b.scratch
    g = cfg.Graph(b)
    g.resolve()
    g.tidy()
    return g
