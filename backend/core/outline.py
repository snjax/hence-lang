"""Pieces of the program that occur several times become functions that are compiled once.

A piece is a run of statements of one block. Two are alike if they differ only in names, or also in numbers, which
then become arguments. What a piece reads from before is an argument, and what later code reads of it is a result.

A call costs gas and saves bytes. So the best piece is the one whose bytes, at the price of a byte, pay for the calls
by most. It is replaced everywhere, and the search goes on until no piece pays any more. The sizes are estimates.

A caller that sees all statements can leave some out: it loads a slot once, and it knows what it has checked. It cannot
do that behind a call. So a piece is taken only if it still pays once all bodies are simplified (`Look`).
"""
from copy import deepcopy
from dataclasses import dataclass, replace
import re

from . import ir, layout, opt
from .ir import Node

NAME = re.compile(r"[A-Za-z_$][\w$.'~]*")
INPUTS, OUTPUTS = 7, 2      # of a function. More words do not stay in reach on the stack
LONGEST = 400               # statements of a piece
ENTER = 26                  # gas of a call: two pushes, two jumps, two jump destinations
MOVE = 5                    # gas for each argument and result, which have to be put in order
SITE, FRAME = 8, 3          # bytes of a call and of a function beside the arguments and the body
ROUNDS = 4                  # of a loop, as a guess
GAS = {"sload": 100, "sstore": 100, "tload": 100, "tstore": 100, "call": 100, "staticcall": 100, "log": 375, "mul": 5, "div": 5,
       "mod": 5, "mulmod": 8, "addmod": 8, "mulhi": 30, "muldiv": 150, "divwide": 90}     # 3 for all others


@dataclass
class Piece:
    where: tuple            # the names of the method or function and the path to the block
    at: int
    length: int
    inputs: tuple
    outputs: tuple
    numbers: tuple          # every number in the order of the text


def cost(nodes, once=False):
    """About as many bytes as the code of these statements takes."""
    return sum(weigh(n, once) for n in nodes)


def push(a):
    return 1 if a == 0 else 1+(a.bit_length()+7)//8 if isinstance(a, int) else 1.2


BYTES = {"mulhi": 13, "muldiv": 45, "ne": 1, "le": 2, "ge": 2, "call": 45, "staticcall": 45, "create": 60, "note": 0, "copy": 0, "yield": 1,
         "log": 40, "return": 8, "invoke": 8, "sload": 2, "sstore": 2, "tload": 2, "tstore": 2}


def weigh(n, once=False):
    """`once` says that equal refusals stand once in the code anyway, so that another one costs only its jump."""
    if n.op == "note":
        return 0
    size = BYTES.get(n.op, 1) + sum(map(push, n.args))
    if n.op == "divwide":
        size += 75 if isinstance(n.args[2], int) else 30
    if n.op == "revert" and once:
        return sum(map(push, n.args))
    if n.op == "revert":
        return 0 if not n.attrs.get("reason") and not n.attrs.get("error") else 12+len(n.attrs.get("reason") or "")
    if n.op in ("sload", "sstore") and len(n.args) > (n.op == "sstore"):
        size += 8
    if n.op == "if":
        size += 5 if any(b[-1].op == "revert" for b in n.blocks) else 9
    if n.op == "loop":
        size += 12
    return size + sum(cost(b, once) for b in n.blocks)


class Form:
    """The text of a run of statements with numbers in place of its names."""
    def __init__(self):
        self.known, self.inputs, self.numbers, self.made = {}, [], [], []

    def name(self, a):
        if isinstance(a, int):
            self.numbers.append(a)
            return "#"
        if a not in self.known:
            self.known[a] = f"i{len(self.inputs)}"
            self.inputs.append(a)
        return self.known[a]

    def made_none(self, names):
        return not any(a in self.made for a in names)

    def make(self, v):
        self.known[v] = f"v{len(self.made)}"
        self.made.append(v)
        return self.known[v]

    def attributes(self, n):
        out = []
        for k, v in sorted(n.attrs.items()):
            if k == "scope":
                continue
            if k == "vars":
                v = tuple(self.make(x) for x in v)
            elif k in ir.NOTES and isinstance(v, str):
                v = NAME.sub(lambda m: self.known.get(m[0], m[0]), v)
            out.append((k, repr(v)))
        return tuple(out)

    def add(self, n):
        args = tuple(map(self.name, n.args))
        attrs = self.attributes(n)
        blocks = tuple(tuple(self.add(x) for x in b) for b in n.blocks)
        return n.op, args, attrs, tuple(self.make(v) for v in n.out), blocks


def blocks(nodes, path=()):
    """Every block below, with the way to it."""
    yield path, nodes
    for i, n in enumerate(nodes):
        for k, b in enumerate(n.blocks):
            yield from blocks(b, (*path, (i, k)))


def bodies(program):
    """What can call a function: the methods and other functions. The constructor is code of its own."""
    out = {("method", m.signature): m.body for m in program.methods}
    if program.receive:
        out["receive", ""] = program.receive.body
    return out | {("function", f.name): f.body for f in program.functions.values()}


def uses(nodes, out=None, notes=False):
    """How often the code reads each name, or how often the notes do."""
    out = {} if out is None else out
    for n in nodes:
        for a in n.args if (n.op == "note") == notes else ():
            if isinstance(a, str):
                out[a] = out.get(a, 0)+1
        for b in n.blocks:
            uses(b, out, notes)
    return out


OWN = "return", "returndata", "array", "aload", "astore", "argword", "argsize", "tload", "tstore"


def loose(n, loop=False, top=True):
    """Whether a statement leaves its block in another way than by its end, or belongs to the method as a whole."""
    if n.op in OWN or n.op in ("break", "continue") and not loop or n.op == "yield" and top:
        return True
    return any(loose(x, loop or n.op == "loop", False) for b in n.blocks for x in b)


def in_body(where, body, once):
    """Group eligible runs in one body by their text with numbers erased."""
    found = {}
    every, said = uses(body), uses(body, notes=True)
    for path, nodes in blocks(body):
        costs = [weigh(n, once) for n in nodes]
        blocked = [loose(n) for n in nodes]
        for i in range(len(nodes)):
            if nodes[i].op == "note" or blocked[i]:
                continue
            form, text, inside, told, size = Form(), 0, {}, {}, 0
            for j in range(i, min(len(nodes), i+LONGEST)):
                n = nodes[j]
                if blocked[j]:
                    break
                text = hash((text, form.add(n)))
                # Extending a run can add inputs, but cannot remove any.
                if len(form.inputs) > INPUTS+3:
                    break
                uses([n], inside)
                uses([n], told, True)
                size += costs[j]
                if size < 14:
                    continue
                # A note says what holds where paths meet, so that they go on as one. It stays beside its branch, and no
                # word that it needs disappears into a piece. Else every caller proves each of these paths alone.
                if j+1 < len(nodes) and nodes[j+1].op == "note" and not form.made_none(nodes[j+1].args):
                    continue
                later = tuple(k for k, v in enumerate(form.made) if every.get(v, 0) > inside.get(v, 0))
                if len(later) > OUTPUTS+4:
                    continue
                if any(said.get(v, 0) > told.get(v, 0) for k, v in enumerate(form.made) if k not in later):
                    continue
                found.setdefault((j-i+1, text), []).append(
                    (Piece((where, path), i, j-i+1, tuple(form.inputs), later, tuple(form.numbers)), size))
    return found


def pieces(program, barred=(), once=False, cache=None):
    """Merge in program order so equal scores still break ties in the same order."""
    # Within share(), copied() replaces just the bodies that extract() will
    # edit. Retain the actual list, since Python can reuse a discarded id.
    cache = {} if cache is None else cache
    found = {}
    for where, body in bodies(program).items():
        if where in barred:
            continue
        key = where, once
        if key not in cache or cache[key][0] is not body:
            cache[key] = body, in_body(where, body, once)
        for text, group in cache[key][1].items():
            found.setdefault(text, []).extend(group)
    return found


def apart(ps):
    """As many of these as do not overlap."""
    out, end = [], {}
    for p in sorted(ps, key=lambda p: (str(p.where), p.at)):
        if end.get(p.where, 0) <= p.at:
            out.append(p)
            end[p.where] = p.at+p.length
    return out


def calls(program):
    """How often each body runs in one call of every method."""
    count = {w: 1 for w in bodies(program) if w[0] != "function"}
    from .codegen import invoked
    def go(nodes, k, depth=0):
        for f, n in invoked(nodes, {}).items():
            count["function", f] = count.get(("function", f), 0)+k*n
            go(program.functions[f].body, k*n, depth+1)
    for w, body in bodies(program).items():
        if w[0] != "function":
            go(body, 1)
    return count


def gain(ps, size, count, price, results=OUTPUTS):
    """(gas saved for one call of every method, bytes saved)"""
    outs = sorted({k for p in ps for k in p.outputs})
    inputs = len(ps[0].inputs)
    varying = [k for k, xs in enumerate(zip(*(p.numbers for p in ps))) if any(x != xs[0] for x in xs)]
    columns = {tuple(p.numbers[k] for p in ps) for k in varying}
    passed = inputs+len(columns)
    if passed > INPUTS or len(outs) > results:
        return None
    literal = sum(sum(map(push, c)) for c in columns)
    site = SITE + 1.5*(inputs+len(outs))
    saved = (len(ps)-1)*size - len(ps)*site - literal - FRAME - (passed+len(outs))
    gas = sum(count.get(p.where[0], 0) for p in ps)*(ENTER+MOVE*(passed+len(outs)))
    return saved*price - gas, saved, passed, len(outs), len(columns)


def ranked(program, price, barred=(), results=OUTPUTS, once=False, cache=None):
    count, out = calls(program), []
    bodies_ = bodies(program)
    for key, group in pieces(program, barred, once, cache).items():
        if len(group) < 2:
            continue
        exact = {}
        for p, size in group:
            exact.setdefault(p.numbers, []).append((p, size))
        for ps in [group, *(g for g in exact.values() if 2 <= len(g) < len(group))]:
            free = apart([p for p, _ in ps])
            if len(free) > 1 and (g := gain(free, ps[0][1], count, price, results)):
                # A large instruction in both arms of a choice pays for one jump at
                # run time. Keep it for Look, which prices the simplified branches,
                # even if counting every arm ruled it out in this first estimate.
                first = free[0]
                if first.length == 1 and g[1]*price > 0 and any(p.where[1] for p in free):
                    w, path = first.where
                    n = block(bodies_[w], path)[first.at]
                    if n.op in ("muldiv", "divwide"):
                        g = (max(g[0], g[1]*price - ENTER - MOVE*(g[2]+g[3])), *g[1:])
                out.append((g, free, (key, None if ps is group else ps[0][0].numbers)))
    return sorted(out, key=lambda x: -x[0][0])


def argued(nodes, numbers, count):
    """A copy whose numbers at some places, counted in the order of the text, are arguments."""
    out = []
    for n in nodes:
        args = []
        for a in n.args:
            if isinstance(a, int):
                a = numbers.get(count[0], a)
                count[0] += 1
            args.append(a)
        out.append(replace(n, args=tuple(args), blocks=tuple(argued(b, numbers, count) for b in n.blocks)))
    return out


def block(body, path):
    for i, k in path:
        body = body[i].blocks[k]
    return body


def extract(program, ps, name):
    """Replace these pieces by calls of a new function."""
    all_ = bodies(program)
    first = ps[0]
    (where, path), at = first.where, first.at
    nodes = block(all_[where], path)[at:at+first.length]
    form = Form()
    shape = tuple(form.add(n) for n in nodes)
    varying = [k for k, xs in enumerate(zip(*(p.numbers for p in ps))) if any(x != xs[0] for x in xs)]
    columns = list(dict.fromkeys(tuple(p.numbers[k] for p in ps) for k in varying))
    param = {k: f"n{columns.index(tuple(p.numbers[k] for p in ps))}" for k in varying}
    outs = sorted({k for p in ps for k in p.outputs})
    # An environment word costs one opcode in the caller and is constant across an internal jump.
    # Keep the stack result for a value that would otherwise make a round trip through memory.
    leaves = {n.out[0]: n for n in nodes if n.op in ir.ENV}
    local = {k: leaves[form.made[k]] for k in outs if form.made[k] in leaves}
    if len(local) < len(outs):
        outs = [k for k in outs if k not in local]
    else:
        local = {}
    env = {x: f"p{i}'{name}" for i, x in enumerate(first.inputs)}
    count = [0]
    body = opt.rename(argued(nodes, {k: f"{v}'{name}" for k, v in param.items()}, count), env, opt.Names())
    body.append(Node("return", args=tuple(env[form.made[k]] for k in outs), line=nodes[-1].line))
    params = (*(f"p{i}'{name}" for i in range(len(first.inputs))), *(f"n{i}'{name}" for i in range(len(columns))))
    # All blocks are looked up before anything moves, and the last pieces of a block go first, so that every place stays right.
    targets = [block(all_[p.where[0]], p.where[1]) for p in ps]
    for i, p in sorted(enumerate(ps), key=lambda x: -x[1].at):
        target = targets[i]
        here = Form()
        # The rolling hash only selects candidates. Check the complete shape before replacement.
        if tuple(here.add(n) for n in target[p.at:p.at+p.length]) != shape:
            raise ir.IRError(f"{name} groups different statements")
        if tuple(here.inputs) != p.inputs or tuple(here.numbers) != p.numbers or len(here.made) != len(form.made):
            raise ir.IRError(f"{name} would replace other statements than the ones that were compared")
        call = Node("invoke", tuple(here.made[k] for k in outs), (*p.inputs, *(c[i] for c in columns)), {"function": name}, line=target[p.at].line)
        cheap = [replace(n, out=(here.made[k],)) for k, n in local.items()]
        target[p.at:p.at+p.length] = [*cheap, call]
    program.functions[name] = ir.Function(name, params, len(outs), body, nodes[0].line, shared=True)


class Look:
    """Bytes and gas of a program whose bodies are simplified, each for as long as it stays the same."""
    def __init__(self, once, families):
        self.once, self.kept, self.version = once, {}, {}
        # Extraction never changes a word layout. Only offsets inside records matter here.
        self.places = {}
        if any(len(w) > 1 for f in families.values() for w in f.words):
            for k, f in families.items():
                fields, _ = layout.pack(f.fields, False, f.words)
                self.places[k] = layout.Place(k, "", 0, f.keys, fields)

    def stores(self, nodes):
        """Price the writes that survive gathering. A new call can split a packed update."""
        if any(n.op == "sstore" for n in nodes):
            nodes = opt.gather(nodes, self.places)
        return [replace(n, blocks=tuple(self.stores(b) for b in n.blocks)) if n.blocks else n for n in nodes]

    def body(self, program, where, nodes, shared):
        """The simplified statements of this body, together with those of the functions that it expands."""
        inner, todo = set(), [nodes]
        while todo:
            for n in (n for _, b in blocks(todo.pop()) for n in b if n.op == "invoke"):
                f = n.attrs["function"]
                if f not in inner:
                    inner.add(f)
                    todo += [program.functions[f].body] if f not in shared else []
        key = where, self.version.get(where, 0), frozenset((f, f in shared, self.version.get(("function", f), 0)) for f in inner)
        if self.kept.get(where, (None,))[0] != key:
            names = opt.Names()
            made = opt.optimize(opt.simplify(opt.inline(program, nodes, names, shared=shared), names), names)
            self.kept[where] = key, self.stores(made) if self.places else made, cost(made, self.once)
        return self.kept[where][1:]

    def gas(self, nodes, inside):
        """About as much as these statements take in one call. Of a choice it is the average."""
        total = 0
        for n in nodes:
            if n.op == "note":
                continue
            total += GAS.get(n.op, 3) + 3*len(n.args)
            if n.op in ("sload", "sstore"):
                fields = n.attrs.get("fields", ())
                if len(n.args) > (max(1, len(fields)) if n.op == "sstore" else 0):
                    total += 42
                if fields:
                    place = self.places[n.attrs["family"]]
                    at = place.field(fields[0]).offset
                    if any(f.offset == at and f.name not in fields for f in place.fields):
                        total += GAS["sload"] + 10  # preserve the other bits with a warm read and a mask
            if n.op == "invoke":
                total += ENTER + MOVE*(len(n.args)+len(n.out)) + inside[n.attrs["function"]]
            ways = [self.gas(b, inside) for b in n.blocks if b[-1].op != "revert"]
            if ways:
                total += ROUNDS*sum(ways) if n.op == "loop" else sum(ways)/len(ways)
        return total

    def __call__(self, program):
        """(bytes, gas for one call of every method)"""
        from .codegen import functions
        shared, inside, size, gas = [f for f in functions(program) if f in program.functions], {}, 0, 0
        for f in shared:
            nodes, n = self.body(program, ("function", f), program.functions[f].body, shared)
            inside[f], size = self.gas(nodes, inside), size + n + FRAME + len(program.functions[f].params) + program.functions[f].results
        for where, nodes in bodies(program).items():
            if where[0] != "function":
                nodes, n = self.body(program, where, nodes, shared)
                size, gas = size+n, gas+self.gas(nodes, inside)
        return size, gas


def copied(program, wheres=None):
    """The program with bodies of its own, all of them or those of `wheres`."""
    body = lambda w, m: replace(m, body=deepcopy(m.body)) if m and (wheres is None or w in wheres) else m
    return replace(program, methods=[body(("method", m.signature), m) for m in program.methods],
                   receive=body(("receive", ""), program.receive),
                   functions={k: body(("function", k), f) for k, f in program.functions.items()})


def share(program, price, barred=(), least=20, results=OUTPUTS, once=False):
    """The program with functions for all pieces that pay for their calls. `price` is that of a byte in gas. A piece hands back
    at most as many words as `results` says. `once`: equal refusals stand once in the code anyway."""
    program = copied(program)
    cache = {}
    look, refused, now, version = Look(once, program.families), set(), None, 0
    while True:
        for (guess, *_), ps, key in ranked(program, price, barred, results, once, cache):
            if guess < least:
                return program
            if key in refused:
                continue
            if now is None:
                now = look(program)
            i = sum(f.startswith("piece") for f in program.functions) + 1
            while f"piece{i}" in program.functions:
                i += 1
            wheres = {p.where[0] for p in ps}
            tried = copied(program, wheres)
            extract(tried, ps, f"piece{i}")
            old = look.version, look.kept
            version += 1
            look.version, look.kept = look.version | dict.fromkeys((*wheres, ("function", f"piece{i}")), version), dict(look.kept)
            then = look(tried)
            if (now[0]-then[0])*price - (then[1]-now[1]) >= least:
                ir.validate(tried)
                program, now = tried, then
                break
            look.version, look.kept = old
            refused.add(key)
        else:
            return program
