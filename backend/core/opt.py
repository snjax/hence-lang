"""Passes over the structured IR: inlining, simplification, storage lowering."""
import re
from dataclasses import replace

from .evm import MAX, WORD
from .interp import arithmetic
from .ir import ENDS, ENV, GRAVEN, NOTES, PURE, IRError, Node
from .layout import FORCED

COMMUTES = {"add", "mul", "and", "or", "xor", "eq", "ne", "mulhi"}
LOADS, STORES = ("sload", "tload", "load"), ("sstore", "tstore", "store")


class Names:
    def __init__(self):
        self.n = 0
        self.reserved = set()

    def reserve(self, nodes):
        """Keep names introduced by earlier passes, including inside branches."""
        for n in nodes:
            self.reserved.update(n.out)
            self.reserved.update(n.args)
            if n.op == "loop":
                self.reserved.update(n.attrs["vars"])
            if n.op == "array":
                self.reserved.add(n.attrs["array"])
            for b in n.blocks:
                self.reserve(b)

    def __call__(self, base="t"):
        stem = base.partition("~")[0]
        while True:
            self.n += 1
            name = f"{stem}~{self.n}"
            if name not in self.reserved:
                return name


# Inlining

def inline(program, nodes, names, depth=0, shared=frozenset()):
    """Expand every `invoke` except those of shared functions and give inner definitions fresh names."""
    if depth > 16:
        raise IRError("recursive functions are not supported")
    names.reserve(nodes)
    return _inline(program, nodes, names, depth, shared)


def _inline(program, nodes, names, depth, shared):
    out = []
    for n in nodes:
        if n.op != "invoke" or n.attrs["function"] in shared:
            if n.op == "invoke":
                f = program.functions[n.attrs["function"]]
                n = replace(n, attrs=n.attrs | {"pure": pure(program, f.body), "quiet": quiet(program, f.body),
                                                "writes": conflicts(inline(program, f.body, names, depth+1))},
                            out=tuple(n.out) or tuple(names("_") for _ in range(f.results)))
            out.append(replace(n, blocks=tuple(_inline(program, b, names, depth, shared) for b in n.blocks)))
            continue
        f = program.functions[n.attrs["function"]]
        body = tail(inline(program, f.body, names, depth+1, shared), f.name)
        env = dict(zip(f.params, n.args))
        body = rename(body, env, names)
        results = tuple(n.out) or tuple(names("_") for _ in range(f.results))
        if body[-1].op == "yield":
            last = body.pop()
            out += body
            out += [Node("copy", (r,), (a,), line=n.line) for r, a in zip(results, last.args)]
        else:                       # a tail conditional
            body[-1] = replace(body[-1], out=results)
            out += body
    return out


def pure(program, nodes):
    """Whether the nodes neither touch the chain nor fail."""
    return all((n.op in PURE or n.op in ENV or n.op in ("note", "if", "loop", "yield", "break", "continue", "return")
                or n.op == "invoke" and pure(program, program.functions[n.attrs["function"]].body))
               and all(pure(program, b) for b in n.blocks) for n in nodes)


def quiet(program, nodes):
    """Whether the nodes at most read the storage, so that they leave the same state behind on every path."""
    return all((n.op in ("sload", "revert") or pure(program, [replace(n, blocks=())])
                or n.op == "invoke" and quiet(program, program.functions[n.attrs["function"]].body))
               and all(quiet(program, b) for b in n.blocks) for n in nodes)


def repeats(program, name):
    """Whether a function contains a loop, itself or through others."""
    def go(nodes):
        return any(n.op == "loop" or n.op == "invoke" and repeats(program, n.attrs["function"])
                   or any(go(b) for b in n.blocks) for n in nodes)
    f = program.functions.get(name)     # the long division is no function of the program and has no loop
    return f is not None and go(f.body)


def tail(nodes, where):
    """Turn returns into yields, moving a continuation into the branch that falls through."""
    out = []
    for i, n in enumerate(nodes):
        if n.op == "return":
            return out + [replace(n, op="yield")]
        if n.op == "loop" and any(has_return(b) for b in n.blocks):
            raise IRError(f"{where}: return inside a loop of a function")
        if n.op == "if" and any(has_return(b) for b in n.blocks):
            rest = list(nodes[i+1:])
            falls = [bool(b) and b[-1].op == "yield" for b in n.blocks]
            if all(falls) and rest:
                raise IRError(f"{where}: a nested conditional returns on only some paths")
            blocks = []
            for b, f in zip(n.blocks, falls):
                if f:
                    copies = [Node("copy", (o,), (a,)) for o, a in zip(n.out, b[-1].args)]
                    b = b[:-1] + copies + rest
                blocks.append(tail(b, where))
            return out + [replace(n, out=(), blocks=tuple(blocks))]
        out.append(n)
    return out


def has_return(nodes):
    return any(n.op == "return" or any(has_return(b) for b in n.blocks) for n in nodes)


def alone(n):
    """The number of the arm that alone goes on, in a list, or nothing. Later code may use the names from inside it."""
    on = [k for k, b in enumerate(n.blocks) if b[-1].op == "yield"] if n.op == "if" else []
    return on if len(on) == 1 else []


def visible(nodes):
    """The names that later code may use."""
    return [v for n in nodes for v in (*n.out, *(v for k in alone(n) for v in visible(n.blocks[k])))]


def rename(nodes, env, names):
    """A copy with new names, which `env` learns."""
    out = []
    for n in nodes:
        args = tuple(env.get(a, a) for a in n.args)
        attrs = dict(n.attrs)
        inner = env
        if n.op == "loop":
            inner = env | {v: names(v) for v in attrs["vars"]}
            attrs["vars"] = tuple(inner[v] for v in attrs["vars"])
            attrs["scope"] = inner | {k: inner.get(v, v) for k, v in attrs.get("scope", {}).items()}
        if "array" in attrs:
            if n.op == "array":
                env["array "+attrs["array"]] = names(attrs["array"])
            attrs["array"] = env.get("array "+attrs["array"], attrs["array"])
        inside = [dict(inner) for _ in n.blocks]
        blocks = tuple(rename(b, e, names) for b, e in zip(n.blocks, inside))
        for k in alone(n):
            env.update(inside[k])
        for v in n.out:
            env[v] = names(v)
        out.append(Node(n.op, tuple(env[v] for v in n.out), args, attrs, blocks, n.line))
    return out


# Simplification

def fold(op, a, defs):
    """A literal, an existing value, a replacement (op, args), or None."""
    if op in ENV or op == "hash" or op in GRAVEN:
        return None
    if all(isinstance(x, int) for x in a):
        return arithmetic(op, a) if op not in ("divwide", "muldiv") else None
    if op == "copy":
        return a[0]
    x, y = (*a, None)[:2]
    d = lambda v: defs.get(v, (None, ()))
    if op in COMMUTES and isinstance(x, int):
        return op, (y, x)
    match op:
        case "add" if y == 0: return x
        case "sub" if y == 0: return x
        case "sub" if x == y: return 0
        case "sub" if x == MAX: return "not", (y,)
        case "mul" if y == 0: return 0
        case "mul" | "div" if y == 1: return x
        case "mul" if isinstance(y, int) and y.bit_count() == 1: return "shl", (y.bit_length()-1, x)
        case "div" if isinstance(y, int) and y.bit_count() == 1: return "shr", (y.bit_length()-1, x)
        case "mod" if isinstance(y, int) and y.bit_count() == 1: return "and", (x, y-1)
        case "mod" if y == 1: return 0
        case "and" if y == 0: return 0
        case "and" if y == MAX or x == y: return x
        case "or" if y == 0 or x == y: return x
        case "or" if y == 1 and d(x)[0] in FLAGS: return 1
        case "xor" if y == 0: return x
        case "xor" if x == y: return 0
        case "shl" | "shr" if x == 0: return y
        case "shl" | "shr" if y == 0: return 0
        case "eq" | "le" | "ge" if x == y: return 1
        case "ne" | "lt" | "gt" if x == y: return 0
        case "eq" if y == 0: return "iszero", (x,)
        case "gt" if y == 0: return "ne", (x, 0)
        case "lt" if x == 0: return "ne", (y, 0)
        case "lt" if y == 0: return 0
        case "gt" if x == 0: return 0
        case "le" if x == 0: return 1
        case "ge" if y == 0: return 1
        case "le" if y == 0: return "iszero", (x,)
        case "ge" if x == 0: return "iszero", (y,)
        case "le" if y == MAX: return 1
        case "ge" if x == MAX: return 1
        case "gt" if y == MAX: return 0
        case "lt" if x == MAX: return 0
        case "lt" if isinstance(y, int) and y == 1: return "iszero", (x,)
        case "iszero":
            g, b = d(x)
            swap = {"lt": "ge", "gt": "le", "le": "gt", "ge": "lt", "eq": "ne", "ne": "eq"}
            if g in swap:
                return swap[g], b
            if g == "iszero":
                return "ne", (b[0], 0)
        case "ne" if y == 0 and d(x)[0] in FLAGS: return x
        case "and" if isinstance(y, int) and d(x)[0] == "and" and isinstance(d(x)[1][1], int):
            return "and", (d(x)[1][0], y & d(x)[1][1])
        case "add" if isinstance(y, int) and d(x)[0] == "add" and isinstance(d(x)[1][1], int):
            return "add", (d(x)[1][0], (y + d(x)[1][1]) % WORD)
        case "or" if (d(x)[0] == d(y)[0] == "shr" and d(x)[1][0] == d(y)[1][0]
                      and isinstance(d(x)[1][0], int)):
            return "shr-or", (d(x)[1][0], d(x)[1][1], d(y)[1][1])
        case "or":
            # The maximum word passes every unsigned lower-bound test.
            for flag, other in ((x, y), (y, x)):
                cmp, args = d(flag)
                if cmp == "ge" and d(other) == ("eq", (args[0], MAX)):
                    return flag
    return None


FLAGS = {"lt", "gt", "le", "ge", "eq", "ne", "iszero", "slt", "sgt"}


def guard(n):
    """A check that lets the true path through and reverts without data on the false path."""
    def bare(block, op):
        return len(block) == 1 and block[0].op == op and not block[0].args and not block[0].attrs
    return n.op == "if" and not n.out and bare(n.blocks[0], "yield") and bare(n.blocks[1], "revert")


def falls(n):
    """Whether control continues after this node."""
    return n.op != "if" or any(b[-1].op == "yield" for b in n.blocks)


def location(n):
    return n.op[0] == "t" or n.attrs.get("transient", False), n.attrs["family"]


def conflicts(node):
    """Storage families written somewhere in a subtree, or None for all of them."""
    out = set()
    for n in node if isinstance(node, list) else [node]:
        if n.op in STORES:
            out.add(location(n))
        elif n.op in ("call", "create") or n.op == "invoke" and n.attrs.get("writes") is None:
            return None
        elif n.op == "invoke":
            out |= n.attrs["writes"]
        for b in n.blocks:
            inner = conflicts(b)
            if inner is None:
                return None
            out |= inner
    return out


class Simplify:
    """One walk: constants, common subexpressions, copies and storage forwarding."""
    def __init__(self, names):
        self.names, self.sub, self.defs = names, {}, {}

    def atom(self, a):
        steps = 0
        while a in self.sub:
            if steps >= len(self.sub):
                raise IRError(f"cyclic SSA substitution at {a}")
            a = self.sub[a]
            steps += 1
        return a

    def pure(self, op, args, out, line, seen, emit):
        """Emit op(args) into `out` unless it folds. Returns the resulting atom."""
        while True:
            r = fold(op, args, self.defs)
            if r is None:
                break
            if not isinstance(r, tuple):
                return r
            if r[0] == "shr-or":
                k, x, y = r[1]
                inner = self.pure("or", (x, y), self.names(), line, seen, emit)
                r = "shr", (k, inner)
            op, args = r
        if op in COMMUTES and not isinstance(args[1], int) and str(args[1]) < str(args[0]):
            args = args[::-1]
        if (op, args) in seen:
            return seen[op, args]
        seen[op, args] = out
        self.defs[out] = op, args
        emit.append(Node(op, (out,), args, line=line))
        return out

    def block(self, nodes, seen, avail):
        out = []
        for n in nodes:
            args = tuple(self.atom(a) for a in n.args)
            if n.op in PURE or n.op in ENV or n.op in GRAVEN or n.op in ("hash", "muldiv"):
                r = self.pure(n.op, args, n.out[0], n.line, seen, out)
                if r != n.out[0]:
                    self.sub[n.out[0]] = r
            elif n.op in LOADS:
                key = self.key(n, args)
                if key in avail:
                    self.sub[n.out[0]] = avail[key]
                else:
                    avail[key] = n.out[0]
                    out.append(replace(n, args=args))
            elif n.op in STORES:
                key = self.key(n, args[:-1])
                if avail.get(key) == args[-1]:
                    continue        # the slot already holds this value
                self.kill(avail, {key[:2]}, key)
                avail[key] = args[-1]
                out.append(replace(n, args=args))
            elif n.op == "if":
                self.conditional(n, args, seen, avail, out)
                if out and (out[-1].op in ENDS or not falls(out[-1])):
                    break       # the rest is unreachable
            elif n.op == "loop":
                written = conflicts(n)
                self.kill(avail, written)
                attrs = dict(n.attrs)
                a = dict(avail)
                body = self.block(n.blocks[0], dict(seen), a)
                out.append(replace(n, args=args, blocks=(body,), attrs=attrs))
            else:
                self.kill(avail, conflicts(n))      # also what a shared function writes, or lets others write
                out.append(replace(n, args=args))
        return out

    @staticmethod
    def key(n, args):
        return *location(n), args, n.attrs.get("field", "")

    @staticmethod
    def kill(avail, written, key=None):
        if written is None:
            avail.clear()
            return
        for k in list(avail):
            if k[:2] in written:
                if key and (k[3] != key[3] or any(isinstance(a, int) and isinstance(b, int) and a != b
                                                  for a, b in zip(k[2], key[2]))):
                    continue
                del avail[k]

    def conditional(self, n, args, seen, avail, out):
        cond = args[0]
        if isinstance(cond, int):
            body = self.block(n.blocks[0 if cond else 1], seen, avail)
            last = body.pop()
            out += body
            if last.op == "yield":
                for o, a in zip(n.out, last.args):
                    self.sub[o] = a
            else:
                out.append(last)
            return
        states, blocks = [dict(avail), dict(avail)], []
        flag = self.defs.get(cond, (None,))[0] in FLAGS
        for b, s, known in zip(n.blocks, states, (1 if flag else None, 0)):
            if known is not None:
                self.sub[cond] = known
            blocks.append(self.block(b, dict(seen), s))
            self.sub.pop(cond, None)
        ends = [s for b, s in zip(blocks, states) if b[-1].op == "yield"]
        avail.clear()
        if ends:
            avail.update({k: v for k, v in ends[0].items() if all(s.get(k) == v for s in ends)})
            local = {o for b in blocks for x in b for o in x.out}
            for k in [k for k, v in avail.items() if v in local or any(a in local for a in k[2])]:
                del avail[k]
        # A value equal on every falling path needs no join parameter.
        ys = [b[-1].args for b in blocks if b[-1].op == "yield"]
        if ys and n.out:
            keep = []
            for i, o in enumerate(n.out):
                same = {y[i] for y in ys}
                if len(same) == 1:
                    self.sub[o] = same.pop()
                else:
                    keep.append(i)
            if len(keep) < len(n.out):
                for b in blocks:
                    if b[-1].op == "yield":
                        b[-1] = replace(b[-1], args=tuple(b[-1].args[i] for i in keep))
                n = replace(n, out=tuple(n.out[i] for i in keep))
        out.append(replace(n, args=args, blocks=tuple(blocks)))


def simplify(nodes, names, available=None):
    s = Simplify(names)
    nodes = s.block(nodes, {}, dict(available or {}))
    return clean(finish(nodes, s))


def mentioned(attrs):
    """The names in the annotations of a loop."""
    texts = [v for k, v in attrs.items() if k in NOTES and isinstance(v, str)]
    return {x for t in texts for x in re.findall(r"[A-Za-z_$][\w$.'~]*", t)}


def finish(nodes, s):
    """Loop variables may be renamed after a node was emitted. Substitute once more."""
    out = []
    for n in nodes:
        attrs = n.attrs
        if n.op == "loop":
            scope = {x: x for x in mentioned(attrs)} | attrs.get("scope", {})
            attrs = attrs | {"scope": {k: s.atom(v) for k, v in scope.items()}}
        out.append(replace(n, args=tuple(s.atom(a) for a in n.args), attrs=attrs,
                           blocks=tuple(finish(b, s) for b in n.blocks)))
    return out


ROOM = 14       # operations between two conditionals that a merge may copy
OPPOSITE = {"lt": "ge", "ge": "lt", "gt": "le", "le": "gt", "eq": "ne", "ne": "eq"}


def thread(nodes, names, merged, defs=None):
    """Merge conditionals that test the same condition one after the other.

    What stands between them is copied into both arms, where it often becomes trivial.
    Every merge halves the paths behind it. `merged` lists the lines of the merges.
    """
    defs = {} if defs is None else defs
    out = []
    for n in nodes:
        if n.out and n.op in PURE:
            defs[n.out[0]] = n.op, n.args
        out.append(replace(n, blocks=tuple(thread(b, names, merged, defs) for b in n.blocks)))
    i = 0
    while i < len(out):
        j = partner(out, i, defs)
        if j is None:
            i += 1
        else:
            merged.append(out[j].line)
            # What stands in the middle becomes a result of the conditional, so the notes stay true behind it.
            notes = [n for n in out[i+1:j] if n.op == "note"]
            out[i:j+1] = [merge(out[i], [n for n in out[i+1:j] if n.op != "note"], out[j], names, defs), *notes]
    return out


def alike(a, b, defs):
    """1 if two flags are equal, -1 if they are opposite, else 0."""
    if a == b:
        return 1
    (f, x), (g, y) = defs.get(a, (None, ())), defs.get(b, (None, ()))
    if g == "iszero" and y == (a,) or f == "iszero" and x == (b,) or f in OPPOSITE and OPPOSITE[f] == g and x == y:
        return -1
    return 0


def partner(nodes, i, defs):
    """The next conditional with the same condition, if little stands in between."""
    n, room = nodes[i], ROOM
    if n.op != "if" or not all(b[-1].op == "yield" for b in n.blocks):
        return None
    for j in range(i+1, len(nodes)):
        m = nodes[j]
        if m.op == "if" and alike(n.args[0], m.args[0], defs):
            return j
        guard = m.op == "if" and not m.out and sorted(b[-1].op for b in m.blocks) == ["revert", "yield"]
        room -= 1 + (sum(map(len, m.blocks)) - 2 if guard else 0)
        if m.op == "note":
            room += 1
        if room < 0 or not (guard or m.op == "note" or m.op in PURE or m.op in ENV or m.op in LOADS or m.op == "hole"):
            return None
    return None


def merge(n, middle, m, names, defs):
    arms = m.blocks if alike(n.args[0], m.args[0], defs) > 0 else m.blocks[::-1]
    shown = visible(middle) + [v for k in alone(m) for v in visible(m.blocks[k])]
    blocks = []
    for first, second in zip(n.blocks, arms):
        env = dict(zip(n.out, first[-1].args))
        copy = rename(middle, env, names)
        second = rename(second, env, names)
        last = second.pop()
        if last.op == "yield":
            last = replace(last, args=(*first[-1].args, *(env[v] for v in shown), *last.args))
        blocks.append([*first[:-1], *copy, *second, last])
    outs = (*n.out, *shown, *m.out)
    return replace(n, out=outs, blocks=tuple(blocks))


def optimize(nodes, names, available=None):
    """Simplify and merge conditionals until nothing changes."""
    while True:
        nodes, merged = simplify(nodes, names, available), []
        nodes = thread(nodes, names, merged)
        if not merged:
            return nodes


def clean(nodes):
    """Remove unused pure operations, loads and results of conditionals."""
    while True:
        used = set()

        def scan(ns):
            for n in ns:
                if n.op != "note":
                    used.update(a for a in n.args if isinstance(a, str))
                for b in n.blocks:
                    scan(b)
        scan(nodes)
        changed = False

        def sweep(ns):
            nonlocal changed
            out = []
            for n in ns:
                if (n.op in PURE or n.op in ENV or n.op in LOADS or n.op in GRAVEN or n.op in ("hash", "muldiv", "argword", "argsize")) and n.out[0] not in used:
                    changed = True
                    continue
                n = replace(n, blocks=tuple(sweep(b) for b in n.blocks))
                if n.op == "if":
                    keep = [k for k, x in enumerate(n.out) if x in used]
                    if len(keep) < len(n.out):
                        changed = True
                        n = replace(n, out=tuple(n.out[k] for k in keep), blocks=tuple(
                            [*b[:-1], replace(b[-1], args=tuple(b[-1].args[k] for k in keep))] if b[-1].op == "yield"
                            else b for b in n.blocks))
                    if not n.out and all(all(x.op in ("note", "yield") for x in b) for b in n.blocks):
                        changed = True
                        continue
                out.append(n)
            return out
        nodes = sweep(nodes)
        if not changed:
            return nodes


# Lowering to machine-level operations inside the structured form

EXACT = "$exact"        # the shared function for the long part of a division


def watches(n, family):
    """Whether this node, or a node in it, can see or end what was written to a family before."""
    if n.op in ("sload", "sstore", "invoke", "call", "staticcall", "create"):
        return n.op not in ("sload", "sstore") or n.attrs["family"] == family
    return n.op in ENDS and n.op != "revert" and not n.op == "yield" or any(watches(x, family) for b in n.blocks for x in b)


def same_field(write, access):
    """Can these accesses name the same logical field? Variable keys may coincide."""
    return (write.attrs["family"] == access.attrs["family"] and
            write.attrs.get("field", "") == access.attrs.get("field", "") and
            not any(isinstance(x, int) and isinstance(y, int) and x != y
                    for x, y in zip(write.args[:-1], access.args)))


def pair_writes(nodes, places):
    """Bring two updates of a packed word together before lowering to masks and shifts.

    In a[b].x = ...; a[c].x = ...; a[b].y += ..., b and c may be the same key.
    Keep both writes of x in order. Only move the update of y and its inputs.
    """
    def word(n):
        family = n.attrs["family"]
        field = places[family].field(n.attrs.get("field", ""))
        if field.bits < 256:
            return family, field.offset, n.args[:-1]

    nodes = list(nodes)
    i = 0
    while i < len(nodes):
        first = nodes[i]
        i += 1
        if first.op != "sstore" or (at := word(first)) is None:
            continue
        # A short, straight-line window bounds scheduling cost and stack pressure.
        for j in range(i, min(i + 24, len(nodes))):
            last = nodes[j]
            if last.op not in PURE and last.op not in ("sstore", "sload"):
                break
            if last.op != "sstore" or word(last) != at:
                continue
            if not any(n.op in ("sstore", "sload") and n.attrs["family"] == at[0] for n in nodes[i:j]):
                break   # gather can already combine these writes
            # Move the inputs of the second write before the first. Its loads
            # must still see the same values. Other stores never move with it.
            earlier, later, need = [], [], set(last.args)
            for k in range(j - 1, i - 1, -1):
                n = nodes[k]
                if not need.intersection(n.out):
                    later.append(n)
                elif n.op == "sload" and any(s.op == "sstore" and same_field(s, n) for s in nodes[i-1:k]):
                    break
                else:
                    earlier.append(n)
                    need.update(n.args)
            else:
                if any(n.op in ("sstore", "sload") and same_field(last, n) for n in later):
                    break
                nodes[i-1:j+1] = [*reversed(earlier), first, last, *reversed(later)]
                i += len(earlier)
            break
    return nodes


def gather(nodes, places):
    """Writes to one word become one write, at the place of the last of them. Only what a word shares is moved."""
    out, waiting = [], {}

    def flush(keep=lambda at: False):
        for at in [at for at in waiting if not keep(at)]:
            ns = waiting.pop(at)
            fields = {n.attrs["field"]: n.args[-1] for n in ns}     # the last value of a field counts
            out.append(replace(ns[-1], args=(*at[2], *fields.values()), attrs=ns[-1].attrs | {"fields": tuple(fields)}))
    for n in nodes:
        if n.op == "sstore" and (f := places[n.attrs["family"]].field(n.attrs.get("field", ""))).bits != 256:
            at = n.attrs["family"], f.offset, n.args[:-1]
            # Another key may be the same one, so the order stays.
            flush(lambda b: b[0] != at[0] or b == at or b[2] == at[2] or any(
                isinstance(x, int) and isinstance(y, int) and x != y for x, y in zip(b[2], at[2])))
            waiting.setdefault(at, []).append(n)
            continue
        if n.op == "sload":
            # A logical load sees just its own field, even in a shared word.
            # A later update to this key can still join pending writes.
            flush(lambda b: not any(same_field(w, n) for w in waiting[b]))
        elif n.op in ENDS and n.op != "revert":
            flush()
        else:
            flush(lambda b: not watches(n, b[0]))
        out.append(n)
    flush()
    return out


def lower(nodes, places, names, shared=False):
    """Replace logical storage and wide arithmetic by word operations. `shared` divisions call EXACT."""
    out = []

    def op(name, *args, base="t"):
        v = names(base)
        out.append(Node(name, (v,), args, line=line))
        return v

    for n in gather(pair_writes(nodes, places), places):
        line = n.line
        if n.op in ("sload", "sstore", "tload", "tstore"):
            p = places[n.attrs["family"]]
            if graven := p.hole(n.attrs.get("field", "")):
                at, sizes, width, copied = graven
                index = 0
                for k, size in zip(n.args, sizes):
                    if isinstance(index, int) and isinstance(k, int):
                        index = index*size + k
                    else:
                        index = op("add", index*size if isinstance(index, int) else op("mul", index, size), k)
                out.append(Node("hole", n.out, (at+index, width), line=line) if isinstance(index, int) and not copied else
                           Node("pick", n.out, (at, index), line=line))
                continue
            f = p.field(n.attrs.get("field", ""))
            keys = n.args[:len(p.keys)]
            if p.kind == "scalar":
                slot = p.base + f.offset
            elif p.kind == "direct":
                base = p.base + p.stride*f.offset
                slot = op("or", keys[0], base) if base else keys[0]
            elif p.kind == "row":
                slot = p.base + p.stride*f.offset
                for k, shift in zip(keys, p.shifts(), strict=True):
                    term = op("shl", shift, k) if shift else k
                    slot = op("add", slot, term) if slot else term
            else:
                if p.joined:
                    pre = (op("or", keys[0], p.base << 160) if p.base else keys[0], *keys[1:])
                else:
                    pre = (p.base, *keys)
                slot = op("or", op("hash", *pre), FORCED)
                slot = op("xor", slot, f.offset) if f.offset else slot
            attrs = {"family": f"{p.name}+{f.offset}", "transient": p.transient, "logical": n}
            mask = (1 << f.bits) - 1
            if n.op.endswith("load"):
                if f.bits == 256:
                    out.append(Node("load", n.out, (slot,), attrs, line=line))
                    continue
                raw = names("w")
                out.append(Node("load", (raw,), (slot,), attrs, line=line))
                v = op("shr", f.shift, raw) if f.shift else raw
                if f.shift+f.bits < 256:
                    out.append(Node("and", n.out, (v, mask), line=line))
                else:
                    out.append(Node("copy", n.out, (v,), line=line))
            else:
                v = n.args[-1]
                if f.bits != 256:
                    fields = [p.field(x) for x in n.attrs.get("fields", (f.name,))]
                    parts = [op("shl", g.shift, x) if g.shift else x for g, x in zip(fields, n.args[len(p.keys):])]
                    if any(g.offset == f.offset and g not in fields for g in p.fields):
                        raw = names("w")
                        out.append(Node("load", (raw,), (slot,), attrs, line=line))
                        gone = sum(((1 << g.bits)-1) << g.shift for g in fields)
                        parts.insert(0, op("and", raw, MAX ^ gone))
                    v = parts[0]
                    for x in parts[1:]:
                        v = op("or", v, x)
                out.append(Node("store", (), (slot, v), attrs, line=line))
        elif n.op == "mulhi":
            a, b = n.args
            lo, mm = op("mul", a, b), op("mulmod", a, b, MAX)
            out.append(Node("sub", n.out, (op("sub", mm, lo), op("lt", mm, lo)), line=line))
        elif n.op == "muldiv":
            out += muldiv(n, names, shared)
        elif n.op == "divwide":
            hi, lo, d = n.args
            # ADDMOD keeps the carry both for 2^256 and for the final sum.
            radix = op("addmod", MAX, 1, d)
            r = op("addmod", op("mulmod", hi, radix, d), lo, d)
            out += divide(n.out[0], hi, lo, d, r, names, line, shared)
        elif n.op == "invoke" and n.attrs.get("writes"):
            # The logical write summary from inline must invalidate physical words after lowering.
            writes = {(transient, f"{places[family].name}+{f.offset}")
                      for transient, family in n.attrs["writes"] for f in places[family].fields}
            out.append(replace(n, attrs=n.attrs | {"writes": writes}))
        elif n.op == "note":
            slots = []
            for w in n.attrs["loads"]:
                p = places[w["family"]]
                keys = w["keys"]
                if "lanes" in w:
                    slots.append(("lanes", keys[0], tuple((p.slot([], f), p.field(f).shift, p.field(f).bits) for f in w["lanes"])))
                    continue
                if graven := p.hole(w["field"]):
                    at, sizes, width, _ = graven
                    index = 0
                    for k, size in zip(keys, sizes):
                        index = index*size + k if isinstance(index, int) and isinstance(k, int) else None
                    slots.append(None if index is None else ("hole", at+index, width))
                    continue
                f = p.field(w["field"])
                slot = None
                if p.kind != "hashed" and all(isinstance(k, int) for k in keys):
                    slot = p.slot(keys, w["field"])
                elif p.kind == "direct":
                    slot = (keys[0], p.slot((0,), w["field"]))
                slots.append(None if slot is None else (slot, f.shift, f.bits))
            out.append(replace(n, attrs=n.attrs | {"slots": slots}))
        else:
            out.append(replace(n, blocks=tuple(lower(b, places, names, shared) for b in n.blocks)))
    return out


def divisions(nodes):
    """How many long divisions by an unknown number a body contains."""
    return sum((n.op in ("divwide", "muldiv") and not isinstance(n.args[-1], int)) + sum(map(divisions, n.blocks))
               for n in nodes)


def divide(result, hi, lo, d, r, names, line, shared):
    if not shared or isinstance(d, int):
        return exact(result, hi, lo, d, r, names, line)
    return [Node("invoke", (result,), (hi, lo, d, r), {"function": EXACT, "pure": True, "writes": set()}, line=line)]


def exact(result, hi, lo, d, r, names, line):
    """(hi:lo - r) / d for r the remainder and hi < d."""
    out = []

    def op(name, *args, to=None):
        v = to or names("q")
        out.append(Node(name, (v,), args, line=line))
        return v
    hi = op("sub", hi, op("gt", r, lo))
    lo = op("sub", lo, r)
    twos = op("and", d, op("sub", 0, d))
    odd = op("div", d, twos)
    lo = op("div", lo, twos)
    flip = op("add", op("div", op("sub", 0, twos), twos), 1)
    lo = op("or", lo, op("mul", hi, flip))
    inv = op("xor", op("mul", odd, 3), 2)
    for _ in range(6):
        inv = op("mul", inv, op("sub", 2, op("mul", odd, inv)))
    op("mul", lo, inv, to=result)
    return out


def muldiv(n, names, shared=False):
    """floor(a*b/d) when the quotient fits a word and d is positive."""
    a, b, d = n.args
    line = n.line
    lo, mm, s, c, hi = (names("m") for _ in range(5))
    out = [Node("mul", (lo,), (a, b), line=line), Node("mulmod", (mm,), (a, b, MAX), line=line),
           Node("sub", (s,), (mm, lo), line=line), Node("lt", (c,), (mm, lo), line=line),
           Node("sub", (hi,), (s, c), line=line)]
    r, wide, short = names("m"), names("m"), names("m")
    full = [Node("mulmod", (r,), (a, b, d), line=line)] + divide(wide, hi, lo, d, r, names, line, shared)
    out.append(Node("if", n.out, (hi,), blocks=(
        full + [Node("yield", args=(wide,), line=line)],
        [Node("div", (short,), (lo, d), line=line), Node("yield", args=(short,), line=line)]), line=line))
    return out
