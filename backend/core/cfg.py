"""Structured IR to a control flow graph of machine operations.

Operands are SSA names or integers, listed in EVM order with the stack top
first. A guard is an instruction that leaves for a terminal block, so a
straight run of checks stays inside one block for the scheduler.
"""
from dataclasses import dataclass, field

from . import evm, fixed, ir
from .evm import MAX
from .interp import reason
from .ir import IRError
from .opt import FLAGS, STORES, fold, guard, repeats


@dataclass
class Inst:
    op: str
    out: str = None
    args: tuple = ()
    read: tuple = None      # byte range of memory
    write: tuple = None
    attrs: dict = field(default_factory=dict)
    line: int = 0


@dataclass
class Block:
    id: str
    params: tuple = ()
    insts: list = field(default_factory=list)
    term: tuple = None      # ("jump", id, args) ("branch", flag, yes, no) ("exit",)
    loop: dict = None
    line: int = 0
    depth: int = 0
    notes: list = field(default_factory=list)   # what holds at a join, see meet.py
    keeps: tuple = ()       # words that stay in reach during the loop, because its annotation speaks about them


FAIL = "fail"
IMPURE = {"load", "store", "log", "call", "staticcall", "create", "balance", "selfbalance",
          "extcodesize", "returndatasize", "perform"}
ACTS = {"store", "log", "call", "staticcall", "create", "perform"}      # what a path leaves behind for good
RET = "$ret"            # the return address of a shared function
SWAPPED = {"lt": "gt", "gt": "lt", "slt": "sgt", "sgt": "slt"}


def entry_bounds(nodes):
    """Unsigned upper bounds checked on raw ABI words before any effect or other kind of exit."""
    tests, bounds = {}, {}
    for n in nodes:
        if n.op in ir.PURE:
            tests[n.out[0]] = n.op, n.args
        elif guard(n):
            op, args = tests.get(n.args[0], (None, ()))
            if op == "ge" and isinstance(args[0], int):
                limit, x = args
                bounds[x] = min(bounds.get(x, MAX), limit)
        else:
            break
    return bounds


class Builder:
    """One method body. `entry` guards come from the ABI."""
    def __init__(self, program, names, method, constructor=False, frames=None):
        self.frames, self.function = frames or {}, None     # memory used by shared functions
        self.p, self.names, self.m = program, names, method
        self.blocks, self.leaves, self.defs = {}, {}, {}
        self.arrays, self.shared, self.loops = {}, {}, []
        self.constructor = constructor
        self.graves = None          # for a constructor that fills holes: size of the runtime, and (first byte, number) of each
        self.scratch = 0
        self.block = self.new("entry", line=method.line)

    # Construction helpers
    def new(self, base, params=(), line=0, **kw):
        b = Block(self.names(base), tuple(params), line=line, depth=len(self.loops), **kw)
        self.blocks[b.id] = b
        return b

    def add(self, op, *args, out=False, line=0, **kw):
        name = (out if isinstance(out, str) else self.names("v")) if out else None
        self.block.insts.append(Inst(op, name, tuple(args), line=line, **kw))
        if name:
            self.defs[name] = op, tuple(args)
        return name

    def pure(self, op, *args, line=0, out=True):
        """Machine form of a pure IR operation."""
        r = fold(op, args, self.defs) if op != "copy" else args[0]
        while isinstance(r, tuple) and r[0] != "shr-or":
            op, args = r
            r = fold(op, args, self.defs)
        if isinstance(r, tuple):
            k, x, y = r[1]
            return self.pure("shr", k, self.pure("or", x, y, line=line), line=line, out=out)
        if r is not None:
            return r
        if op in ("ge", "le", "ne"):
            inner = {"ge": "lt", "le": "gt", "ne": "eq"}[op]
            return self.add("iszero", self.add(inner, *args, out=True, line=line), out=out, line=line)
        return self.add(op, *args, out=out, line=line)

    def mstore(self, off, x, line=0):
        self.scratch = max(self.scratch, off+32)
        self.add("mstore", off, x, write=(off, off+32), line=line)

    # Conditions: a word that is nonzero exactly when `flag` has the wanted truth value.
    def truth(self, flag, want, line):
        if isinstance(flag, int):
            return int(bool(flag) == want)
        op, a = self.defs.get(flag, (None, ()))
        t = lambda x, w: self.truth(x, w, line)
        if op == "iszero":
            return t(a[0], not want)
        if op == "or" and want and all(self.flag(x) for x in a):
            return self.pure("or", t(a[0], True), t(a[1], True), line=line)
        if op == "and" and not want and all(self.flag(x) for x in a):
            return self.pure("or", t(a[0], False), t(a[1], False), line=line)
        if op == "or" and not want and all(self.flag(x) for x in a):
            both = t(a[0], False), t(a[1], False)
            if all(self.flag(x) for x in both):
                return self.pure("and", *both, line=line)
        if op == "eq" and not want:
            return self.pure("xor", *a, line=line)
        if want or op is None and flag not in self.defs:
            return flag if want else self.add("iszero", flag, out=True, line=line)
        return self.add("iszero", flag, out=True, line=line)

    def flag(self, x):
        return isinstance(x, int) and x < 2 or self.defs.get(x, (None,))[0] in FLAGS

    def guard(self, bad, target, line):
        if bad == 0:
            return
        self.add("guard", bad, attrs={"to": target}, line=line)

    # ABI
    def entry(self, guard_value, nodes):
        words = self.m.words()
        for i, (t, n) in enumerate(words):
            self.leaves[n] = ("arg", i)
        bad = []
        if guard_value:
            self.leaves["callvalue"] = ("callvalue",)
            bad.append("callvalue")
        need = 4 + 32*len(words)
        if words or not self.m.selector & 255:
            self.leaves["calldatasize"] = ("calldatasize",)
            bad.append(self.pure("lt", "calldatasize", need))
        bounds = entry_bounds(nodes)
        for t, n in words:
            # E.g. i <= 2 on the raw word already excludes every negative or unclean int128.
            # A bytesN is left aligned, so a small integer need not be a valid encoding.
            if n in bounds and not t.startswith("bytes"):
                bits = ir.scalar_bits(t) - (1 if t.startswith("int") else 0)
                if bounds[n] < 1 << bits:
                    continue
            self.check_type(t, n, bad)
        for b in bad:
            self.guard(b, FAIL, self.m.line)

    def check_type(self, t, n, bad):
        bits = ir.scalar_bits(t)
        if t.startswith("bytes"):
            if bits < 256:
                bad.append(self.pure("shl", bits, n))
        elif t.startswith("int"):
            if bits < 256:
                half = 1 << (bits-1)
                bad.append(self.pure("shr", bits, self.pure("add", n, half)))
        elif bits < 256:
            bad.append(self.pure("shr", bits, n))

    # Statements
    def body(self, nodes):
        for n in nodes:
            self.node(n)

    def node(self, n):
        op, line = n.op, n.line
        if op in ir.PURE and op not in ("mulhi", "divwide", "muldiv"):
            r = self.pure(op, *n.args, line=line, out=n.out[0])
            if r != n.out[0]:
                self.block.insts.append(Inst("copy", n.out[0], (r,), line=line))
                self.defs[n.out[0]] = self.defs.get(r, ("copy", (r,)))
        elif op in ir.ENV:
            self.leaves[n.out[0]] = (op,)
        elif op == "hole":
            self.leaves[n.out[0]] = op, *n.args
        elif op == "pick":
            first, index = n.args
            first, index = (first+index, None) if isinstance(index, int) else (first, index)
            table = f"$table{first}"
            self.leaves[table] = "table", first
            at = table if index is None else \
                self.add("add", self.pure("mul", index, fixed.STEP, line=line), table, out=True, line=line)
            self.scratch = max(self.scratch, 32)
            self.add("codecopy", 0, at, 32, write=(0, 32), line=line)
            self.add("mload", 0, out=n.out[0], read=(0, 32), line=line)
        elif op == "argsize":
            if self.constructor:
                self.leaves["codesize"] = "codesize",
                self.add("sub", "codesize", ("args",), out=n.out[0], line=line)
            else:
                self.leaves["calldatasize"] = "calldatasize",
                self.add("sub", "calldatasize", 4, out=n.out[0], line=line)
        elif op == "argword":
            if self.constructor:
                # Arguments follow the code. One word at a time keeps every memory address a literal.
                at = self.add("add", n.args[0], ("args",), out=True, line=line)
                self.add("codecopy", 0, at, 32, write=(0, 32), line=line)
                self.add("mload", 0, out=n.out[0], read=(0, 32), line=line)
            else:
                self.add("calldataload", self.pure("add", n.args[0], 4, line=line), out=n.out[0], line=line)
        elif op in ir.READ:
            self.add(op, *n.args, out=n.out[0], line=line)
        elif op == "hash":
            for i, x in enumerate(n.args):
                self.mstore(32*i, x, line)
            size = 32*len(n.args)
            self.add("keccak", 0, size, out=n.out[0], read=(0, size), line=line)
        elif op in ("load", "store"):
            self.add(op, *n.args, out=n.out[0] if n.out else False, attrs=n.attrs, line=line)
        elif op == "array":
            if self.loops:
                raise IRError(f"line {line}: arrays must be declared outside loops")
            if self.function:
                raise IRError(f"line {line}: a shared function cannot hold arrays")
            self.arrays[n.attrs["array"]] = n.attrs["size"]
        elif op in ("aload", "astore"):
            a = n.attrs["array"]
            region = ("array", a)
            index = n.args[0]
            at = ("at", a, index) if isinstance(index, int) else None
            if at is None:
                shifted = self.pure("shl", 5, index, line=line)
                at = self.add("add", shifted, ("at", a, 0), out=True, line=line)
            if op == "aload":
                self.add("mload", at, out=n.out[0], read=region, line=line)
            else:
                self.add("mstore", at, n.args[1], write=region, line=line)
        elif op == "log":
            e = self.p.events[n.attrs["event"]]
            topics = [e.topic] + [x for x, i in zip(n.args, e.flags) if i]
            data = [x for x, i in zip(n.args, e.flags) if not i]
            for i, x in enumerate(data):
                self.mstore(32*i, x, line)
            size = 32*len(data)
            self.add("log", 0, size, *topics, read=(0, size), line=line, attrs={"event": e.name})
        elif op in ("call", "staticcall"):
            self.call(n)
        elif op == "create":
            self.create(n)
        elif op == "invoke":
            # The callee owns low memory up to its frame. Results after the first come back there.
            frame = self.frames[n.attrs["function"]]
            self.scratch = max(self.scratch, frame)
            self.add("invoke" if n.attrs["pure"] else "perform", *n.args, out=n.out[0] if n.out else True,
                     write=(0, frame) if frame else None, line=line,
                     attrs={"function": n.attrs["function"], "loops": repeats(self.p, n.attrs["function"]),
                            "quiet": n.attrs.get("quiet", True)})
            for i, r in enumerate(n.out[1:]):
                self.add("mload", 32*i, out=r, read=(32*i, 32*i+32), line=line)
        elif op == "return" and self.function:
            for i, x in enumerate(n.args[1:]):
                self.mstore(32*i, x, line)
            self.block.term = "leave", (n.args[0] if n.args else 0,)
        elif op == "return":
            if self.constructor and self.graves:
                # The words go into the copy of the runtime that is returned. It stands above all other memory.
                size, places = self.graves
                memory = lambda k: self.leaves.get(n.args[k], ("",))
                # A narrow hole gets its bytes from a word in memory: an argument, or one that is stored below the copy.
                cells = {k: 32*i for i, k in enumerate(dict.fromkeys(k for _, k, w in places if w < 32 and memory(k)[0] != "mem"))}
                start = 32*len(cells)
                image = lambda at, size: (("image", at), ("image", at+size))
                for k, at in cells.items():
                    self.add("mstore", ("image", at), n.args[k], write=image(at, 32), line=line)
                self.add("codecopy", ("image", start), ("runtime",), size, write=image(start, size), line=line)
                for at, k, w in places:
                    if w == 32:
                        self.add("mstore", ("image", start+at), n.args[k], write=image(start+at, 32), line=line)
                        continue
                    source = ("image", cells[k]+32-w) if k in cells else memory(k)[1]+32-w
                    read = image(cells[k]+32-w, w) if k in cells else (source, source+w)
                    self.add("mcopy", ("image", start+at), source, w, read=read, write=image(start+at, w), line=line)
                self.add("return", ("image", start), size, read=image(start, size), line=line)
                self.block.term = "exit",
                return
            if self.constructor:
                self.block.insts.append(Inst("deploy", line=line))
                self.block.term = "exit",
                return
            for i, x in enumerate(n.args):
                self.mstore(32*i, x, line)
            size = 32*len(n.args)
            if size:
                self.add("return", 0, size, read=(0, size), line=line)
            else:
                self.add("stop", line=line, attrs={"handover": True} if self.m.handover else {})
            self.block.term = "exit",
        elif op == "returndata":
            self.words(bytes.fromhex(n.attrs["data"]), 0, line)
            size = len(n.attrs["data"])//2
            self.add("return", 0, size, read=(0, size), line=line)
            self.block.term = "exit",
        elif op == "revert":
            self.revert(n)
        elif op == "note":
            # What a function takes for granted is about its arguments, which are all there at its beginning.
            first = self.block is next(iter(self.blocks.values()))
            if first if "granted" in n.attrs else self.block.id.startswith("join") and not self.block.insts:
                self.block.notes.append(Inst("note", None, n.args, attrs=n.attrs, line=line))
        elif op == "if":
            self.conditional(n)
        elif op == "loop":
            self.loop(n)
        elif op == "yield":
            self.block.term = "yield", n.args
        elif op in ("break", "continue"):
            head, exit = self.loops[-1]
            self.block.term = "jump", (exit if op == "break" else head).id, n.args
        else:
            raise IRError(f"line {line}: cannot compile {op}")

    def words(self, data, at, line):
        for i in range(0, len(data), 32):
            self.mstore(at+i, int.from_bytes(data[i:i+32].ljust(32, b"\0"), "big"), line)

    def request(self, tag, args, line):
        """A selector right aligned in word 0 keeps every argument aligned."""
        self.mstore(0, tag, line)
        for i, x in enumerate(args):
            self.mstore(32*(i+1), x, line)
        return 28, 4+32*len(args)

    def call(self, n):
        target, value, *args = n.args
        line, sig = n.line, n.attrs["signature"]
        if self.constructor:
            raise IRError(f"line {line}: a constructor does not support {'a call of another contract' if sig else 'a payment of ether'} yet. "
                          "Write it into a method that works only once")
        off, size = self.request(evm.selector(sig), args, line) if sig else (0, 0)
        ok, *rest = n.out or (None,)
        replies = len(rest)-1 if rest else 0
        self.scratch = max(self.scratch, 32*replies)
        gas = self.names("gas")
        self.leaves[gas] = "gas",
        head = (gas, target) + ((value,) if n.op == "call" else ())
        args = head + (off, size, 0, 32*replies)
        self.add(n.op, *args, out=ok or True, read=(off, off+size) if size else None,
                 write=(0, 32*replies) if replies else None, line=line,
                 attrs={"signature": sig, "logical": n})
        if rest:
            self.add("returndatasize", out=rest[0], line=line)
            for i, r in enumerate(rest[1:]):
                self.add("mload", 32*i, out=r, read=(32*i, 32*i+32), line=line)

    def create(self, n):
        """The creation code of the other contract is the tail of this one."""
        name, line = n.attrs["name"], n.line
        if self.constructor:
            raise IRError(f"line {line}: a constructor does not support the creation of another contract yet. Create {name} in a method")
        if name not in self.p.library:
            raise IRError(f"line {line}: no creation code for {name}")
        code, distance = self.p.library[name]
        value, *args = n.args
        self.leaves["codesize"] = "codesize",
        self.scratch = max(self.scratch, len(code))
        self.add("codecopy", 0, self.pure("sub", "codesize", distance), len(code), write=(0, len(code)), line=line)
        for i, x in enumerate(args):
            self.mstore(len(code)+32*i, x, line)
        size = len(code)+32*len(args)
        self.add("create", value, 0, size, out=n.out[0] if n.out else True, read=(0, size), line=line,
                 attrs={"name": name, "logical": n})

    def revert(self, n):
        a = n.attrs
        if a.get("error"):
            tag = evm.selector(f"{a['error']}({','.join(self.p.errors[a['error']])})")
            off, size = self.request(tag, n.args, n.line)
        elif "reason" in a:
            data = reason(a["reason"])
            self.mstore(0, int.from_bytes(data[:4], "big"), n.line)
            self.words(data[4:], 32, n.line)
            off, size = 28, len(data)
        else:
            off = size = 0
        self.add("revert", off, size, read=(off, off+size) if size else None, line=n.line)
        self.block.term = "exit",

    def failure(self, nodes):
        """Label of a terminal block for a branch that only computes and reverts."""
        if not nodes or nodes[-1].op != "revert" or any(
                x.op not in ir.PURE and x.op not in ir.ENV for x in nodes[:-1]):
            return None
        last = nodes[-1]
        if len(nodes) == 1 and not last.attrs.get("error") and "reason" not in last.attrs:
            return FAIL
        key = None
        if all(isinstance(a, int) for a in last.args):
            key = last.attrs.get("error"), last.attrs.get("reason"), last.args
            if key in self.shared:
                return self.shared[key]
        saved, self.block = self.block, self.new("revert", line=last.line)
        self.body(nodes)
        target, self.block = self.block.id, saved
        if key:
            self.shared[key] = target
        return target

    def conditional(self, n):
        flag, line = n.args[0], n.line
        for side in (0, 1):
            target = self.failure(n.blocks[side])
            if target:
                self.guard(self.truth(flag, side == 0, line), target, line)
                rest = n.blocks[1-side]
                self.body(rest[:-1])
                last = rest[-1]
                if last.op == "yield":
                    for o, a in zip(n.out, last.args):
                        self.block.insts.append(Inst("copy", o, (a,), line=line))
                        self.defs[o] = self.defs.get(a, ("copy", (a,)))
                else:
                    self.node(last)
                return
        # Pick the polarity that needs no final ISZERO.
        direct = self.defs.get(flag, (None,))[0] not in ("iszero", "eq")
        test = self.truth(flag, direct, line)
        source = self.block
        ends, starts = [], []
        for nodes in n.blocks:
            self.block = self.new("arm", line=nodes[0].line or line)
            starts.append(self.block.id)
            self.body(nodes)
            ends.append(self.block)
        yes, no = starts if direct else starts[::-1]
        source.term = "branch", test, yes, no
        falls = [b for b in ends if b.term and b.term[0] == "yield"]
        if falls:
            self.block = self.new("join", n.out, line=line)
            for b in falls:
                b.term = "jump", self.block.id, b.term[1]

    def loop(self, n):
        line = n.line
        head = self.new("loop", n.attrs["vars"], line=line,
                        loop={k: n.attrs[k] for k in (*ir.NOTES, "scope") if k in n.attrs})
        head.depth += 1
        self.block.term = "jump", head.id, n.args
        exit = self.new("exit", n.out, line=line)
        self.loops.append((head, exit))
        self.block = head
        self.body(n.blocks[0])
        self.loops.pop()
        self.block = exit


def build(program, method, nodes, names, guard_value=False, constructor=False, frames=None):
    b = Builder(program, names, method, constructor, frames)
    if isinstance(method, ir.Function):
        b.function = method
    elif not constructor and method is not program.receive:
        b.entry(guard_value, nodes)
    b.body(nodes)
    f = Graph(b)
    f.resolve()
    f.tidy()
    return f


def void_returns(program, graph):
    """A function without a result hands nothing back. Without this it hands back a zero that every caller drops.

    This comes after the graph is tidy, so a result that somebody drops still has its place. The name of the zero stays as
    the name of the place where the call returns to.
    """
    for block in graph.blocks.values():
        if block.term[0] == "leave" and graph.function.results == 0:
            block.term = "leave", ()
        for inst in block.insts:
            if inst.op in ("invoke", "perform"):
                callee = program.functions.get(inst.attrs["function"])
                if callee is not None and callee.results == 0:
                    inst.attrs = inst.attrs | {"continuation": inst.out}
                    inst.out = None


class Graph:
    def __init__(self, b):
        self.blocks, self.leaves, self.scratch = b.blocks, b.leaves, b.scratch
        self.method, self.names, self.function = b.m, b.names, b.function
        self.entry = next(iter(b.blocks))
        self.meets = frozenset()    # joins whose paths go on as one
        self.quiet = False
        self.ways = {}              # called function -> (its ways that end the call, its ways back)
        self.apart = frozenset()    # heads of loops whose paths differ in more than the first round, see `differing`
        self.arrays, at = {}, b.scratch
        for a, size in b.arrays.items():
            self.arrays[a] = at, at+32*size
            at += 32*size
        self.top = at

    def resolve(self):
        """Replace array regions by fixed addresses."""
        def region(r):
            return self.arrays[r[1]] if r and r[0] == "array" else r

        for b in self.blocks.values():
            for i in b.insts:
                args = []
                for a in i.args:
                    if isinstance(a, tuple):
                        at = self.arrays[a[1]][0] + 32*a[2]
                        a = at
                        if i.op in ("mload", "mstore"):
                            i.read, i.write = i.read and (at, at+32), i.write and (at, at+32)
                    args.append(a)
                i.args = tuple(args)
                i.read, i.write = region(i.read), region(i.write)

    def targets(self, b):
        t = b.term
        return [t[1]] if t[0] == "jump" else list(t[2:]) if t[0] == "branch" else []

    def exits(self, b):
        """Terminal blocks entered from guards."""
        return [i.attrs["to"] for i in b.insts if i.op == "guard" and i.attrs["to"] != FAIL]

    def order(self):
        """Reverse postorder, with the successor of a loop after its body."""
        seen, out = set(), []
        stack = [(self.entry, None)]
        while stack:
            b, it = stack.pop()
            if it is None:
                if b in seen:
                    continue
                seen.add(b)
                block = self.blocks[b]
                it = iter(sorted(self.targets(block) + self.exits(block),
                                 key=lambda t: self.blocks[t].depth))
            for t in it:
                if t not in seen:
                    stack += [(b, it), (t, None)]
                    break
            else:
                out.append(b)
        return out[::-1]

    def preds(self):
        out = {b: [] for b in self.blocks}
        for b in self.order():
            for t in self.targets(self.blocks[b]) + self.exits(self.blocks[b]):
                out[t].append(b)
        return out

    def natural(self, head):
        """Blocks of the natural loop with this head."""
        order, preds, inside = {b: k for k, b in enumerate(self.order())}, self.preds(), {head}
        todo = [p for p in preds[head] if order[p] >= order[head]]
        while todo:
            b = todo.pop()
            if b not in inside:
                inside.add(b)
                todo += preds[b]
        return inside

    def above(self):
        """The last block that all paths to a block share, without the ways back in loops, and where each block is
        entered from: (block -> block, block -> blocks)."""
        order = self.order()
        at = {b: k for k, b in enumerate(order)}
        came = {b: [] for b in order}
        for b in order:
            for t in self.targets(self.blocks[b]):
                if at[t] > at[b]:
                    came[t].append(b)
        above = {}
        for b in order:
            ways = [p for p in came[b] if p in above or p == self.entry]
            if b == self.entry or not ways:
                continue
            d = ways[0]
            for p in ways[1:]:
                while d != p:
                    while at[d] > at[p]:
                        d = above[d]
                    while at[p] > at[d]:
                        p = above[p]
            above[b] = d
        return above, came

    def ahead(self, head, came):
        """The blocks that lead to a loop and compute nothing, from the head to the place where paths meet."""
        out = [head]
        while len(came[out[-1]]) == 1:
            b = self.blocks[came[out[-1]][0]]
            if b.term[0] != "jump" or any(i.op != "mstore" for i in b.insts):
                break
            out.append(b.id)
        return out

    def differing(self):
        """Heads of loops where paths cannot go on as one: a word that was chosen on the way there is needed after
        the first round began. The annotation of the loop does not say what it is, but the notes of the join can."""
        came, out, used = self.above()[1], set(), {}
        for name, b in self.blocks.items():
            t = b.term
            end = t[2] if t[0] == "jump" else t[1:2] if t[0] == "branch" else t[1] if t[0] == "leave" else ()
            for x in {*b.keeps, *(a for i in b.insts for a in i.args), *end}:
                if isinstance(x, str):
                    used.setdefault(x, set()).add(name)
        for head, b in self.blocks.items():
            if b.loop is not None:
                way = self.ahead(head, came)[1:]
                if any(used.get(x, set()) - set(way) for w in way for x in self.blocks[w].params):
                    out.add(head)
        return frozenset(out)

    def shared(self):
        """Places where paths meet and can go on as one: block -> (where they part, the blocks between, the last ones).

        Behind a loop's head only its invariant is known, and it does not say what the paths have checked since they
        parted. So they stay apart if one of them has checked anything. Other places are used only if `meets` names them,
        because their notes have to say it. A path that calls, writes or logs on its way leaves another state behind,
        so such paths stay apart too.
        """
        order = self.order()
        above, came = self.above()
        out = {}
        for head in order:
            if self.blocks[head].loop is None and head not in self.meets or head in self.apart:
                continue
            meet = self.ahead(head, came)[-1] if self.blocks[head].loop is not None else head
            if len(came[meet]) < 2:
                continue
            split, between, todo = above[meet], {meet} - {head}, list(came[meet])
            while todo:
                b = todo.pop()
                if b != split and b not in between:
                    between.add(b)
                    todo += came[b]
                    if self.blocks[b].loop is not None:
                        todo += self.natural(b)
            insts = [i for b in between for i in self.blocks[b].insts]
            element = any(i.op in ("mload", "mstore") and not isinstance(i.args[0], int) for i in insts)
            taken = any(split == x for x, _, _ in out.values())
            checked = self.blocks[head].loop is not None and any(i.op == "guard" for i in insts)
            if not (element or taken or checked or any(i.op in ACTS and not (self.quiet and i.attrs.get("quiet")) for i in insts)):
                out[head] = split, between, came[meet]
        return out

    def paths(self, meets, inner=lambda name: 1, back=1):
        """How many ends the exploration has if the paths to the heads of loops and to `meets` go on as one.

        At a join only those go on as one that parted at the same time. Paths that were apart before that stay apart.
        `back` is how many ends each return of a shared function has behind it in the callers. A caller follows every way of
        a function in `ways`. Another one counts as one way with one end.
        """
        order, total = self.order(), 0
        at = {b: k for k, b in enumerate(order)}
        above, went = self.above()[0], {}
        came = dict.fromkeys(order, 0)
        came[self.entry] = 1
        for b in order:
            block, n = self.blocks[b], came[b]
            if block.loop is not None and b not in self.apart:
                total, n = total+n, 1
            elif b in meets and n > went.get(above.get(b), n):
                total, n = total+n, went[above[b]]
            for i in block.insts:
                stop, on = ((1, 1) if i.op == "guard" else (0, 1) if i.op not in ("invoke", "perform")
                            else self.ways.get(i.attrs["function"]) or (inner(i.attrs["function"]), 1))
                total, n = total+n*stop, n*on
            went[b] = n
            after = self.targets(block)
            if not after:
                total += n*(back if block.term[0] == "leave" else 1)
            for t in after:
                if at[t] > at[b]:
                    came[t] += n
                else:
                    total += n
        return total

    def through(self):
        """The ways of a function that end the call, and those that go back to the caller."""
        stop = self.paths(self.meets, back=0)
        return stop, self.paths(self.meets)-stop

    def told(self):
        """Joins whose notes say where every word comes from."""
        out = []
        for b, block in self.blocks.items():
            if block.loop is None and block.notes and all(any(p in n.args for n in block.notes) for p in block.params):
                out.append(b)
        return out

    def tidy(self):
        """Merge blocks with one predecessor, forward copies, drop dead code and stores."""
        changed = True
        while changed:
            changed = False
            live = self.order()
            self.blocks = {b: self.blocks[b] for b in live}
            preds = self.preds()
            for b in live:
                block = self.blocks.get(b)
                while block and block.term[0] == "jump" and len(preds[block.term[1]]) == 1 and block.term[1] != b:
                    t = self.blocks.pop(block.term[1])
                    block.insts += [Inst("copy", p, (a,)) for p, a in zip(t.params, block.term[2])]
                    block.insts += t.insts
                    block.term = t.term
                    changed = True
        self.copies()
        self.merge_guards()
        self.memory()
        self.dead()

    def sub(self, a):
        """The name that a copy stands for."""
        while a in self.copied:
            a = self.copied[a]
        return a

    def copies(self):
        self.copied = {i.out: i.args[0] for b in self.blocks.values() for i in b.insts if i.op == "copy"}
        atom = self.sub
        for b in self.blocks.values():
            b.insts = [i for i in b.insts if i.op != "copy"]
            for i in [*b.insts, *b.notes]:
                i.args = tuple(atom(a) for a in i.args)
            t = b.term
            if t[0] == "jump":
                b.term = "jump", t[1], tuple(atom(a) for a in t[2])
            elif t[0] == "branch":
                b.term = "branch", atom(t[1]), *t[2:]
            elif t[0] == "leave":
                b.term = "leave", tuple(atom(a) for a in t[1])

    def merge_guards(self):
        """Two failures with one outcome need one JUMPI if nothing happens between them.

        The lock keeps its own. A proof has to tell a call that the lock refused from one that failed.
        A loop comes between them as well. Its bounds, and so its gas, rest on the checks before it.
        """
        def locked(x, defs):
            # A long product uses each of its words several times, so every name is followed once.
            if x not in known:
                i = defs.get(x)
                known[x] = i is not None and bool(i.attrs.get("transient") or any(locked(a, defs) for a in i.args if isinstance(a, str)))
            return known[x]
        for b in self.blocks.values():
            defs, known = {i.out: i for i in b.insts if i.out}, {}
            last, out = None, []
            for i in b.insts:
                if i.op == "guard" and locked(i.args[0], defs):
                    last = None
                elif i.op == "guard" and last and last.attrs["to"] == i.attrs["to"]:
                    x, y = last.args[0], i.args[0]
                    if x == y:
                        continue
                    out.remove(last)
                    a, c = defs.get(x), defs.get(y)
                    if a and c and a.op == c.op == "shr" and a.args[0] == c.args[0]:
                        joined = Inst("or", self.names("g"), (a.args[1], c.args[1]), line=i.line)
                        both = Inst("shr", self.names("g"), (a.args[0], joined.out), line=i.line)
                        out += [joined, both]
                    else:
                        both = Inst("or", self.names("g"), (x, y), line=i.line)
                        out.append(both)
                    defs[both.out] = both
                    i = Inst("guard", None, (both.out,), attrs=i.attrs, line=i.line)
                    last = i
                elif i.op == "guard":
                    last = i
                elif i.op in IMPURE or i.attrs.get("loops"):
                    last = None
                out.append(i)
            b.insts = out

    def memory(self):
        """Drop stores of a value the word already holds. A call starts with zeros, a shared function does not."""
        blank = None if self.function else 0
        order = self.order()
        state = {self.entry: {}}
        work = [self.entry]

        def step(b, s, edit=False):
            s, out = dict(s), []
            for i in b.insts:
                if i.write:
                    lo, hi = i.write
                    if i.op == "mstore" and i.args[0] == lo and lo % 32 == 0:
                        if s.get(lo, blank) == i.args[1]:
                            continue
                        s[lo] = i.args[1]
                    else:
                        for w in range(lo//32*32, hi, 32):
                            s[w] = None
                out.append(i)
            if edit:
                b.insts = out
            return s
        while work:
            b = work.pop(0)
            s = step(self.blocks[b], state[b])
            for t in self.targets(self.blocks[b]) + self.exits(self.blocks[b]):
                old = state.get(t)
                if old is None:
                    new = s
                else:
                    new = {k: old.get(k, blank) if old.get(k, blank) == s.get(k, blank) else None for k in {*old, *s}}
                if self.blocks[b].loop is None and old == new:
                    continue
                if old != new:
                    state[t] = new
                    if t not in work:
                        work.append(t)
        # A guard may leave early, before later stores. Terminal blocks see any prefix.
        for b in order:
            for t in self.exits(self.blocks[b]):
                state[t] = {w: None for w in range(0, self.top, 32)}
        self.known = {}
        for b in order:
            self.known[b] = state[b]
            step(self.blocks[b], state[b], True)

    def dead(self):
        while True:
            used = {a for b in self.blocks.values() for i in b.insts for a in i.args}
            for b in self.blocks.values():
                if b.term[0] == "jump":
                    used.update(b.term[2])
                elif b.term[0] == "branch":
                    used.add(b.term[1])
                elif b.term[0] == "leave":
                    used.update(b.term[1])
            changed = False
            for b in self.blocks.values():
                keep = [i for i in b.insts if i.out in used or i.op in ("store", "mstore", "log", "call",
                        "staticcall", "create", "guard", "return", "revert", "stop", "deploy", "invoke", "perform", "codecopy", "mcopy")]
                changed |= len(keep) != len(b.insts)
                b.insts = keep
            for b in self.blocks.values():
                gone = [k for k, p in enumerate(b.params) if p not in used]
                if gone:
                    changed = True
                    b.params = tuple(p for k, p in enumerate(b.params) if k not in gone)
                    for c in self.blocks.values():
                        if c.term[0] == "jump" and c.term[1] == b.id:
                            c.term = "jump", b.id, tuple(a for k, a in enumerate(c.term[2]) if k not in gone)
            if not changed:
                return

    def liveness(self):
        """Names needed at each block entry, leaves included."""
        live = {b: set() for b in self.blocks}
        changed = True
        order = self.order()[::-1]
        while changed:
            changed = False
            for b in order:
                block = self.blocks[b]
                need = set()
                t = block.term
                for x in self.targets(block):
                    need |= live[x] - set(self.blocks[x].params)
                need.update(t[2] if t[0] == "jump" else [t[1]] if t[0] == "branch" else
                            [*t[1], RET] if t[0] == "leave" else [])
                for i in reversed(block.insts):
                    need.discard(i.out)
                    need.update(i.args)
                    if i.op == "guard" and i.attrs["to"] != FAIL:
                        need |= live[i.attrs["to"]]
                need = {a for a in need if isinstance(a, str)} | set(block.keeps)
                if need != live[b]:
                    live[b], changed = need, True
        return live
