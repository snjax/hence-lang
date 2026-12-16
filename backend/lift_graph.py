"""Untrusted, context-sensitive control-flow hints recovered from linked bytes.

Stack entries are immediate constants or unknown, in EVM bottom-first order.
Identical (PC, abstract stack) pairs share a continuation. Distinct callers
of one subroutine still retain their individual return addresses. Summary
edges are proposals: neither their names nor this analysis certify a kernel.
"""
from collections import Counter
from dataclasses import dataclass

if __package__:
    from . import generate, lift as paths, lift_ack, lift_emit, lift_kernel, lift_remote
else:
    import generate, lift as paths, lift_ack, lift_emit, lift_kernel, lift_remote


@dataclass(frozen=True)
class Node:
    pc: int
    stack: tuple[int | None, ...]
    kind: str
    args: tuple
    edges: tuple[int, ...]  # postorder IDs. Branch edges are (fall through, taken).


@dataclass(frozen=True)
class Graph:
    nodes: tuple[Node, ...]

    @property
    def entry(self):
        return len(self.nodes) - 1

    @property
    def joins(self):
        return {i for i, n in Counter(e for op in self.nodes for e in op.edges).items() if n > 1}

    def _word_return(self, i):
        op = self.nodes[i]
        # Query.word covers a terminal PUSH0 MSTORE PUSH1 32 PUSH0 RETURN.
        for kind, args in (("next", (".zero",)), ("word", (0,)),
                           ("next", ("(.push 1 32)",)), ("next", (".zero",))):
            if (op.kind, op.args) != (kind, args):
                return False
            op = self.nodes[op.edges[0]]
        return op.kind == "reply"

    def lean(self, profile, *, bound_loads=True):
        """Produce a let-shared trace where an existing Lean trace type fits.

        Unsupported operations fail explicitly. In particular, Query has
        no scratch memory and cannot make an external call.
        """
        if profile not in ("Query", "Remote", "Remote.Sequence"):
            raise ValueError(f"unknown trace profile {profile!r}")
        query = profile == "Query"
        # Suggest the highest statically written word as a scratch bound
        # for computed offsets. Lean proves this separately at each load.
        # On a graph with no such writes, keep the unpriced instruction.
        last_word = max((n.args[0] for n in self.nodes if n.kind == "word"), default=None)
        joins, exprs, shared = self.joins, [], []
        live, terminals = {self.entry}, set()
        for i in reversed(range(self.entry+1)):
            if i not in live:
                continue
            if query and self._word_return(i):
                terminals.add(i)
            else:
                live.update(self.nodes[i].edges)
        for i, op in enumerate(self.nodes):
            if i not in live:
                exprs.append(None)
                continue
            name, args, edges = op.kind, op.args, op.edges
            if query:
                if i in terminals:
                    name, args, edges = "word", (), ()
                elif name == "kernel":
                    name, args = "invoke", args[:2]
                elif name not in ("next", "go", "branch", "clock", "shr", "revert"):
                    raise ValueError(f"unsupported {profile} step {name} at pc {op.pc}")
            else:
                if name in ("next", "go", "clock", "store", "xor", "dup", "swap"):
                    inst = "." + " ".join(map(str, (name,) + args))
                    name, args = "op", (f"({inst})" if args else inst,)
                elif name == "kernel":
                    args = args[:2]
                elif name == "calc":
                    args = ("." + args[0], args[1])
                elif name in ("move", "reason", "log") and profile == "Remote.Sequence":
                    pass
                elif (name == "mload" and profile == "Remote" and bound_loads
                      and op.stack[-1] is None and last_word is not None):
                    name, args = "boundedLoad", (last_word,)
                elif name in ("mload", "mstore", "mul", "shl") or (name == "reply" and profile == "Remote"):
                    pass
                elif name not in ("branch", "word", "invoke", "self", "done", "revert"):
                    raise ValueError(f"unsupported {profile} step {name} at pc {op.pc}")
            term = "." + " ".join(map(str, (name,) + args + tuple(exprs[e] for e in edges)))
            if edges:
                term = "(" + term + ")"
            if i in joins:
                shared.append(f"let g{i} : {profile}.Trace := {term}")
                term = f"g{i}"
            exprs.append(term)
        if not shared:
            return exprs[-1]
        return "(" + "; ".join(shared + [exprs[-1]]) + ")"


def lift(code, start, *, kernels=None, effects=False, arithmetic=True, fuel=4096):
    """Lift from the checked body PC. kernels maps entries to (Lean name, arity).

    A checked arithmetic helper, a kernel and an ABI call each have one
    explicit success edge. Their refusal edges are implicit in the helper
    and must be verified independently. Ordinary JUMPI has both edges.
    Use arithmetic=False to retain explicit guards for legacy remote traces.
    """
    if type(fuel) is not int or fuel < 1:
        raise ValueError("invalid graph fuel")
    targets = set(generate.jumpdests(code))
    kernels = kernels or {}
    if type(start) is not int or not 0 <= start < len(code):
        raise ValueError("invalid entry")
    if effects:
        if not code.startswith(paths.ACQUIRE, start):
            raise ValueError("expected transient acquire")
        start += len(paths.ACQUIRE)

    def decode(pc, stack):
        def require(n):
            if len(stack) < n:
                raise ValueError(f"stack underflow at pc {pc}")

        def dest(d):
            if d not in targets:
                raise ValueError(f"invalid destination {d} at pc {pc}")
            return d

        if not 0 <= pc < len(code) or len(stack) > 1024:
            raise ValueError(f"invalid graph boundary at pc {pc}")
        if pc in kernels:
            name, arity = kernels[pc]
            if not isinstance(name, str) or type(arity) is not int or not 0 <= arity < len(stack):
                raise ValueError(f"invalid kernel at pc {pc}")
            lift_kernel._name(name)
            dest(pc)
            ret = dest(stack[-1-arity])
            return "kernel", (name, ret, arity), ((ret, stack[:-1-arity] + (None,)),)
        if code.startswith(paths.REJECT, pc):
            return "revert", (), ()
        if effects and code.startswith(paths.RELEASE, pc):
            return "done", (), ()
        op, nxt = code[pc], pc + 1
        if not effects and op == 0xf3 and stack[-2:] == (32, 0):
            return "reply", (), ()
        if effects and op == 0xfd:
            require(2)
            return "reason", (), ()
        if effects and 0xa0 <= op <= 0xa4:
            k = op - 0xa0
            require(k + 2)
            return "log", (k,), ((nxt, stack[:-2-k]),)
        if op == 0x5a:
            if effects and code.startswith(b"\x5a\xf1", pc):
                ack = lift_ack.recover(code, pc, stack)
                return "move", (ack.mode, ack.reject, ack.ret), ((ack.ret, stack[:-ack.popped]),)
            bad, ret = lift_remote.strict_call(code, pc, stack)
            return "invoke", (dest(bad), dest(ret)), ((ret, stack[:-6] + (None,)),)
        if arithmetic and (calc := paths.calculation(code, pc)):
            require(2)
            name, bad, end = calc
            return "calc", (name, dest(bad)), ((end, stack[:-2] + (None,)),)
        if 0x60 <= op <= 0x7f:
            width = op - 0x5f
            nxt += width
            if nxt > len(code):
                raise ValueError(f"truncated PUSH at pc {pc}")
            v = int.from_bytes(code[pc+1:nxt], "big")
            kind, args, out = "next", (f"(.push {width} {v})",), stack + (v,)
        elif 0x80 <= op <= 0x9f:
            out = list(stack)
            lift_emit.shuffle(out, op, pc)
            kind, args = ("dup", (op-0x7f,)) if op < 0x90 else ("swap", (op-0x8f,))
        elif op in (0x56, 0x57):
            require(op - 0x55)
            target = dest(stack[-1])
            if op == 0x57:
                return "branch", (target,), ((nxt, stack[:-2]), (target, stack[:-2]))
            kind, args, out, nxt = "go", (target,), stack[:-1], target
        elif op == 0x52:
            require(2)
            off = stack[-1]
            if off is None:
                kind, args = "mstore", ()
            elif off % 32:
                raise ValueError(f"expected aligned MSTORE at pc {pc}")
            else:
                kind, args = "word", (off // 32,)
            out = stack[:-2]
        elif op == 0x51:
            require(1)
            kind, args, out = "mload", (), stack[:-1] + (None,)
        elif op == 0x30:
            kind, args, out = "self", (), stack + (None,)
        elif op in (0x02, 0x1b, 0x1c):
            require(2)
            kind, args, out = {2:"mul", 27:"shl", 28:"shr"}[op], (), stack[:-2] + (None,)
        elif op in paths.OPS or (op in paths.EFFECTS and (effects or op != 0x55)):
            name, pop, push = (paths.OPS if op in paths.OPS else paths.EFFECTS)[op]
            require(pop)
            kind, args = ("next", (name,)) if op in paths.OPS else (name, ())
            out = stack[:len(stack)-pop] + (0 if op == 0x5f else None,) * push
        else:
            raise ValueError(f"unsupported graph opcode {op:#x} at pc {pc}")
        return kind, args, ((nxt, tuple(out)),)

    # Non-recursive postorder. Keep one node per abstract state, even if
    # the number of paths through a diamond chain is exponential.
    nodes, ids, active = [], {}, {}
    work = [((start, ()), False)]
    while work:
        key, returning = work.pop()
        if key in ids:
            continue
        if returning:
            kind, args, edges = active.pop(key)
            ids[key] = len(nodes)
            nodes.append(Node(*key, kind, args, tuple(ids[e] for e in edges)))
            continue
        if key in active or len(active) + len(ids) >= fuel:
            raise ValueError(f"no bounded acyclic graph at pc {key[0]}")
        active[key] = decode(*key)
        work.append((key, True))
        work.extend((e, False) for e in active[key][2])
    return Graph(tuple(nodes))
