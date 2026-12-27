"""Worst-case gas of the final bytes, by a symbolic walk over all paths.

Prices follow the checker: a slot is warm only after an access with the same
symbolic key on this path, and every SSTORE costs 20,000 more than its access.
Loops need a bound on the number of iterations. Memory expansion is charged
once, for the largest size on any path.

One price holds for the rounds of a loop and one for the ways from a branch to
the place where they meet, wherever the code is used. So the walk is repeated
until these prices grow no more.
"""
import sys
from dataclasses import dataclass, field, replace

from .evm import MAX, NAMES, OPS
from .interp import arithmetic

UNKNOWN = None
STEPS = 400_000
CALLS = ("call", "staticcall", "create")
BACK = "back"               # the return from a shared function


sys.setrecursionlimit(20000)


class Unbounded(Exception):
    pass


@dataclass
class Cost:
    """`gas` to the end of the call, or minus infinity when no path ends. `calls` is the largest number of calls on a way to the
    end, which need not be the dearest way: a claim without calls says that no way has one."""
    gas: float = float("-inf")
    calls: float = float("-inf")
    back: dict = field(default_factory=dict)    # loop head -> the worst gas and the most calls of all ways back
    size: int = 0
    leave: dict = field(default_factory=dict)
    """Ways that end where others go on: the caller of a shared function, or a pc where paths meet.
    Each has the worst gas, the most calls, the slots that are warm on every way, and one of the stacks."""

    def join(self, other):
        back = dict(self.back)
        for h, v in other.back.items():
            back[h] = most(back.get(h, v), v)
        leave = dict(self.leave)
        for k, b in other.leave.items():
            a = leave.get(k, b)
            leave[k] = *most(a[:2], b[:2]), a[2] & b[2], a[3]
        return Cost(max(self.gas, other.gas), max(self.calls, other.calls), back, max(self.size, other.size), leave)

    def after(self, gas, calls=0, size=0):
        return Cost(self.gas+gas, self.calls+calls, {h: (g+gas, c+calls) for h, (g, c) in self.back.items()},
                    max(self.size, size),
                    {k: (g+gas, c+calls, *rest) for k, (g, c, *rest) in self.leave.items()})


def most(a, b):
    """The larger gas and the larger number of calls of two ways, whichever of them has it."""
    return tuple(map(max, a, b))


def memory(size):
    words = (size+31)//32
    return 3*words + words*words//512


class Walk:
    def __init__(self, code, loops, joins, functions, splits, helps, holes=(), top=0):
        """loops: head pc -> (bound, stack positions that vary). top: end of all arrays.

        joins: pc -> stack positions that differ between incoming paths.
        functions: entry pc -> number of parameters, below the return address on the stack.
        splits: pc of a branch -> the pc where its paths meet and go on as one.
        helps: pc of a call of a library -> the gas of its method.
        holes: where the constructor puts words into the code. Nobody knows them here.
        """
        self.splits, self.helps, self.holes = splits, helps, holes
        self.joins, self.functions, self.summaries, self.top = joins, functions, {}, top
        self.code, self.loops, self.fresh, self.steps = code, loops, 0, 0
        self.dests, pc = set(), 0
        while pc < len(code):
            if code[pc] == 0x5b:
                self.dests.add(pc)
            pc += 1 + (code[pc]-0x5f if 0x60 <= code[pc] <= 0x7f else 0)
        self.paths = 0
        self.rounds, self.arms = {}, {}     # the prices so far: head pc -> gas, pc of a branch -> gas

    def price(self, table, pc, gas):
        table[pc] = max(table.get(pc, 0), gas)
        return table[pc]

    def unknown(self):
        self.fresh += 1
        return "?", self.fresh

    def run(self, selector):
        """The worst cost for a selector, or for empty calldata if it is None."""
        self.selector, self.steps, self.paths, self.memo = selector, 0, 0, {}
        cost = self.walk(0, [], frozenset(), (), 0)
        return cost.after(memory(cost.size))

    def visit(self, pc, stack, warm, heads):
        """Walk from a jump target. States that differ only in names of unknown values cost the same."""
        if pc in self.joins:
            stack = [self.unknown() if i in self.joins[pc] else x for i, x in enumerate(stack)]
        names = {}

        def plain(x):
            if isinstance(x, tuple):
                if x[0] == "?":
                    return "?", names.setdefault(x[1], len(names))
                return tuple(plain(y) for y in x)
            return x

        def reachable(x):
            return not isinstance(x, tuple) or (x[1] in names if x[0] == "?" else all(reachable(y) for y in x))
        shape = tuple(plain(x) for x in stack)
        key = pc, heads, shape, frozenset(plain(x) for x in warm if reachable(x))
        if key not in self.memo:
            self.memo[key] = self.walk(pc, stack, warm, heads, 0)
        return self.memo[key]

    def invoke(self, pc, stack, warm, heads):
        """A function is walked once for each set of warm slots, whatever its arguments are."""
        n = 1+self.functions[pc]
        back, rest = stack[0], stack[n:]
        fixed = frozenset(x for x in warm if isinstance(x[1], int))
        if (pc, fixed) not in self.summaries:
            frame = [("leave",)] + [self.unknown() for _ in range(n-1)]
            self.summaries[pc, fixed] = self.visit(pc, frame, fixed, ())
        s = self.summaries[pc, fixed]
        out = Cost(s.gas, s.calls, {}, s.size)
        if BACK not in s.leave:
            return out
        gas, calls, seen, returned = s.leave[BACK]
        seen = frozenset(x for x in seen if isinstance(x[1], int))
        return out.join(self.visit(back, [self.unknown() for _ in returned]+rest, warm | seen, heads).after(gas, calls))

    def walk(self, pc, stack, warm, heads, size):
        gas = calls = 0
        stack, start = list(stack), pc
        while True:
            if ("until", pc) in heads:
                return Cost(size=size, leave={pc: (gas, calls, warm, tuple(stack))})
            if pc in self.joins and pc != start:        # entered without a jump
                return self.visit(pc, stack, warm, heads).after(gas, calls, size)
            self.steps += 1
            if self.steps > STEPS:
                raise Unbounded("too many paths")
            op = self.code[pc] if pc < len(self.code) else 0
            name = NAMES.get(op)
            if pc in self.loops and (not heads or heads[-1] != (pc, "entered")):
                if (pc, "open") in heads:
                    return Cost(back={pc: (gas, calls)}, size=size)
                bound, varies = self.loops[pc]
                if not isinstance(bound, int):
                    raise Unbounded(f"loop at {pc} has no numeric bound")
                for i in varies:
                    stack[i] = self.unknown()
                inner = self.visit(pc, stack, warm, (*heads, (pc, "open"), (pc, "entered"))).after(0)
                g, c = inner.back.pop(pc, (0, 0))
                g = self.price(self.rounds, pc, g)
                return inner.after(gas + bound*g, calls + bound*c, size)
            if heads and heads[-1] == (pc, "entered"):
                heads = heads[:-1]
            if name is None or name in ("stop", "return", "revert"):
                if name in ("return", "revert"):
                    size = max(size, self.extent(stack[0], stack[1]))
                self.paths += 1
                return Cost(gas, calls, {}, size)
            if name.startswith("push"):
                n = op-0x5f
                stack.insert(0, ("hole", pc+1) if pc+1 in self.holes else int.from_bytes(self.code[pc+1:pc+1+n], "big"))
                gas += 3 if n else 2
                pc += 1+n
                continue
            if name.startswith("dup"):
                stack.insert(0, stack[op-0x80])
                gas += 3
            elif name.startswith("swap"):
                k = op-0x8f
                stack[0], stack[k] = stack[k], stack[0]
                gas += 3
            elif name == "jump":
                gas += 8
                pc = stack.pop(0)
                if pc == ("leave",):
                    return Cost(size=size, leave={BACK: (gas, calls, warm, tuple(stack))})
                if pc in self.functions:
                    return self.invoke(pc, stack, warm, heads).after(gas, calls, size)
                if pc not in self.dests:
                    raise Unbounded(f"jump to {pc}")
                return self.visit(pc, stack, warm, heads).after(gas, calls, size)
            elif name == "jumpi":
                gas += 10
                to, cond = stack.pop(0), stack.pop(0)
                if isinstance(cond, int):
                    pc = to if cond else pc+1
                    continue
                meet = self.splits.get(pc)
                inner = heads if meet is None else (*heads, ("until", meet))
                both = self.visit(to, stack, warm, inner).join(self.visit(pc+1, stack, warm, inner))
                if meet in both.leave:
                    # The checker goes on with what was known at the branch, so with the slots that were warm there.
                    g, c, _, at = both.leave[meet]
                    g = self.price(self.arms, pc, g+10)-10
                    rest = {k: v for k, v in both.leave.items() if k != meet}
                    # The ways end here for the checker, also in a loop, where no other end counts what a part of a round costs.
                    both = Cost(max(both.gas, g), both.calls, both.back, both.size, rest)
                    both = both.join(self.visit(meet, list(at), warm, heads).after(g, c))
                return both.after(gas, calls, size)
            else:
                _, needs, gives, price = OPS[name]
                a, stack = stack[:needs], stack[needs:]
                gas += price
                result = None
                if name in ("sload", "sstore", "balance", "extcodesize"):
                    key = (name[1:] in ("load", "store"), a[0])
                    if key in warm:
                        gas -= price - (100 if name != "sstore" else 20000)
                    warm |= {key}
                elif name == "mload" or name == "mstore":
                    size = max(size, self.extent(a[0], 32))
                elif name == "keccak":
                    size = max(size, self.extent(a[0], a[1]))
                    gas += 6*((a[1]+31)//32)
                elif name.startswith("log"):
                    size = max(size, self.extent(a[0], a[1]))
                    gas += 8*a[1]
                elif name in ("calldatacopy", "codecopy", "returndatacopy", "mcopy"):
                    size = max(size, self.extent(a[0], a[2]))
                    gas += 3*((a[2]+31)//32)
                elif name in CALLS:
                    calls += pc not in self.helps
                    if name == "create":
                        size = max(size, self.extent(a[1], a[2]))
                        gas += 2*((a[2]+31)//32)
                    else:
                        warm |= {(False, a[1])}
                        i, n, o, m = a[-4:]
                        size = max(size, self.extent(i, n), self.extent(o, m))
                        if name == "call" and a[2] != 0:
                            gas += 34000
                        elif pc not in self.helps:
                            gas += 2600     # for an account that delegates to the code of another one (EIP-7702)
                    if pc in self.helps:
                        price = self.helps[pc]
                        if price is None:
                            raise Unbounded(f"the library that the call at {pc} asks has no bound")
                        rest = self.visit(pc+1, [self.unknown()]+stack, warm, heads)
                        # The machine holds back the 64th part of what is left, so this much has to be there after the call.
                        rest = replace(rest, gas=max(rest.gas, price//63+1))
                        return rest.after(gas+price, calls, size)
                if gives:
                    result = self.value(name, a)
                    stack.insert(0, result)
            pc += 1

    def extent(self, off, n):
        if n == 0:
            return 0
        if not isinstance(off, int):        # an element of a fixed array
            if not self.top:
                raise Unbounded("memory access at an unknown address")
            return self.top
        if not isinstance(n, int):
            raise Unbounded("memory access of unknown size")
        return off+n

    def value(self, name, a):
        if name == "calldatasize" and self.selector is None:
            return 0
        if name == "iszero" and a == [("calldatasize",)] or name == "lt" and a == [("calldatasize",), 4]:
            return 0
        if name == "calldataload" and a[0] == 0:
            return ("word0",)
        if name == "shr" and a == [224, ("word0",)]:
            return self.selector
        # Memory is not tracked, so equal ranges do not mean equal hashes.
        if name in ("sload", "tload", "gas", "returndatasize", "mload", "keccak", *CALLS):
            return self.unknown()
        if a and all(isinstance(x, int) for x in a) and name not in ("calldataload", "balance", "extcodesize"):
            return arithmetic(name, a)
        return (name, *a) if self.small(a) else self.unknown()

    @staticmethod
    def small(a):
        def count(t, n=0):
            for x in t:
                n = count(x, n+1) if isinstance(x, tuple) else n+1
                if n > 60:
                    return n
            return n
        return count(a) <= 60


def claims(runtime, program, loops, tops, joins=None, functions=None, splits=None, helps=None, holes=()):
    """Bounds per method signature and for all other inputs, with the prices of rounds and of ways that meet."""
    w = Walk(runtime, loops, joins or {}, functions or {}, splits or {}, helps or {}, holes)
    while True:
        before = dict(w.rounds), dict(w.arms)
        found = bounds(w, program, tops)
        if (w.rounds, w.arms) == before:
            return *found, w.rounds, w.arms


def bounds(w, program, tops):
    out = {}
    w.summaries = {}

    def bound(selector, top):
        w.top = top
        try:
            c = w.run(selector)
            return {"max": int(c.gas), "calls": int(c.calls), "paths": w.paths}
        except Unbounded as e:
            return {"max": None, "why": str(e)}
    for m in program.methods:
        out[m.signature] = bound(m.selector, tops.get(m.signature, 0))
    # Any other selector takes the route of a neighbour in the comparison order.
    known = {m.selector for m in program.methods}
    probes = {0, 2**32-1} | {(s+d) % 2**32 for s in known for d in (-1, 1)}
    if program.receive:
        ways = [bound(s, tops.get("receive", 0)) for s in ([None, *sorted(probes-known)] if program.any else [None])]
        out["receive"] = max(ways, key=lambda x: float("inf") if x["max"] is None else x["max"])
    if program.any:
        return out, 0
    idle = max(int(w.run(s).gas) for s in probes-known)
    return out, idle
