"""Stack scheduling for one block: a beam search over instruction orders.

Moves are priced as gas plus a weight per byte. Values recomputable from the
environment ("leaves") may be loaded again instead of being kept.
"""
from dataclasses import dataclass
from functools import lru_cache
from heapq import heappop, heappush

from . import fixed
from .cfg import FAIL, IMPURE, RET, SWAPPED
from .evm import OPS, constant

DEAD, OTHER = -1, -2
DEEP = 16


class Spill(Exception):
    def __init__(self, stack):
        self.stack = stack


@lru_cache(maxsize=1 << 18)
def arrange(pattern, goal, keep, loads, weight):
    """Cheapest moves that put `goal` on top. Returns (cost, moves) or None.

    pattern: label index, DEAD or OTHER per stack word, top first.
    keep: whether a copy of the label must remain below the goal.
    loads: price of recomputing the label, or None.
    """
    want = [goal.count(i) + keep[i] for i in range(len(keep))]
    n = len(goal)

    copy = 3+weight
    again = [copy if p is None else min(copy, p) for p in loads]

    def bound(s):
        total = 0
        for i, w in enumerate(want):
            have = s.count(i)
            if have < w:
                total += (w-have)*again[i]
                if not have and loads[i] is not None:
                    total += loads[i]-again[i]
        return total

    if n > 3:
        # Long calls can extend a suffix of the goal at the top of the stack
        # or start again with its last argument. Try labels in index order.
        extend = {}
        for k in range(n, 0, -1):
            prefix = goal[n-k:]
            allowed = {goal[-1]} if k == n else {goal[-1], goal[n-k-1]}
            extend.setdefault(prefix[0], []).append((prefix, sorted(allowed)))
    start = tuple(pattern)
    estimate = bound(start)
    queue, best, tick = [(estimate, 0, 0, start, (), estimate)], {start: 0}, 0
    for _ in range(4000 if n <= 8 else 1000):
        if not queue:
            return None
        _, _, cost, s, path, estimate = heappop(queue)
        if best[s] < cost:
            continue
        if s[:n] == goal and all(s.count(i) >= w for i, w in enumerate(want)):
            return cost, path

        def offer(t, price, move):
            nonlocal tick
            c = cost+price
            if c < best.get(t, 1 << 60):
                best[t] = c
                tick += 1
                # SWAP preserves operand counts. POP only removes DEAD.
                # Adding operands cannot reduce a zero lower bound.
                lower = bound(t) if estimate and len(t) > len(s) else estimate
                heappush(queue, (c+lower, tick, c, t, path+(move,), lower))
        if n > 3:
            todo = (goal[-1],)
            if s:
                for prefix, allowed in extend.get(s[0], ()):
                    if s[:len(prefix)] == prefix:
                        todo = allowed
                        break
        else:
            todo = [i for i, w in enumerate(want) if s.count(i) < w]
        for i in todo:
            if i in s[:DEEP]:
                offer((i,)+s, copy, ("dup", s.index(i)+1))
            if loads[i] is not None:
                offer((i,)+s, loads[i], ("load", i))
        if s and s[0] == DEAD:
            offer(s[1:], 2+weight, ("pop",))
        for d in range(1, min(len(s), DEEP+1)):
            if s[d] != s[0] and (d <= n or s[d] >= 0):
                offer((s[d],)+s[1:d]+(s[0],)+s[d+1:], 3+weight, ("swap", d))
    # Long calls can exhaust the search even when DUP and reload suffice.
    # Build a fresh argument list above the untouched frame before spilling.
    if n > 3 and all(not k or i in start for i, k in enumerate(keep)):
        prices = tuple((i, p) for i, p in enumerate(loads) if p is not None)
        return reshape(start, goal + start, prices, weight)
    return None


@lru_cache(maxsize=1 << 16)
def reshape(source, target, loads, weight):
    """Moves from one exact layout to another. Labels are small integers."""
    s, t = list(source[::-1]), list(target[::-1])
    prices = dict(loads)
    moves, cost = [], 0
    for _ in range(200):
        if s == t:
            return cost, tuple(moves)
        excess = lambda x: s.count(x) > t.count(x)
        missing = [x for x in t if s.count(x) < t.count(x)]
        top = len(s)-1
        wrong = [p for p in range(min(len(s), len(t))) if s[p] != t[p]]
        if s and excess(s[-1]) and not (top < len(t) and t[top] == s[-1] and len(s) <= len(t)):
            s.pop()
            moves.append(("pop",))
            cost += 2+weight
            continue
        home = [p for p in wrong if p != top and t[p] == s[-1] and top-p <= DEEP] if s else []
        if home and not (top < len(t) and t[top] == s[-1]):
            p = home[0]
        elif missing:
            x = next(t[p] for p in range(len(s), len(t)) if t[p] in missing) if any(
                t[p] in missing for p in range(len(s), len(t))) else missing[0]
            at = next((d for d in range(1, len(s)+1) if s[-d] == x), None)
            if at and at <= DEEP and 3+weight <= prices.get(x, 1 << 30):
                moves.append(("dup", at))
                cost += 3+weight
            elif x in prices:
                moves.append(("load", x))
                cost += prices[x]
            else:
                return None
            s.append(x)
            continue
        elif len(s) > len(t):       # an unwanted word is buried
            p = next(p for p in range(len(s)) if excess(s[p]))
        else:
            p = next((p for p in wrong if p != top and s[p] != s[-1]), None)
            if p is None:
                return None
        if top-p > DEEP or p == top:
            return None
        s[p], s[-1] = s[-1], s[p]
        moves.append(("swap", top-p))
        cost += 3+weight
    return None


@dataclass
class Leaf:
    code: bytes
    gas: int
    size: int = None        # of the final code, if other bytes stand for it until then


def leaf(kind, weight):
    match kind:
        case ("arg", i):
            code, gas = constant(4+32*i, weight)
            return Leaf(code + b"\x35", gas+3)
        case ("mem", off):
            code, gas = constant(off, weight)
            return Leaf(code + b"\x51", gas+3)
        case ("hole", k, width):
            return Leaf(fixed.mark("hole", k, width), 3, width+1)
        case ("table", k):
            return Leaf(fixed.mark("table", k), 3, 3)
        case (name,):
            op, _, _, gas = OPS[name]
            return Leaf(bytes([op]), gas)


class Scheduler:
    def __init__(self, graph, weight=1.0, width=48, sparse=False, failures=False):
        self.sparse, self.failures = sparse, failures
        self.g, self.weight, self.width = graph, weight, width
        self.operands = {}
        self.live = graph.liveness()
        self.leaves = {n: leaf(k, weight) for n, k in graph.leaves.items()}

    def price(self, a):
        if isinstance(a, int):
            code, gas = constant(a, self.weight, self.sparse)
        elif a in self.leaves:
            x = self.leaves[a]
            return x.gas + self.weight*(len(x.code) if x.size is None else x.size)
        else:
            return None
        return gas + self.weight*len(code)

    def load(self, a):
        return constant(a, self.weight, self.sparse)[0] if isinstance(a, int) else self.leaves[a].code

    def moves(self, path, labels):
        out = []
        for m in path:
            out.append(bytes([0x7f+m[1]]) if m[0] == "dup" else bytes([0x8f+m[1]]) if m[0] == "swap"
                       else b"\x50" if m[0] == "pop" else self.load(labels[m[1]]))
        return b"".join(out)

    def prepare(self, stack, args, keep, dead):
        """Arrange operands. Returns (cost, code, stack below the operands)."""
        if not args:
            return 0, b"", stack
        # The same instruction is scheduled against many candidate stacks.
        # Cache only the part independent of the stack and the live set.
        if args not in self.operands:
            labels = tuple(dict.fromkeys(args))
            index = {a: i for i, a in enumerate(labels)}
            goal = tuple(index[a] for a in args)
            self.operands[args] = labels, index, goal, tuple(self.price(a) for a in labels)
        labels, index, goal, prices = self.operands[args]
        cut = stack[:DEEP+2]
        pattern = tuple(index[x] if x in index else DEAD if x is None or x in dead else OTHER for x in cut)
        got = arrange(pattern, goal, tuple(a in keep for a in labels), prices, self.weight)
        if got is None:
            return None
        cost, path = got
        s = list(stack)
        for m in path:
            if m[0] == "dup":
                s.insert(0, s[m[1]-1])
            elif m[0] == "swap":
                s[0], s[m[1]] = s[m[1]], s[0]
            elif m[0] == "pop":
                s.pop(0)
            else:
                s.insert(0, labels[m[1]])
        return cost, self.moves(path, labels), tuple(s[len(args):])

    def match(self, stack, target):
        """Exact transition between layouts, for edges into joins and loops."""
        names = list(dict.fromkeys([*stack, *target]))
        index = {a: i for i, a in enumerate(names)}
        loads = tuple((i, p) for a, i in index.items() if a is not None and (p := self.price(a)) is not None)
        got = reshape(tuple(index[a] for a in stack), tuple(index[a] for a in target), loads, self.weight)
        if got is None:
            return None
        return got[0], self.moves(got[1], names)

    def dependencies(self, insts):
        """Bit masks of the instructions that must precede each one."""
        where = {i.out: k for k, i in enumerate(insts) if i.out}
        deps = []
        overlap = lambda a, b: a and b and a[0] < b[1] and b[0] < a[1]
        # A check also needs what its error reports.
        needs = [(*i.args, *(self.live[i.attrs["to"]] if i.op == "guard" and i.attrs["to"] != FAIL else ())) for i in insts]
        cells = [[(k[1], k[1]+32) for a in xs if a in self.leaves and (k := self.g.leaves[a])[0] == "mem"] for xs in needs]
        for k, i in enumerate(insts):
            mask = 0
            for a in needs[k]:
                if a in where:
                    mask |= 1 << where[a]
            for j in range(k):
                p = insts[j]
                if self.ordered(p, i) or overlap(p.write, i.read) or overlap(p.read, i.write) or overlap(p.write, i.write):
                    mask |= 1 << j
                elif any(overlap(p.write, c) for c in cells[k]) or any(overlap(i.write, c) for c in cells[j]):
                    mask |= 1 << j
            deps.append(mask)
        return deps

    @staticmethod
    def ordered(p, i):
        exits = ("return", "revert", "stop", "deploy")
        if i.op in exits or p.op in exits:
            return True
        a, b = p.op in IMPURE, i.op in IMPURE
        if p.op == "guard" and i.op == "guard":
            return p.attrs["to"] != i.attrs["to"]
        if p.op == "guard" and i.attrs.get("loops"):
            return True         # the bounds of a solver rest on the checks before it
        if "guard" in (p.op, i.op):
            return a or b
        if not (a and b):
            return False
        calls = ("call", "staticcall", "create", "perform")
        if p.op in calls or i.op in calls:
            return True
        pair = {p.op, i.op}
        if pair == {"load"} or "returndatasize" in pair:
            return False
        if pair <= {"load", "store"}:
            return p.attrs["family"] == i.attrs["family"]
        return pair == {"log"}

    def schedule(self, block, entry, target):
        """Best instruction sequence. Returns (cost, items, final stack).

        Items are bytes, ("guard", label, stack) and ("mark", inst, stack).
        """
        insts = block.insts
        term = block.term
        if (cold := self.refusal(insts, entry)) is not None:
            return cold
        n = len(insts)
        full = (1 << n) - 1
        deps = self.dependencies(insts)
        after = set()               # values needed once this block is done
        flag = None
        if term[0] == "jump":
            after |= (self.live[term[1]] - set(self.g.blocks[term[1]].params))
            after |= {a for a in term[2] if isinstance(a, str)}
        elif term[0] == "branch":
            flag = term[1]
            after |= self.live[term[2]] | self.live[term[3]]
        elif term[0] == "leave":
            after |= {RET} | {a for a in term[1] if isinstance(a, str)}
        users = {}
        for k, i in enumerate(insts):
            need = {a for a in i.args if isinstance(a, str)}
            if i.op == "guard" and i.attrs["to"] != FAIL:
                need |= self.live[i.attrs["to"]]
            for a in need:
                users[a] = users.get(a, 0) | 1 << k
        if flag is not None and isinstance(flag, str):
            users.setdefault(flag, 0)
        forms = [variants(i) for i in insts]
        # Work toward the next few effects only.
        closure = []
        for k in range(n):
            c, todo = 1 << k, deps[k]
            while todo:
                low = todo & -todo
                todo ^= low
                c |= closure[low.bit_length()-1]
            closure.append(c)
        anchors = [k for k, i in enumerate(insts) if i.op in IMPURE or i.op in
                   ("guard", "return", "revert", "stop", "deploy", "mstore", "mcopy")]

        @lru_cache(maxsize=256)
        def window(done):
            left = [k for k in anchors if not done >> k & 1][:4]
            mask = 0
            for k in left:
                mask |= closure[k]
            return mask if len(left) == 4 else full

        def is_live(x, done):
            return x in after or x == flag or users.get(x, 0) & ~done

        states = {(0, entry): (0.0, None)}
        for _ in range(n):
            nxt = {}
            for (done, stack), (cost, path) in states.items():
                mask = window(done) & ~done
                expired = {x for x in stack if x is not None and not is_live(x, done)}
                while mask:
                    low = mask & -mask
                    mask ^= low
                    k = low.bit_length()-1
                    if deps[k] & ~done:
                        continue
                    i = insts[k]
                    now = done | low
                    keep = {a for a in i.args if isinstance(a, str) and is_live(a, now)}
                    dead = expired
                    if i.op == "guard" and i.attrs["to"] != FAIL:
                        # Everything the failure needs is still on the stack or a leaf.
                        dead = expired - self.live[i.attrs["to"]]
                        # So is its own condition, if the failure reports it.
                        keep |= {a for a in i.args if isinstance(a, str) and a not in self.leaves
                                 and a in self.live[i.attrs["to"]]}
                    soft = keep.intersection(self.leaves)
                    for op, args in forms[k]:
                        for kept in ((keep, keep-soft) if soft else (keep,)):
                            got = self.prepare(stack, args, kept, dead)
                            if got is None:
                                continue
                            price, code, rest = got
                            rest = tuple(None if x is not None and not is_live(x, now)
                                         and not (i.op == "guard" and x in self.live.get(i.attrs["to"], ()))
                                         else x for x in rest)
                            if i.op == "guard":
                                item = ("guard", i.attrs["to"], rest, i)
                                rest = tuple(None if x is not None and not is_live(x, now) else x for x in rest)
                            else:
                                item = ("op", op, i, rest)
                            if i.out:
                                rest = (i.out if is_live(i.out, now) else None,) + rest
                            total = cost+price
                            key = now, rest
                            if key not in nxt or nxt[key][0] > total:
                                nxt[key] = total, (path, code, item)
            if not nxt:
                raise Spill(min(states, key=lambda s: states[s][0])[1])
            if len(nxt) > self.width:
                rank = lambda kv: kv[1][0] + self.burden(kv[0][1])
                nxt = dict(sorted(nxt.items(), key=rank)[:self.width])
            states = nxt
        best = None
        for (done, stack), (cost, path) in states.items():
            end = self.finish(term, flag, stack, after, target)
            if end is None:
                continue
            price, code, final = end
            if best is None or cost+price < best[0]:
                best = cost+price, (path, code, None), final
        if best is None:
            raise Spill(min(states, key=lambda s: states[s][0])[1])
        items, path = [], best[1]
        while path:
            path, code, item = path
            if item:
                items.append(item)
            if code:
                items.append(code)
        return best[0], items[::-1], best[2]

    def refusal(self, insts, entry):
        """The code of a revert with a fixed reason. What differs between reasons comes first and the rest in one order, so that
        they can share it. Such a path fails anyway, so only bytes count."""
        *stores, last = insts or [None]
        if last is None or last.op != "revert" or not stores or not self.failures or any(
                i.op != "mstore" or not all(isinstance(a, int) for a in i.args) for i in stores):
            return None
        short = lambda x: constant(x, 100.0)[0]
        words = {i.args[0]: i.args[1] for i in stores}
        if any(at % 32 for at in words):
            return None  # a reordered store could overwrite part of a neighbour
        off, size = last.args
        late = sorted((at for at in words if at > 32), reverse=True)        # what depends on the reason, the last word first
        far, near = late[:-2], late[-2:]
        code = [short(size), *(short(words[at]) for at in near)]
        code += [short(words[at])+short(at)+b"\x52" for at in far]
        code += [short(at)+b"\x52" for at in near[::-1]]
        code += [short(words[at])+short(at)+b"\x52" if words[at] != at else short(at)+b"\x80\x52" for at in sorted(set(words)-set(late))]
        return 0, [b"".join(code)+short(off), ("op", "revert", last, entry)], entry

    def burden(self, stack):
        return 0.5*stack.count(None) + 4*max(0, len(stack)-12)

    def finish(self, term, flag, stack, after, target):
        if term[0] == "exit":
            return 0, b"", stack
        if term[0] == "leave":
            # Nothing of the frame may stay behind.
            target = (RET, *term[1])
            got = self.match(stack, target)
            return got and (*got, target)
        if term[0] == "branch":
            keep = {flag} & after
            dead = {x for x in stack if x is not None and x not in after and x != flag}
            got = self.prepare(stack, (flag,), keep, dead)
            if got is None or any(a not in self.leaves and a not in got[2] for a in after):
                return None
            price, code, rest = got
            return price, code, tuple(x if x in after else None for x in rest)
        # A jump with parameters.
        block = self.g.blocks[term[1]]
        if target is not None:
            bind = dict(zip(block.params, term[2]))
            exact = tuple(bind.get(x, x) for x in target)
            got = self.match(stack, exact)
            return got and (*got, target)
        layout, exact = self.choose(block, term[2], stack)
        got = self.match(stack, exact)
        return got and (*got, layout)

    def choose(self, block, args, stack):
        """A layout for a join near the current stack: (names inside, words outside)."""
        live = self.live[block.id]
        params = {p: a for p, a in zip(block.params, args)}
        layout, exact, todo = [], [], dict(params)
        for x in stack[::-1]:
            p = next((p for p, a in todo.items() if a == x and x is not None and x not in live), None)
            if p is not None:
                del todo[p]
                layout.append(p)
                exact.append(x)
            elif x is not None and x in live and x not in layout:
                layout.append(x)
                exact.append(x)
        for p, a in todo.items():
            layout.append(p)
            exact.append(a)
        return tuple(layout[::-1]), tuple(exact[::-1])


def variants(i):
    """Equivalent machine forms of one instruction: (opcode name, operands)."""
    a = i.args
    if i.op in ("add", "mul", "and", "or", "xor", "eq") and a[0] != a[1]:
        return (i.op, a), (i.op, a[::-1])
    if i.op in SWAPPED:
        return (i.op, a), (SWAPPED[i.op], a[::-1])
    if i.op == "mulmod" and a[0] != a[1]:
        return (i.op, a), (i.op, (a[1], a[0], a[2]))
    return (i.op, a),
