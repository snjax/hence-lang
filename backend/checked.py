"""Untrusted schedule search for the strict arithmetic profile.

Only proposed schedules and bytes are sent to IR.Checked.check. Importing
this module needs no project files, EVM installation or specific assembler.
"""
from dataclasses import dataclass
from functools import lru_cache
from heapq import heappush, heappop


GUARDS = {
    "PICK": "ISZERO SWAP1 DUP3 XOR MUL XOR",
    "ADD!": "DUP2 ADD SWAP1 DUP2 LT",
    "SUB!": "DUP1 SWAP2 SWAP1 SUB DUP1 SWAP2 LT",
    "MUL!": "DUP2 DUP2 MUL SWAP2 DUP2 DUP4 DIV EQ SWAP1 ISZERO OR ISZERO",
    "DIV!": "DUP2 SWAP1 DIV SWAP1 ISZERO",
}

def checked(ops, reject):
    return " ".join(f"{GUARDS[op]} @{reject} JUMPI" if op.endswith("!") else GUARDS.get(op, op)
                    for op in ops.split())


def rounded_product(bias):
    """Checked numerator for a following division by a positive literal."""
    return f"MUL! {bias} ADD!" if bias else "MUL!"


def _width(n):
    return (n.bit_length() + 7) // 8


def _step(op, rev=False):
    if op in ("eq", "lt") and not rev:
        return ("test", op)
    return ("calc", op, rev)


def _cost(step):
    kind, *args = step
    if kind == "const":
        return (3 if args[0] else 2, 1 + _width(args[0]))
    if kind == "calc":
        # Score the successful path with a nonzero, one-byte rejection label.
        name = args[0]
        gas = dict(add=15, sub=21, mul=40, div=17)[name]
        return gas + 13, len(GUARDS[name.upper()+"!"].split()) + 3
    return dict(pop=2, test=3, quotient=5, swap=3, dup=3)[kind], 1


def _op(step):
    match step:
        case ("const", n): return str(n)
        case ("calc", op, _): return op.upper() + "!"
        case ("quotient",): return "DIV"
        case ("test", op): return op.upper()
        case ("pop",): return "POP"
        case (kind, k): return kind.upper() + str(k)
        case _: raise ValueError(step)


def _hint(step):
    match step:
        case ("const", n): return f".const {_width(n)} {n}"
        case ("calc", op, rev): return f".calc .{op} {str(rev).lower()}"
        case ("test", op): return f".test .{op}"
        case _: return "." + " ".join(map(str, step))


@dataclass(frozen=True)
class Block:
    arity: int
    steps: tuple

    def plan_lean(self):
        return "[" + ",".join(map(_hint, self.steps)) + "]"

    def body(self, reject="reject"):
        """Inline [arg0, ..., argN, ...] → [result, ...] with explicit rejection."""
        return checked(" ".join(map(_op, self.steps)), reject)

    def emit(self, image, *, label="checked", reject="reject"):
        """Entry [arg0, ..., argN, returnPc, ...] returns [result, ...]."""
        image.emit(f"{label}: DEST {self.body(reject)} SWAP1 JUMP")

    def score(self):
        """(gas, bytes) for success and 0 < reject < 256, including entry and jump."""
        costs = list(map(_cost, self.steps))
        return 12 + sum(g for g, _ in costs), 3 + sum(n for _, n in costs)


# (w - v + [w < v]) mod 2^256 == [w > v] iff the difference is at most one.
ADJACENT = "DUP2 DUP2 GT DUP3 DUP3 LT DUP4 DUP4 SUB ADD EQ"
COUNTDOWN = "SWAP2 POP SWAP1 SWAP2 1 SWAP1 SUB SWAP2 DUP3 ISZERO OR ISZERO"
ADVANCE = ADJACENT + " " + COUNTDOWN


def advance(epsilon):
    if epsilon == 1:
        return ADVANCE
    # For d = w-v modulo 2^256, t = d * [w < v], |w-v| = d-t-t modulo 2^256.
    compare = ("DUP2 DUP2 EQ" if not epsilon else
               f"DUP2 DUP2 SUB DUP3 DUP3 LT DUP2 MUL DUP1 SWAP2 SUB SUB {epsilon} LT ISZERO")
    return compare + " " + COUNTDOWN


@dataclass(frozen=True)
class Iteration:
    """Loop block with an internal countdown, also usable in larger contracts."""
    arity: int
    steps: tuple
    limit: int
    epsilon: int = 1

    def plan_lean(self):
        return "[" + ",".join(map(_hint, self.steps)) + "]"

    def emit(self, image, *, label="checked", reject="reject"):
        """[seed, fixed..., returnPc, ...] returns [last, ...] at returnPc."""
        image.emit(f"{label}: DEST {self.limit} SWAP1")
        self.emit_loop(image, label=label+".loop", reject=reject)

    def emit_loop(self, image, *, label, reject):
        """With a separately verified prefix which already installed the countdown."""
        ops = checked(" ".join(map(_op, self.steps)), reject)
        image.emit(f"{label}: DEST {ops}")
        image.emit(f"{advance(self.epsilon)} @{label} JUMPI SWAP{self.arity}")
        image.emit("POP " * self.arity + "SWAP1 JUMP")


def prepare(stack, x, y, live, materialize):
    """Arrange x,y at the top without consuming their live copies.

    Words and the remaining stack are top first. The caller supplies
    materialization instructions for operands that are absent.
    """
    ops, words = [], list(stack)

    def swap(k):
        if not k:
            return
        if k > 16:
            raise OverflowError
        words[0], words[k] = words[k], words[0]
        ops.append(("swap", k))

    def copy(i):
        if len(words) >= 18:
            raise OverflowError
        if i not in words:
            ops.append(materialize(i))
        else:
            pos = words.index(i) + 1
            if pos > 16:
                raise OverflowError
            ops.append(("dup", pos))
        words.insert(0, i)

    take_x = x in words and x not in live
    take_y = y in words and y not in live and x != y
    if take_y and take_x:
        if words[1] != y:
            swap(words.index(y))
            swap(1)
        swap(words.index(x))
    elif take_x:
        swap(words.index(x))
        copy(y)
        if x != y:
            swap(1)
    else:
        if take_y:
            swap(words.index(y))
        else:
            copy(y)
        copy(x)
    return tuple(ops), tuple(words[2:])


class Graph:
    """Intern strict subexpressions once. Nodes follow their dependencies."""
    def __init__(self, arity, expr, *, keep=False, outputs=()):
        self.keep = keep
        self.args = tuple(range(arity))
        self.nodes = [("arg", i) for i in self.args]
        index = {op: i for i, op in enumerate(self.nodes)}

        def intern(term):
            match term:
                case ("arg", int(n)) if type(n) is int and 0 <= n < arity:
                    return n
                case ("lit", int(n)) if type(n) is int and 0 <= n < 1 << 256:
                    key = ("lit", n)
                case (op, x, y) if op in ("add", "sub", "mul", "div", "eq", "lt"):
                    key = (op, intern(x), intern(y))
                case _:
                    raise ValueError(f"invalid checked expression {term!r}")
            if key not in index:
                index[key] = len(self.nodes)
                self.nodes.append(key)
            return index[key]

        self.root = intern(expr)
        self.roots = (self.root,) + tuple(intern(e) for e in outputs)
        self.rules = {}
        self.literals = []
        self.steps = {}
        for i, (op, *args) in enumerate(self.nodes):
            if op == "arg":
                continue
            if op == "lit":
                self.steps[i] = ("const", args[0])
                self.literals.append(i)
                continue
            x, y = args
            divisor = self.nodes[y]
            const = op == "div" and divisor[0] == "lit" and divisor[1] != 0
            self.steps[i] = ("quotient",) if const else _step(op)
            self.rules.setdefault((x, y), []).append((i, self.steps[i]))
            if x != y and op in ("add", "mul"):
                self.rules.setdefault((y, x), []).append((i, _step(op, True)))

    def tree(self, optimize, *, collect=None):
        # Keep every input live until the result has been computed. A simple
        # reference for small expressions, also a fallback when search times out.
        stack, seq = list(self.args), []

        def visit(i):
            node = self.nodes[i]
            if (node[0] == "arg" or optimize) and i in stack[:16]:
                seq.append(("dup", stack.index(i) + 1))
            elif node[0] == "arg":
                raise OverflowError
            elif node[0] == "lit":
                seq.append(self.steps[i])
            else:
                op, x, y = node
                visit(y)
                visit(x)
                del stack[:2]
                seq.append(self.steps[i] if optimize else _step(op))
            stack.insert(0, i)
            if len(stack) > 18:
                raise OverflowError

        if collect is not None:
            for node in reversed(self.roots):
                visit(node)
            return collect(tuple(stack), tuple(seq))
        visit(self.root)
        if self.keep:
            return tuple(seq)
        seq.append(("swap", len(self.args)))
        seq.extend([("pop",)] * len(self.args))
        return tuple(seq)

    def dag(self, beam=64, *, collect=None, preload=(), compact=False):
        """Schedule each binary node once. Track last use of every operand.

        A bounded beam explores different topological orders and both
        commutative orientations. Each transition brings two operands to
        the top, preserving any that are needed by later nodes.
        """
        todo = tuple(i for i, node in enumerate(self.nodes) if len(node) == 3)
        if not todo and collect is None:
            return None
        used = {j for i in todo for j in self.nodes[i][1:]}
        retain = set(self.args if self.keep else ())
        if collect is not None:
            retain.update(self.roots)
        used.update(retain)
        initial, prefix = list(self.args), []
        for i in self.args:
            if i not in used:
                k = initial.index(i)
                if k:
                    initial[0], initial[k] = initial[k], initial[0]
                    prefix.append(("swap", k))
                del initial[0]
                prefix.append(("pop",))

        # A preloaded literal trades one longer PUSH for several cheap copies.
        for i in preload:
            if len(initial) == 18:
                return None
            initial.insert(0, i)
            prefix.append(self.steps[i])

        def materialize(i):
            if self.nodes[i][0] != "lit":
                raise ValueError("expected live input")
            return self.steps[i]

        def rank(pair):
            (remaining, stack), (gas, _) = pair
            if compact == "release":
                return len(stack), sum(remaining), gas
            if compact:
                # Prefer finishing an early subtree over starting many
                # independent calculations. Every candidate at this depth
                # has the same number of remaining binary operations.
                return gas + 6*len(stack) - sum(remaining)
            return gas

        frontier = {(todo, tuple(initial)): (0, tuple(prefix))}
        while frontier:
            choices = {}
            for (todo, stack), (overhead, seq) in frontier.items():
                if not todo:
                    if collect is None:
                        return seq
                    collect(stack, seq)
                    continue
                for i in todo:
                    op, a, b = self.nodes[i]
                    if any(v not in stack and self.nodes[v][0] != "lit" for v in (a, b)):
                        continue
                    left = tuple(t for t in todo if t != i)
                    live = {v for t in left for v in self.nodes[t][1:]}
                    live.update(retain)
                    operands = [(a, b, self.steps[i])]
                    if op in ("add", "mul") and a != b:
                        operands.append((b, a, _step(op, True)))
                    for x, y, step in operands:
                        try:
                            pre, rest = prepare(stack, x, y, live, materialize)
                        except OverflowError:
                            continue
                        key = left, (i,) + rest
                        cost = overhead + sum(_cost(s)[0] for s in pre)
                        if key not in choices or cost < choices[key][0]:
                            choices[key] = cost, seq + pre + (step,)
            frontier = dict(sorted(choices.items(), key=rank)[:beam])
        return None

    def search(self, budget, ceiling=None):
        """Bounded A* with a gas lower bound over the remaining subexpressions."""
        goal = (self.root,) + (self.args if self.keep else ())
        prices = {i: _cost(op) for i, op in self.steps.items()}
        # Every word still absent from the stack after mandatory operators
        # requires at least a DUP or a literal. PUSH0 is the one exception.
        grow_fee = 2 if ("lit", 0) in self.nodes else 3
        cap = min(18, max(6, len(self.args) + 3))

        @lru_cache(maxsize=20000)
        def pending(present):
            todo, fee, size, delta = set(goal), 0, 0, 0
            operands = set()
            for i in range(len(self.nodes) - 1, -1, -1):
                if i not in todo or i in present:
                    continue
                if i not in self.steps:
                    return None  # impossible to recover a discarded input
                fee += prices[i][0]
                size += prices[i][1]
                if self.nodes[i][0] == "lit":
                    delta += 1
                else:
                    todo.update(self.nodes[i][1:])
                    operands.update(self.nodes[i][1:])
                    delta -= 1
            return fee, delta, todo, size, operands

        def lower_bound(cost, stack, rem):
            fee, delta, _, size, _ = rem
            extra = len(stack) + delta - len(goal)
            price = 2 if extra > 0 else grow_fee
            return cost[0] + fee + price*abs(extra), cost[1] + size + abs(extra)

        def successors(stack, rem):
            _, _, needed, _, operands = rem
            if stack:
                yield ("pop",), stack[1:]
                if stack[0] in needed:
                    for k, node in enumerate(stack[1:17], 1):
                        if node != stack[0]:
                            yield ("swap", k), (node,) + stack[1:k] + stack[:1] + stack[k+1:]
                for i, step in self.rules.get(stack[:2], ()):
                    if i in needed:
                        yield step, (i,) + stack[2:]
            if len(stack) < cap:
                for i in self.literals:
                    if i in needed and i not in stack[:16]:
                        yield self.steps[i], (i,) + stack
                for k, i in enumerate(stack[:16], 1):
                    if (i in operands or i == self.root) and i not in stack[:k-1]:
                        yield ("dup", k), (i,) + stack

        initial = pending(frozenset(self.args))
        if ceiling and lower_bound((0, 0), self.args, initial) >= ceiling:
            return None
        heap = [(0, 0, 0, self.args)]
        previous = {}
        best = {self.args: (0, 0)}
        while heap and budget:
            _, gas, length, stack = heappop(heap)
            if best[stack] != (gas, length):
                continue
            if stack == goal:
                ops = []
                while stack != self.args:
                    stack, op = previous[stack]
                    ops.append(op)
                return tuple(reversed(ops))
            budget -= 1
            for step, target in successors(stack, pending(frozenset(stack))):
                g, size = _cost(step)
                cost = gas + g, length + size
                if target in best and best[target] <= cost:
                    continue
                rem = pending(frozenset(target))
                if rem is None:
                    continue
                bound = lower_bound(cost, target, rem)
                if ceiling and bound >= ceiling:
                    continue
                estimate = bound[0]
                best[target] = cost
                previous[target] = (stack, step)
                heappush(heap, (estimate, *cost, target))
        return None


def fold_constants(expr):
    """Fold successful checked operations only, on a validated AST.

    Return the input object when unchanged so the usual case schedules
    just once. Lean independently recovers every constant from the DSL.
    """
    if len(expr) == 2:
        return expr
    op, left, right = expr
    x, y = fold_constants(left), fold_constants(right)
    if x[0] == y[0] == "lit":
        l, r = x[1], y[1]
        match op:
            case "add": n = l + r
            case "sub": n = l - r
            case "mul": n = l * r
            case "div" if r: n = l // r
            case _: n = None
        if n is not None and 0 <= n < 2**256:
            return ("lit", n)
    return expr if x is left and y is right else (op, x, y)


def compile_ast(arity, expr, *, optimize=True, budget=12000):
    """Compile tuples or JSON arrays ('arg',i), ('lit',n), ('add'|'sub'|'mul'|'div',a,b).

    Search is deterministic but incomplete. Cost minimization is a heuristic,
    never a precondition of the Lean theorem.
    """
    if type(arity) is not int or not 1 <= arity <= 16:
        raise ValueError("checked arity must be between one and sixteen")
    if type(budget) is not int or budget < 0:
        raise ValueError("expected nonnegative search budget")
    graph = Graph(arity, expr)
    if optimize:
        folded = fold_constants(expr)
        if folded is not expr:
            graph = Graph(arity, folded)
    return schedule(arity, graph, optimize, budget)


def schedule(arity, graph, optimize, budget):
    candidates = []
    try:
        candidates.append(Block(arity, graph.tree(optimize)))
    except OverflowError:
        pass
    if optimize:
        plan = graph.dag()
        if plan is not None:
            candidates.append(Block(arity, plan))
        ceiling = None
        if candidates:
            gas, size = min(block.score() for block in candidates)
            ceiling = gas - 12, size - 3  # remove constant entry/return charge
        plan = graph.search(budget, ceiling)
        if plan is not None:
            candidates.append(Block(arity, plan))
    if not candidates:
        raise ValueError("no schedule found within stack and search bounds")
    return min(candidates, key=Block.score)


def compile_loop(arity, expr, limit, *, epsilon=1, order=None, optimize=True, budget=12000):
    """The first argument is the iterate, all remaining inputs stay live."""
    if type(epsilon) is not int or not 0 <= epsilon < 2**256:
        raise ValueError("expected an absolute tolerance in the word range")
    if type(limit) is not int or not 1 <= limit <= 255:
        raise ValueError("expected an iteration limit from 1 to 255")
    if type(arity) is not int or not 1 <= arity <= 16:
        raise ValueError("checked arity must be between one and sixteen")
    if type(budget) is not int or budget < 0:
        raise ValueError("expected nonnegative search budget")

    if order is None:
        order = tuple(range(arity))
    if (not all(type(k) is int for k in order) or sorted(order) != list(range(arity))
            or order[0] != 0):
        raise ValueError("expected a permutation of the fixed arguments")

    def shift(e):
        op, x, *ys = e
        if op == "arg":
            return ("arg", order[x]+1 if x else 0)
        return e if op == "lit" else (op, shift(x), shift(ys[0]))

    Graph(arity, expr)  # validate the original AST before adding a counter
    if optimize:
        expr = fold_constants(expr)
    graph = Graph(arity+1, shift(expr), keep=True)
    body = schedule(arity, graph, optimize, budget)
    return Iteration(arity, body.steps, limit, epsilon)
