"""Schedule checked setup expressions and link the best candidate with its iteration.

The IR checks the resulting bytes and stack layout against the source. Search
uses successful updates as a gas heuristic, not a trusted optimality claim.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import permutations
from .checked import Graph, Iteration, Block, _cost, _op, _width, checked, compile_loop, fold_constants


def _costs(seq):
    return tuple(map(sum, zip((0, 0), *map(_cost, seq))))


@dataclass(frozen=True)
class Prepared:
    arity: int
    layout: tuple
    setup: tuple
    loop: Iteration

    @property
    def steps(self):
        return dict(layout=self.layout, setup=self.setup, update=self.loop.steps)

    def plan_lean(self):
        return f"⟨{list(self.layout)}, {Block(self.arity, self.setup).plan_lean()}, {self.loop.plan_lean()}⟩"

    def emit(self, image, *, label="checked", reject="reject"):
        """[arg0,...,argN,ret,...] -> [last,...] or jump to reject."""
        setup = checked(" ".join(map(_op, self.setup)), reject)
        image.emit(f"{label}: DEST {setup}")
        self.loop.emit(image, label=label+".begin", reject=reject)

    def score(self, iterations):
        """Varying costs in the standalone runtime. Constants common to all
        candidates are excluded. The cleanup pops and back-edge width vary."""
        gas, size = _costs(self.setup)
        update, body = _costs(self.loop.steps)
        entry = 37 + 4*self.arity + 1 + size + 4
        return (gas + iterations*update + 2*self.loop.arity,
                size + body + self.loop.arity + _width(entry))


def _wire(graph, stack, target):
    """Consume dead inputs, materialize duplicates, then permute into place."""
    stack, ops = list(stack), []
    wanted, have = Counter(target), Counter(stack)

    def swap(i):
        if i > 16:
            raise OverflowError
        if i:
            ops.append(("swap", i))
            stack[0], stack[i] = stack[i], stack[0]

    for i in (have - wanted).elements():
        swap(stack.index(i))
        stack.pop(0)
        ops.append(("pop",))
    for i in (wanted - have).elements():
        if i in stack[:16]:
            ops.append(("dup", stack.index(i)+1))
        elif graph.nodes[i][0] == "lit":
            ops.append(graph.steps[i])
        else:
            raise OverflowError
        stack.insert(0, i)
    for j in reversed(range(1, len(target))):
        i = target[j]
        if stack[j] != i:
            swap(stack.index(i))
            swap(j)
    assert tuple(stack) == target
    return tuple(ops)


def _preloads(graph):
    uses = Counter(x for node in graph.nodes if len(node) == 3 for x in node[1:])
    shared = tuple(i for i in graph.literals if uses[i] > 1)
    if shared:
        yield shared
        if len(shared) > 1:
            for i in shared[:4]:
                yield (i,)


def _prefixes(graph, optimize, extra):
    """Propose both simple tree walks and schedules sharing common subterms."""
    seed = graph.root
    split = len(graph.roots) - extra
    fixed, retained = graph.roots[1:split], graph.roots[split:]
    unique = tuple(dict.fromkeys(fixed)) if optimize else tuple(fixed)
    if len(unique) > 15 or 1 + len(unique) + extra > 17:
        raise ValueError("too many immutable solver parameters")
    order = {node: i for i, node in reversed(list(enumerate(fixed)))}
    found = {}

    def collect(stack, seq):
        if not optimize:
            layouts = [unique]
        elif len(unique) <= 4:
            layouts = permutations(unique)
        else:
            natural = tuple(dict.fromkeys([x for x in stack if x in order] + list(unique)))
            layouts = [unique, natural, natural[::-1]]
        for layout in layouts:
            try:
                setup = seq + _wire(graph, stack, (seed,) + layout + retained)
            except OverflowError:
                continue
            indices = tuple(order[x] for x in layout) if optimize else tuple(range(len(fixed)))
            found.setdefault(indices, set()).add(setup)

    try:
        graph.tree(optimize, collect=collect)
    except OverflowError:
        pass
    if optimize:
        graph.dag(collect=collect)
        for preload in _preloads(graph):
            graph.dag(collect=collect, preload=preload)
    if not found and optimize:
        graph.dag(collect=collect, compact=True)
    if not found and optimize:
        # Start from the last expression when early results stay live across
        # the loop. Releasing inputs first keeps them reachable by DUP16.
        graph.dag(collect=collect, compact="release")
    return found


def _rename(term, order):
    op, x, *y = term
    if op == "arg":
        return op, order[x]
    if op == "lit":
        return op, x
    return op, _rename(x, order), _rename(y[0], order)


def _updates(arity, ast, limit, epsilon, optimize, budget):
    """Search the loop body independently for each proposed layout."""
    loop = compile_loop(arity, ast, limit, epsilon=epsilon, optimize=optimize, budget=budget)
    yield loop
    if optimize:
        # A second pass considers keeping large constants on the stack.
        shifted = _rename(ast, [0] + list(range(2, arity+1)))
        g = Graph(arity+1, shifted, keep=True)
        for preload in _preloads(g):
            steps = g.dag(preload=preload)
            if steps:
                yield Iteration(arity, steps, limit, epsilon)


def batch_graph(arity, seed, fixed, retained, optimize):
    """Reduce setup and result expressions without changing the loop's ABI.

    Wiring.covers deduplicates syntactically equal fixed arguments. If a
    reduction would merge two distinct formal arguments, retain the original
    setup until the layout checker also supports semantic aliasing.
    """
    original = Graph(arity, seed, outputs=[*fixed, *retained])
    if not optimize:
        return original
    terms = [seed, *fixed, *retained]
    folded = [fold_constants(e) for e in terms]
    if all(x is y for x, y in zip(terms, folded, strict=True)):
        return original
    candidate = Graph(arity, folded[0], outputs=folded[1:])
    stop = 1 + len(fixed)
    if len(set(candidate.roots[1:stop])) < len(set(original.roots[1:stop])):
        return original
    return candidate


def compile_prepared(arity, seed, fixed, ast, limit, *, epsilon=1, objective="gas",
                     iterations=None, optimize=True, budget=12000, retained=()):
    """Take nested tuples or JSON arrays. Seed and fixed use ABI indices.
    The body reads arg0 = evolving value and arg1..N = immutable fixed.
    Optional retained expressions sit beneath loop inputs in the given order.
    The first must be the inner return PC when linking a continuation.
    """
    if objective not in ("gas", "size"):
        raise ValueError("expected gas or size objective")
    if type(arity) is not int or not 1 <= arity <= 16:
        raise ValueError("expected between 1 and 16 arguments")
    if type(budget) is not int or budget < 0:
        raise ValueError("expected nonnegative search budget")
    if iterations is None:
        iterations = limit
    if type(iterations) is not int or not 1 <= iterations <= limit:
        raise ValueError("expected a positive iteration count within the source limit")
    Graph(1+len(fixed), ast)
    graph = batch_graph(arity, seed, fixed, retained, optimize)
    prefixes = _prefixes(graph, optimize, len(retained))

    def score(p):
        cost = p.score(iterations)
        return (cost if objective == "gas" else cost[::-1], p.layout, p.setup, p.loop.steps)

    best = None
    for layout, setups in prefixes.items():
        physical = [graph.roots[i+1] for i in layout]
        order = [0] + [physical.index(i)+1 for i in graph.roots[1:1+len(fixed)]]
        expr = _rename(ast, order)
        try:
            loops = list(_updates(1+len(layout), expr, limit, epsilon, optimize, budget//len(prefixes)))
        except ValueError as error:
            if "no schedule found" not in str(error):
                raise
            continue
        for loop in loops:
            for setup in setups:
                p = Prepared(arity, layout, setup, loop)
                if best is None or score(p) < score(best):
                    best = p
    if best is None:
        raise ValueError("no setup and loop schedule found within stack and search bounds")
    return best
