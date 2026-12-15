"""Untrusted Fixed query schedules with a strict read barrier.

The pure prefix is a forest of checked operations and stack kernels. Keep
all live roots across consecutive word reads, then schedule the arithmetic
reply over those roots and the replies. No partial calculation can cross a
read. The linked bytes still need independent Remote replay.
"""
from dataclasses import dataclass

if __package__:
    from . import checked, fixed, fixed_calls, fixed_queries as pure, fixed_updates
else:
    import checked
    import fixed
    import fixed_calls
    import fixed_queries as pure
    import fixed_updates

INFERENCE = "FormalEVM.IR.Auto.InferMixedQueries"


def load(module, methods, indices, storage, kernels):
    expr = pure.selection(module, methods, indices, storage, kernels)
    data = pure.evaluate(module, "infer_mixed_queries " + expr, INFERENCE)
    return Queries.parse(data, kernels)


def load_plans(module, name, kernels):
    fixed.validate_names(module, name)
    return Queries.parse(pure.evaluate(module, name, INFERENCE), kernels)


def _step(data, kernels, width, i):
    if set(data) == {"call"}:
        return pure.Call.parse(data["call"], kernels, width, temps=i)
    if set(data) == {"read"}:
        slot, tag = data["read"]
        return fixed_calls.Call(slot, tag, (), "word")
    if set(data) == {"calc"}:
        op, x, y = data["calc"]
        if op in fixed_updates.ARITHMETIC:
            return op, pure.operand(x, width, i), pure.operand(y, width, i)
    raise ValueError("unknown mixed query operation")


def path(data, kernels, width):
    steps = tuple(_step(x, kernels, width, i) for i, x in enumerate(data["steps"]))
    reads = [i for i, s in enumerate(steps) if isinstance(s, fixed_calls.Call)]
    if not reads or reads[-1] - reads[0] + 1 != len(reads):
        raise ValueError("expected consecutive strict reads")
    start, stop = reads[0], reads[-1] + 1
    if not any(isinstance(s, pure.Call) for s in steps[:start]):
        raise ValueError("expected a pure kernel before reading")
    if (stop == len(steps) or any(not isinstance(s, tuple) for s in steps[stop:])
            or pure._nat(data["result"]) != len(steps) - 1):
        raise ValueError("expected a checked arithmetic reply")
    return steps, start, stop


def invoke(step, label, lookup, helper, resolve):
    if isinstance(step, fixed_calls.Call):
        target = lookup(step.slot, step.tag)
        fixed.validate_names(target)
        jump = f"@{target} JUMP"
    else:
        shared = helper if helper is not None and helper[1] == step.label else None
        jump = step.jump(helper=shared, resolve=resolve)
    return f"@{label} {jump} {label}: DEST"


@dataclass(frozen=True)
class Row:
    name: str
    inputs: tuple[str, ...]
    steps: tuple
    start: int
    stop: int

    @classmethod
    def parse(cls, data, kernels):
        inputs = tuple(data["inputs"])
        if set(inputs) - {"uint256"}:
            raise ValueError("expected unsigned query arguments")
        return cls(data["name"], inputs, *path(data, kernels, len(inputs)))

    def _reply(self, reject):
        # Every read is performed, including before a failing arithmetic
        # result. Reject dead partial calculations rather than deleting them.
        tail = self.steps[self.stop:]
        leaves = dict.fromkeys(pair for _, x, y in tail for pair in (x, y))
        held = sorted(pair for pair in leaves if pair[0] == "temp" and pair[1] < self.stop)
        if not all(("temp", i) in held for i in range(self.start, self.stop)):
            raise ValueError("unused external result")
        held.extend(pair for pair in leaves if pair[0] not in ("temp", "lit"))
        stack = list(reversed(held))
        used = set()

        def tree(pair):
            kind, i = pair
            if kind == "lit":
                return pair
            if kind != "temp" or i < self.stop:
                return "arg", stack.index(pair)
            if i in used:
                raise ValueError("expected a tree of checked reply operations")
            used.add(i)
            op, x, y = self.steps[i]
            return op, tree(x), tree(y)

        expr = tree(("temp", len(self.steps) - 1))
        if len(used) != len(tail):
            raise ValueError("unused checked reply operation")
        block = checked.compile_ast(len(held), expr)
        return held, block.body(reject)

    def schedule(self, lookup, sites, helper, reject):
        calls = [i for i, step in enumerate(self.steps) if isinstance(step, (pure.Call, fixed_calls.Call))]
        if sites is None:
            sites = [f"{self.name}Return{i}" for i in calls]
        if len(sites) != len(calls) or len(set(sites)) != len(sites):
            raise ValueError("expected a fresh return site for every call")
        fixed.validate_names(*sites, reject)
        labels = dict(zip(calls, sites))
        used = set()

        def resolve(pair, _depth=0):
            kind, i = pair
            if kind != "temp":
                return fixed_updates.source_word(pair)
            if i in used:
                raise ValueError("pure prefix needs a shared temporary")
            used.add(i)
            step = self.steps[i]
            if isinstance(step, tuple):
                return next(fixed_updates.requirements([step], f"@{reject} JUMPI",
                            resolve=resolve, scale=False, positive=set()))
            return invoke(step, labels[i], lookup, helper, resolve)

        held, reply = self._reply(reject)
        words = [resolve(pair) for pair in held]
        if len(used) != self.stop:
            raise ValueError("unused partial computation before read")
        return " ".join([*words, reply])


@dataclass(frozen=True)
class Queries:
    rows: tuple[Row, ...]

    @classmethod
    def parse(cls, data, kernels):
        rows = tuple(Row.parse(row, kernels) for row in data)
        if not rows or len({r.name for r in rows}) != len(rows):
            raise ValueError("expected distinct mixed query methods")
        return cls(rows)

    def emit(self, name, arm, emit, *, lookup, sites=None, helper=None, reply="reply", reject="reject"):
        """lookup(slot, tag) binds a separate strict read helper to its stack entry."""
        row = next((r for r in self.rows if r.name == name), None)
        if row is None:
            raise ValueError(f"unbound mixed query {name}")
        body = row.schedule(lookup, sites, helper, reject)
        arm(name)
        emit(f"{body} @{reply} JUMP")
