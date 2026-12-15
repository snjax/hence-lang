"""Merge two source paths around a strict external read.

A contiguous run of alternative checked operators gets a single decision
and scratch join. A reversed pair in the reply needs only a conditional
SWAP. Kernels, strict reads and all their operands must agree across paths.
The plan is an untrusted hint, independently replayed on the linked image.
"""
from collections import Counter
from dataclasses import dataclass

if __package__:
    from . import checked, fixed, fixed_mixed_queries as mixed, fixed_queries as pure, fixed_updates
else:
    import checked
    import fixed
    import fixed_mixed_queries as mixed
    import fixed_queries as pure
    import fixed_updates

INFERENCE = "FormalEVM.IR.Auto.InferChoiceQueries"


def load(module, methods, indices, storage, kernels):
    expr = pure.selection(module, methods, indices, storage, kernels)
    data = pure.evaluate(module, "infer_choice_queries " + expr, INFERENCE)
    return Queries.parse(data, kernels)


def load_plans(module, name, kernels):
    fixed.validate_names(module, name)
    return Queries.parse(pure.evaluate(module, name, INFERENCE), kernels)


def _operands(step):
    return step[1:] if isinstance(step, tuple) else step.args


@dataclass(frozen=True)
class Scratch:
    """Byte offsets for call results and the bases of two dense scratch arrays."""
    results: tuple[int, ...]
    saved: int
    changed: int

    def layout(self, calls, cached, choices):
        if len(self.results) != len(calls):
            raise ValueError("expected one scratch offset per call")
        slots = {("temp", i): n for i, n in zip(calls, self.results)}
        slots.update((pair, self.saved + 32*i) for i, pair in enumerate(cached))
        slots.update((("temp", t), self.changed + 32*i) for i, t in enumerate(choices))
        # Word-aligned scratch must stay outside the external call window.
        if (len(set(slots.values())) != len(slots) or
                any(type(k) is not int or not 128 <= k < 65536 or k % 32 for k in slots.values())):
            raise ValueError("invalid or overlapping scratch layout")
        return slots


@dataclass(frozen=True)
class Row:
    name: str
    width: int
    flag: int
    off: tuple
    on: tuple
    first_read: int
    choices: tuple[int, ...]
    reverse: int | None

    @classmethod
    def parse(cls, data, kernels):
        width = pure._nat(data["width"], 65536)
        flag = pure._nat(data["flag"], width)
        off, first, end = mixed.path(data["off"], kernels, width)
        on, start, stop = mixed.path(data["on"], kernels, width)
        if (start, stop, len(on)) != (first, end, len(off)):
            raise ValueError("mismatched path lengths or read barriers")
        choices = []
        reverse = None
        for i, (a, b) in enumerate(zip(off, on)):
            if ("arg", flag) in _operands(a) or ("arg", flag) in _operands(b):
                raise ValueError("choice must not be used as an unsigned operand")
            if a == b:
                continue
            if not isinstance(a, tuple) or not isinstance(b, tuple):
                raise ValueError("incompatible calls on the two paths")
            if i < first and a[1:] == b[1:]:
                choices.append(i)
            elif i >= end and reverse is None and a == (b[0], b[2], b[1]):
                reverse = i
            else:
                raise ValueError("incompatible arithmetic on the two paths")
        if not choices or choices[-1] - choices[0] + 1 != len(choices):
            raise ValueError("expected one consecutive group of alternative operations")
        return cls(data["name"], width, flag, off, on, first, tuple(choices), reverse)

    def schedule(self, *, lookup, reject, scratch=None, sites=None, branches=None, helper=None):
        calls = [i for i, step in enumerate(self.off) if not isinstance(step, tuple)]
        if sites is None:
            sites = [f"{self.name}Return{i}" for i in calls]
        if branches is None:
            branches = [self.name + s for s in ("True", "Merge", "Order")]
        if len(sites) != len(calls) or len(branches) != 3 or len(set([*sites, *branches])) != len(sites) + 3:
            raise ValueError("expected distinct call and branch labels")
        fixed.validate_names(*sites, *branches, reject)
        yes, join, order = branches
        labels = dict(zip(calls, sites))
        # Cache repeated storage values only on the pure side of the first
        # external call. Do not reorder SLOADs across an external boundary.
        counts = Counter(pair for step in self.off[:self.first_read]
                         for pair in _operands(step) if pair[0] == "slot")
        cached = [pair for pair in counts if counts[pair] > 1]
        if scratch is None:
            saved = 128 + 32 * len(calls)
            scratch = Scratch(tuple(range(128, saved, 32)), saved, saved + 32 * len(cached))
        slots = scratch.layout(calls, cached, self.choices)
        flag = fixed_updates.source_word(("arg", self.flag))
        guard = f"@{reject} JUMPI"
        done = set()
        code = []
        saved_all = False

        def resolve(pair, _depth=0):
            nonlocal saved_all
            kind, i = pair
            if kind == "slot" and pair in slots and self.first_read not in done:
                if not saved_all:
                    # Save in source order even when the stack kernel
                    # consumes its arguments in reverse.
                    for word in cached:
                        code.append(f"{fixed_updates.source_word(word)} {slots[word]} STORE")
                    saved_all = True
                return f"{slots[pair]} MLOAD"
            if kind != "temp":
                return fixed_updates.source_word(pair)
            if pair in slots:
                if i not in done:
                    raise ValueError("forward scratch reference")
                return f"{slots[pair]} MLOAD"
            if i in done:
                raise ValueError("shared calculation needs a scratch word")
            done.add(i)
            return calc(i, self.on[i])

        def calc(i, step):
            if i == self.reverse:
                op, x, y = step
                args = f"{resolve(y)} {resolve(x)} {flag} @{order} JUMPI SWAP1 {order}: DEST"
                return f"{args} {checked.GUARDS[op.upper() + '!']} {guard}"
            before = i < self.first_read
            return next(fixed_updates.requirements([step], guard, resolve=resolve,
                        scale=False, flip_mul=before, positive=set() if before else None))

        for i in sorted([*calls, self.choices[0]]):
            if i == self.first_read and len(done) != i:
                raise ValueError("partial computation would cross a read")
            if i in labels:
                jump = mixed.invoke(self.on[i], labels[i], lookup, helper, resolve)
                code.append(f"{jump} {slots['temp', i]} STORE")
                done.add(i)
                continue
            # Each alternative may use earlier merged words. Its two
            # continuations have the same memory layout and stack depth.
            for j in self.choices:
                for pair in _operands(self.off[j]):
                    if pair[0] == "temp" and pair not in slots:
                        raise ValueError("branch input needs a scratch word")
                    if pair[0] == "slot":
                        resolve(pair)
            code.append(f"{flag} @{yes} JUMPI")
            for path in (self.off, self.on):
                for j in self.choices:
                    code.append(f"{calc(j, path[j])} {slots['temp', j]} STORE")
                    done.add(j)
                if path is self.off:
                    code.append(f"@{join} JUMP {yes}: DEST")
            code.append(f"{join}: DEST")
        code.append(resolve(("temp", len(self.on) - 1)))
        if len(done) != len(self.on):
            raise ValueError("unused checked operation")
        return f"2 {flag} LT ISZERO {guard}", " ".join(code)


@dataclass(frozen=True)
class Queries:
    rows: tuple[Row, ...]

    @classmethod
    def parse(cls, data, kernels):
        rows = tuple(Row.parse(row, kernels) for row in data)
        if not rows or len({r.name for r in rows}) != len(rows):
            raise ValueError("expected distinct choice queries")
        return cls(rows)

    def emit(self, name, arm, emit, *, reply="reply", reject="reject", **options):
        row = next((r for r in self.rows if r.name == name), None)
        if row is None:
            raise ValueError(f"unbound choice query {name}")
        guard, body = row.schedule(reject=reject, **options)
        arm(name, guard)
        emit(f"{body} @{reply} JUMP")
