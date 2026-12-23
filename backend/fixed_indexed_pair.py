"""Untrusted lowering for two endpoints sharing an indexed computation.

Specialize the source at every valid index. Merge only equal-length, equal-
operator traces. The host supplies strict read and kernel bindings, acquires
the action guard and emits the continuation after the shared pair returns.
Both complete paths still require independent replay over the linked bytes.
"""
from dataclasses import dataclass

if __package__:
    from . import checked, fixed, fixed_calls, fixed_mixed_queries as mixed, fixed_queries as pure, fixed_updates
else:
    import checked
    import fixed
    import fixed_calls
    import fixed_mixed_queries as mixed
    import fixed_queries as pure
    import fixed_updates

INFERENCE = "Hence.IR.Auto.InferIndexedPair"


def load(module, methods, indices, storage, kernels):
    expr = pure.selection(module, methods, indices, storage, kernels)
    data = pure.evaluate(module, "infer_indexed_pair " + expr, INFERENCE)
    return Plan.parse(data, kernels)


def load_plan(module, name, kernels):
    fixed.validate_names(module, name)
    return Plan.parse(pure.evaluate(module, name, INFERENCE), kernels)


def _args(op):
    return op[1:] if isinstance(op, tuple) else op.args


def _head(op):
    if isinstance(op, pure.Call):
        return op.label, len(op.args)
    if isinstance(op, fixed_calls.Call):
        return op
    return op[0]


@dataclass(frozen=True)
class Scratch:
    """Optional byte-offset placement for integration into a larger layout."""
    scalars: tuple[int, ...]
    vector: int
    outputs: tuple[int, int]


def _layout(rows, outputs, scratch):
    # Inline only a single use in the immediately following instruction.
    # Thus no partial operation can cross a read or a scratch write.
    uses = [set() for _ in rows]
    cached = set(outputs)
    vectors = []
    for i, row in enumerate(rows):
        if isinstance(row[0], fixed_calls.Call):
            cached.add(i)
        for op in row:
            args = _args(op)
            for pair in args:
                kind, j = pair
                if kind == "temp":
                    uses[j].add(i)
                    if args.count(pair) > 1:
                        cached.add(j)
        for column in zip(*map(_args, row)):
            if (len(row) > 1 and all(k == "temp" for k, _ in column)
                    and len(set(column)) == len(row)):
                vector = tuple(n for _, n in column)
                if vector not in vectors:
                    vectors.append(vector)
                    cached.update(vector)
    for j in outputs:
        uses[j].add(len(rows))
    for i, readers in enumerate(uses):
        if not readers:
            raise ValueError("unused partial calculation")
        if readers != {i+1}:
            cached.add(i)
    scalars = sorted(cached.difference(outputs, *vectors))
    if scratch is None:
        end = 128 + 32*len(scalars)
        scratch = Scratch(tuple(range(128, end, 32)), end+64, (end, end+32))
    if len(scalars) != len(scratch.scalars) or len(scratch.outputs) != 2:
        raise ValueError("unexpected scratch size")
    slots = dict(zip(scalars, scratch.scalars))
    slots.update(zip(outputs, scratch.outputs))
    for vector in vectors:
        for lane, j in enumerate(vector):
            offset = scratch.vector + 32*lane
            if slots.setdefault(j, offset) != offset:
                raise ValueError("inconsistent vector layout")
    # Reuse lanes only after their last load (including in-place updates).
    live = {}
    for i, off in sorted(slots.items()):
        if type(off) is not int or not 128 <= off < 65536 or off % 32 or live.get(off, 0) > i:
            raise ValueError("invalid or overlapping scratch")
        live[off] = max(uses[i])
    return slots


def _retain(lines, text, previous):
    """Keep a just-stored word when the next expression reloads it first or second."""
    words = text.split()
    load = [str(previous), "MLOAD"]
    if words[:2] == load:
        tail = words[2:]
    elif words[1:2] == ["MLOAD"] and words[2:4] == load:
        tail = [*words[:2], "SWAP1", *words[4:]]
    else:
        return text
    lines[-1] = " ".join([*lines[-1].split()[:-2], "DUP1", str(previous), "STORE"])
    return " ".join(tail)


@dataclass(frozen=True)
class Plan:
    query: str
    action: str
    inputs: tuple[str, ...]
    extra: int
    disabled: int | None
    index: int
    project: int
    rows: tuple
    outputs: tuple[int, int]

    @classmethod
    def parse(cls, data, kernels):
        inputs = tuple(data["inputs"])
        index = pure._nat(data["indexArg"], len(inputs))
        if (set(inputs) - {"int128", "uint256"} or inputs.count("int128") != 1
                or inputs[index] != "int128"):
            raise ValueError("expected one signed index")
        paths = data["paths"]
        if not 1 <= len(paths) <= 32:
            raise ValueError("invalid index bound")
        count = len(paths[0]["steps"])
        outputs = tuple(pure._nat(i, count) for i in paths[0]["outputs"])
        if len(set(outputs)) != 2 or len(outputs) != 2:
            raise ValueError("expected two distinct outputs")
        if any(len(p["steps"]) != count or tuple(p["outputs"]) != outputs for p in paths):
            raise ValueError("incompatible indexed paths")
        rows = tuple(tuple(mixed._step(p["steps"][i], kernels, len(inputs), i) for p in paths)
                     for i in range(count))
        for row in rows:
            if any(_head(step) != _head(row[0]) for step in row):
                raise ValueError("incompatible indexed operations")
        query, action = data["queryName"], data["actionName"]
        fixed.validate_names(query, action)
        if query == action:
            raise ValueError("expected two distinct methods")
        disabled = data["disabled"]
        if disabled is not None:
            pure._nat(disabled)
        return cls(query, action, inputs, pure._nat(data["extra"]), disabled, index,
                   pure._nat(data["project"], 2), rows, outputs)

    def schedule(self, *, lookup, sites=None, helper=None, scratch=None, branches=None, reject="reject"):
        slots = _layout(self.rows, self.outputs, scratch)
        calls = [i for i, row in enumerate(self.rows) if not isinstance(row[0], tuple)]
        if sites is None:
            sites = [f"{self.query}Return{i}" for i in calls]
        if len(sites) != len(calls) or len(set(sites)) != len(calls):
            raise ValueError("expected one fresh return site per call")
        labels = dict(zip(calls, sites))
        take, join = branches or (self.query+"Take", self.query+"Join")
        fixed.validate_names(*sites, take, join, reject)
        key = fixed_updates.source_word(("arg", self.index))
        lines, done = [], []
        previous = None
        branches_used = 0

        def leaf(pair):
            kind, j = pair
            if kind != "temp":
                return fixed_updates.source_word(pair)
            if j not in slots or j >= len(done):
                raise ValueError("uncached branch operand")
            return f"{slots[j]} MLOAD"

        def operand(column):
            if len(set(column)) == 1:
                kind, j = column[0]
                return calc(j) if kind == "temp" and j not in slots else leaf(column[0])
            if all(k == "lit" for k, _ in column) and len(set(column[1:])) == 1:
                zero, rest = column[0][1], column[1][1]
                if rest > zero:
                    return f"{key} ISZERO ISZERO {rest-zero} MUL {zero} ADD"
            if all(k == "temp" for k, _ in column):
                offsets = [slots.get(j) for _, j in column]
                if offsets[0] is not None and all(v == offsets[0]+32*i for i, v in enumerate(offsets)):
                    return f"{key} 5 SHL {offsets[0]} ADD MLOAD"
            raise ValueError("unsupported indexed word")

        def invoke(i, row):
            if all(step == row[0] for step in row):
                return mixed.invoke(row[0], labels[i], lookup, helper, leaf)
            # Omit one of three inputs, preserving the order of the other
            # two for kernels with noncommutative rounding.
            if len(row) != 3 or len(row[0].args) < 2:
                raise ValueError("unsupported indexed kernel")
            b, c, *tail = row[0].args
            a = row[1].args[0]
            if row[1].args != (a, c, *tail) or row[2].args != (a, b, *tail):
                raise ValueError("inconsistent kernel argument order")
            site, target = labels[i], row[0].label
            prefix = " ".join(map(leaf, reversed(tail)))
            return (f"@{site} {prefix} 2 {key} EQ @{site}01 JUMPI "
                    f"{leaf(c)} {key} ISZERO @{site}12 JUMPI {leaf(a)} @{target} JUMP "
                    f"{site}01: DEST {leaf(b)} {leaf(a)} @{target} JUMP "
                    f"{site}12: DEST {leaf(b)} @{target} JUMP {site}: DEST")

        def arithmetic(i, row):
            nonlocal branches_used
            op = row[0][0]
            left, right = zip(*map(_args, row))
            if op == "sub" and len(set(left)) > 1 and len(set(right)) > 1:
                # Move the one common operand across SUB on a selected lane.
                for lane, x in enumerate(left):
                    if (x != ("temp", i-1) or i-1 in slots or
                            any(y != x for j, y in enumerate(right) if j != lane)):
                        continue
                    rest = set(left[:lane]+left[lane+1:])
                    if len(rest) == 1:
                        yes, end = f"{take}{branches_used}", f"{join}{branches_used}"
                        branches_used += 1
                        return (f"{calc(i-1)} {key} {lane} EQ @{yes} JUMPI {leaf(rest.pop())} "
                                f"@{end} JUMP {yes}: DEST {leaf(right[lane])} SWAP1 {end}: DEST SUB!")
            start = len(done)
            a = operand(left)
            kernel = any(k in labels for k in range(start, len(done)))
            b = operand(right)
            if op in ("mul", "add"):
                # Keep the checked product live and push a constant offset last.
                if (b == f"{previous} MLOAD" or
                        op == "add" and all(k == "lit" for k, _ in left) and all(k == "temp" for k, _ in right)):
                    a, b = b, a
                return f"{a} {b} {op.upper()}!"
            args = f"{a} {b} SWAP1" if kernel else f"{b} {a}"
            guard = "" if op == "div" and all(k == "lit" and n > 0 for k, n in right) else "!"
            return f"{args} {op.upper()}{guard}"

        def calc(i):
            row = self.rows[i]
            text = invoke(i, row) if i in labels else arithmetic(i, row)
            if i != len(done):
                raise ValueError("partial operations would be dropped or reordered")
            done.append(i)
            return text

        for i, off in sorted(slots.items()):
            expr = _retain(lines, calc(i), previous)
            lines.append(f"{expr} {off} STORE")
            previous = off
        if len(done) != len(self.rows):
            raise ValueError("unused partial computation")
        return checked.checked(" ".join(lines), reject), tuple(slots[i] for i in self.outputs)

    def emit(self, arm, emit, continuation, *, entry=None, returns=None, reply="reply", reject="reject",
             **options):
        entry = entry or self.query+"Pair"
        read, write = returns or (self.query+"Read", self.action+"Write")
        fixed.validate_names(entry, read, write, reply, reject)
        body, offsets = self.schedule(reject=reject, **options)
        key = fixed_updates.source_word(("arg", self.index))
        check = f"{len(self.rows[0])} {key} LT ISZERO @{reject} JUMPI"
        arm(self.query)
        emit(f"{check} @{read} @{entry} JUMP {read}: DEST {offsets[self.project]} MLOAD @{reply} JUMP")
        arm(self.action)
        if self.disabled is not None:
            emit(f"{self.disabled} SLOAD @{reject} JUMPI")
        emit(f"{check} @{write} @{entry} JUMP {write}: DEST")
        continuation(offsets)
        emit(f"{entry}: DEST {body} JUMP")
