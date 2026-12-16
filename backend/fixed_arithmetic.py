"""Inline checked arithmetic in Fixed views. Replay owns all word checks."""
from dataclasses import dataclass, replace
from . import checked, fixed, fixed_queries, fixed_updates


@dataclass(frozen=True)
class Calculation:
    name: str
    inputs: tuple[str, ...]
    selector: int
    operations: str
    reads: tuple[int, ...]
    commute: bool = False
    original: tuple[str, tuple[int, ...]] | None = None
    prior: "Calculation | None" = None

    @classmethod
    def plan(cls, data, catalogue):
        name = data["name"]
        inputs = tuple(data["inputs"])
        selector, width, view = catalogue[name]
        if not view or len(inputs) != width or set(inputs) - {"uint256"}:
            raise ValueError("expected unsigned arithmetic view")
        steps = []
        for i, step in enumerate(data["steps"]):
            if set(step) != {"calc"}:
                raise ValueError("non-local arithmetic step")
            op, x, y = step["calc"]
            if op not in fixed_updates.ARITHMETIC:
                raise ValueError("unrecognized arithmetic operation")
            a, b = (fixed_queries.operand(pair, width, i) for pair in (x, y))
            steps.append((op, a, b))
        result = fixed_queries.operand(("temp", data["result"]), width, len(steps))
        old = _schedule(steps, result, reuse=False)
        shared, final, commute = _share(steps, result)
        new = _schedule(shared, final, reuse=True)
        if old is None and new is None:
            raise ValueError("checked result outside EVM DUP window")
        if new is None or (old and not _improves(old[0], new[0])):
            baseline = cls(name, inputs, selector, *old[:2])
        else:
            operations, reads, flipped = new
            baseline = cls(name, inputs, selector, operations, reads, commute or flipped, old and old[:2])
        cached = _cache(shared, final, baseline.operations)
        if cached is None:
            return baseline
        operations, reads, flipped = cached
        return replace(baseline, operations=operations, reads=reads, commute=commute or flipped,
                       prior=baseline)


def _cost(code):
    gas = size = 0
    for op in code.split():
        if op.isdecimal():
            n = int(op)
            gas += 3 if n else 2
            size += 1 + (n.bit_length() + 7) // 8
        else:
            gas += {"SLOAD": 100, "CALLER": 2, "TIMESTAMP": 2, "POP": 2,
                    "MUL": 5, "DIV": 5, "JUMPI": 10}.get(op, 3)
            size += 2 if op == "@reject" else 1
    return gas, size


def _improves(old, new):
    """Compare straight-line successful paths, leaving cold surcharges out.

    Both paths touch the same set of slots. Label widths cannot increase
    if we only replace a path with fewer or equal bytes and guards.
    """
    if old == new:
        return False
    g, n = _cost(new)
    h, m = _cost(old)
    return g <= h and n <= m and (g < h or n < m)


def _share(steps, result):
    """Keep each partial operation at its first evaluation, in source order."""
    seen, aliases, nodes = {}, {}, []
    commute = False
    for i, (op, a, b) in enumerate(steps):
        a, b = aliases.get(a, a), aliases.get(b, b)
        key = op, a, b
        if op in ("add", "mul") and (op, b, a) in seen:
            key = op, b, a
            commute |= a != b
        if key not in seen:
            seen[key] = ("temp", len(nodes))
            nodes.append(key)
        aliases["temp", i] = seen[key]
    return nodes, aliases[result], commute


def _cache(steps, result, baseline):
    """Explore keeping read-only words live between checked operations.

    Source order and rejection points are fixed. A preload only uses the
    current operation's operands. Discard schedules outside DUP/SWAP reach.
    """
    last = {}
    repeated = False
    for i, (_, a, b) in enumerate(steps):
        for w in (a, b):
            if w[0] in ("slot", "arg") and w in last and last[w] != i:
                repeated = True
            last[w] = i
    if not repeated:
        return None
    last[result] = len(steps)
    _, limit = _cost(baseline)
    # Keep the best path per stack. Bound search independently of the
    # number of fields in the contract. The previous plan is always valid.
    frontier = {(): (0, 0, "", (), False)}
    for i, (op, a, b) in enumerate(steps):
        live = {w for w in (a, b) if last[w] > i}
        orders = [(a, b)]
        if op in ("add", "mul") and a != b:
            orders.append((b, a))
        choices = {}
        for stack, (gas, size, code, reads, flipped) in frontier.items():
            save = [w for w in dict.fromkeys((a, b))
                    if w in live and w not in stack and w[0] in ("slot", "arg")]
            starts = [()] + [(w,) for w in save]
            if len(save) == 2:
                starts.extend([tuple(save), tuple(reversed(save))])
            for preload in starts:
                words = preload[::-1] + stack
                for x, y in orders:
                    try:
                        pre, rest = checked.prepare(words, x, y, live, lambda w: ("load", w))
                    except OverflowError:
                        continue
                    ops = [("load", w) for w in preload] + list(pre)
                    prefix = [fixed_updates.source_word(w) if kind == "load" else kind.upper() + str(w)
                              for kind, w in ops]
                    prefix.extend((checked.GUARDS[op.upper() + "!"], "@reject JUMPI"))
                    word = "temp", i
                    if word in last:
                        rest = (word,) + rest
                    else:
                        prefix.append("POP")
                    part = " ".join(prefix)
                    g, n = _cost(part)
                    score = gas + g, size + n
                    if score[1] > limit or (rest in choices and choices[rest][:2] <= score):
                        continue
                    slots = tuple(w[1] for kind, w in ops if kind == "load" and w[0] == "slot")
                    choices[rest] = (*score, code + part + " ", reads + slots, flipped or x != a)
        frontier = dict(sorted(choices.items(), key=lambda row: row[1][:2])[:16])
    best = frontier.get((result,))
    if best and _improves(baseline, best[2].rstrip()):
        return best[2].rstrip(), best[3], best[4]


def _schedule(steps, result, *, reuse):
    last = {}
    for i, (_, a, b) in enumerate(steps):
        last[a] = last[b] = i
    last[result] = len(steps)
    # Keep live bindings in order. Never drop a partial calculation:
    # even an unused result can make the whole view revert.
    stack, reads, code = [], [], []
    flipped = False
    too_deep = False

    def fetch(pair, extra=0):
        nonlocal too_deep
        kind, number = pair
        if kind == "slot":
            reads.append(number)
        if kind == "temp":
            index = stack.index(pair)
            if len(stack) + extra - index > 16:
                too_deep = True
                return ""
            return fixed_updates.source_word((kind, index), len(stack) + extra)
        return fixed_updates.source_word(pair)

    for i, (op, a, b) in enumerate(steps):
        if stack and stack[-1] in (a, b) and last[stack[-1]] == i:
            # Keep the top temporary in place on its last use.
            right = stack[-1] == b
            can_flip = reuse and op in ("add", "mul")
            if len(stack) >= 2 and right and stack[-2] == a and last[a] == i:
                if can_flip:
                    flipped = True
                else:
                    code.append("SWAP1")
                stack.pop()
            elif len(stack) >= 2 and not right and stack[-2] == b and last[b] == i:
                stack.pop()
            else:
                code.append(fetch(a if right else b))
                if not right:
                    if can_flip:
                        flipped = True
                    else:
                        code.append("SWAP1")
            stack.pop()
        elif reuse and a == b and (a[0] in ("slot", "arg") or (a[0] == "lit" and a[1])):
            code.extend([fetch(b), "DUP1"])
        else:
            code.extend([fetch(b), fetch(a, 1)])
        code.extend([checked.GUARDS[op.upper() + "!"], "@reject JUMPI"])
        stack.append(("temp", i))
        while stack and stack[-1] not in last:
            stack.pop()
            code.append("POP")
    if stack[-1] != result:
        code.append(fetch(result))
        stack.append(result)
    while len(stack) > 1:
        code.append("SWAP1 POP")
        stack.pop()
    if not too_deep:
        return " ".join(code), tuple(reads), flipped


@dataclass(frozen=True)
class Views:
    """Share the ordinary Fixed ABI router, updates, return code and cost search."""
    fields: fixed.Getters
    calculations: tuple[Calculation, ...]

    @property
    def rows(self):
        return self.fields.rows + self.calculations

    @property
    def names(self):
        return tuple(r.name for r in self.rows)

    def archive(self):
        """Restore a complete preceding schedule for replaying archived images."""
        if any(row.prior for row in self.calculations):
            return Views(self.fields, tuple(row.prior or row for row in self.calculations))
        if not any(row.original for row in self.calculations):
            return None
        return Views(self.fields, tuple(
            Calculation(row.name, row.inputs, row.selector, *row.original) if row.original else row
            for row in self.calculations))

    def arity(self, row):
        return len(row.inputs) if isinstance(row, Calculation) else self.fields.arity(row)

    def emit(self, arm, emit, *, arg, reject, reply):
        self.fields.emit(arm, emit, arg=arg, reject=reject, reply=reply)
        for row in self.calculations:
            arm(row.name)
            emit(f"{row.operations} {reply}")


def replay(storage, row):
    """Use symbolic ABI words and the same checked definitions on both sides."""
    canonical = ", queryAddComm, queryMulComm" if row.commute else ""
    return (f"replay_views [{storage}, FrameProof.Words, List.forall_mem_cons, "
            f"List.not_mem_nil, false_implies] using [{storage}, Arithmetic.eval, DSL.Checked.Bin.eval{canonical}] "
            f"model [{storage}, timeBound{canonical}]")
