"""Inline checked arithmetic in Fixed views. Replay owns all word checks."""
from dataclasses import dataclass
from . import checked, fixed, fixed_queries, fixed_updates


@dataclass(frozen=True)
class Calculation:
    name: str
    inputs: tuple[str, ...]
    selector: int
    operations: str
    reads: tuple[int, ...]

    @classmethod
    def plan(cls, data, catalogue):
        name = data["name"]
        inputs = tuple(data["inputs"])
        selector, width, view = catalogue[name]
        if not view or len(inputs) != width or set(inputs) - {"uint256"}:
            raise ValueError("expected unsigned arithmetic view")
        steps = []
        last = {}
        for i, step in enumerate(data["steps"]):
            if set(step) != {"calc"}:
                raise ValueError("non-local arithmetic step")
            op, x, y = step["calc"]
            if op not in fixed_updates.ARITHMETIC:
                raise ValueError("unrecognized arithmetic operation")
            a, b = (fixed_queries.operand(pair, width, i) for pair in (x, y))
            steps.append((op, a, b))
            last[a] = last[b] = i
        result = fixed_queries.operand(("temp", data["result"]), width, len(steps))
        last[result] = len(steps)
        # Keep live bindings in order. Never drop a partial calculation:
        # even an unused result can make the whole view revert.
        stack, reads, code = [], [], []

        def fetch(pair, extra=0):
            kind, number = pair
            if kind == "slot":
                reads.append(number)
            if kind == "temp":
                return fixed_updates.source_word((kind, stack.index(pair)), len(stack) + extra)
            return fixed_updates.source_word(pair)

        for i, (op, a, b) in enumerate(steps):
            if stack and stack[-1] in (a, b) and last[stack[-1]] == i:
                # Keep the top temporary in place on its last use.
                right = stack[-1] == b
                if len(stack) >= 2 and right and stack[-2] == a and last[a] == i:
                    code.append("SWAP1")
                    stack.pop()
                elif len(stack) >= 2 and not right and stack[-2] == b and last[b] == i:
                    stack.pop()
                else:
                    code.append(fetch(a if right else b))
                    if not right:
                        code.append("SWAP1")
                stack.pop()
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
        return cls(name, inputs, selector, " ".join(code), tuple(reads))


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

    def arity(self, row):
        return len(row.inputs) if isinstance(row, Calculation) else self.fields.arity(row)

    def emit(self, arm, emit, *, arg, reject, reply):
        self.fields.emit(arm, emit, arg=arg, reject=reject, reply=reply)
        for row in self.calculations:
            arm(row.name)
            emit(f"{row.operations} {reply}")


def replay(storage):
    """Use symbolic ABI words and the same checked definitions on both sides."""
    return (f"replay_views [{storage}, FrameProof.Words, List.forall_mem_cons, "
            f"List.not_mem_nil, false_implies] using [{storage}, Arithmetic.eval, DSL.Checked.Bin.eval] "
            f"model [{storage}, timeBound]")
