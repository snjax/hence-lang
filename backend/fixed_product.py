"""Schedule pure, checked tuple-valued calculations from the Lean source.

The outputs drive scheduling. A stored output can also feed other outputs.
We can interleave independent partial calculations only within one pure
Option region, where every failure has the same result and no effects.
Bounds, final stack, failure paths and the world still require byte replay.
"""
from dataclasses import dataclass

if __package__:
    from . import fixed, fixed_mixed_queries as mixed, fixed_queries as pure
else:
    import fixed, fixed_mixed_queries as mixed, fixed_queries as pure

INFERENCE = "Hence.IR.Auto.InferProduct"


def load(module, fn, kernels):
    heads = sorted({head for head, _ in kernels})
    fixed.validate_names(module, fn, *heads)
    expr = f"infer_product {fn} kernels [{','.join(heads)}]"
    return Product.parse(pure.evaluate(module, expr, INFERENCE), kernels)


@dataclass(frozen=True)
class Test:
    op: str
    args: tuple
    positive: bool
    branch: bool


@dataclass(frozen=True)
class Bundle:
    label: str
    args: tuple
    count: int


@dataclass(frozen=True)
class Field:
    base: int
    index: int


@dataclass(frozen=True)
class Product:
    sizes: tuple
    steps: tuple
    results: tuple

    @classmethod
    def parse(cls, data, kernels, bundles=None):
        sizes = tuple(pure._nat(n, 4096) for n in data["sizes"])
        width = sum(sizes)
        steps = []
        for i, row in enumerate(data["steps"]):
            if set(row) == {"distance"}:
                a, b = row["distance"]
                steps.append(("distance", pure.operand(a, width, i), pure.operand(b, width, i)))
            elif set(row) in ({"calc"}, {"call"}):
                steps.append(mixed._step(row, kernels, width, i))
            elif bundles is not None and set(row) == {"test"}:
                (op, a, b), (positive, branch) = row["test"]
                if op not in ("eq", "lt", "le") or any(type(x) is not bool for x in (positive, branch)):
                    raise ValueError("invalid product test")
                steps.append(Test(op, (pure.operand(a, width, i), pure.operand(b, width, i)), positive, branch))
            elif bundles is not None and set(row) == {"outputs"}:
                name, (args, count) = row["outputs"]
                if name not in bundles:
                    raise ValueError("unbound product kernel")
                label, arity, size = bundles[name]
                fixed.validate_names(label)
                if pure._nat(count, 4096) != size or not size or len(args) != arity:
                    raise ValueError("bad product kernel shape")
                steps.append(Bundle(label, tuple(pure.operand(x, width, i) for x in args), size))
            elif bundles is not None and set(row) == {"field"}:
                base, index = row["field"]
                step = steps[pure._nat(base, i)]
                if not isinstance(step, Bundle) or pure._nat(index, step.count) != i-base:
                    raise ValueError("invalid product projection")
                steps.append(Field(base, index))
            else:
                raise ValueError("expected a pure step")
        for i, step in enumerate(steps):
            if isinstance(step, Bundle) and steps[i+1:i+step.count] != [Field(i,j) for j in range(1,step.count)]:
                raise ValueError("missing product projection")
        outputs = tuple(pure.operand(pair, width, len(steps)) for pair in data["results"])
        operands = [v for step in steps for v in _args(step)] + list(outputs)
        if any(v not in ("arg", "temp", "lit") for v, _ in operands):
            raise ValueError("nonlocal operand in pure plan")
        if any(v == "temp" and isinstance(steps[i], Test) for v, i in operands):
            raise ValueError("test results are not words")
        return cls(sizes, tuple(steps), outputs)

    def bind(self, args, *, branch="abs"):
        if len(args) != len(self.sizes) or any(len(xs) != n for xs, n in zip(args, self.sizes)):
            raise ValueError("product argument shape mismatch")
        return Schedule(self, tuple(s for xs in args for s in xs), branch)


def _args(step):
    if isinstance(step, tuple):
        return step[1:]
    return () if isinstance(step, Field) else step.args


class Schedule:
    def __init__(self, plan, args, branch):
        self.plan, self.args, self.branch = plan, args, branch
        self.stored = {}
        self.retired = set()
        self.top = None
        self.scheduled = set()
        self.labels = 0
        self.remaining = set(range(len(plan.results)))

    def freeze(self, pair, at):
        if pair in self.stored or at in self.stored.values():
            raise ValueError("duplicate binding in product scratch")
        self.stored[pair] = at

    def _word(self, pair):
        if pair in self.retired:
            raise ValueError("cross-lane dependency after scratch reuse")
        if pair == self.top:
            self.top = None
            return ""
        if pair in self.stored:
            return f"{self.stored[pair]} MLOAD"
        kind, n = pair
        if kind == "arg":
            return self.args[n]
        if kind == "lit":
            return str(n)
        if n in self.scheduled:
            raise ValueError("product calculation needs an explicit scratch binding")
        self.scheduled.add(n)
        step = self.plan.steps[n]
        if not isinstance(step, tuple):
            raise ValueError("a kernel result must be scheduled at a call site")
        op, x, y = step
        if self.top is not None:
            if op != "sub" or self.top != y or self.top == x:
                raise ValueError("expected the saved subtrahend on top")
            b, a = self._word(y), self._word(x)
        else:
            a, b = self._word(x), self._word(y)
        if op == "distance":
            tag = f"{self.branch}{self.labels}"
            self.labels += 1
            return f"{a} {b} DUP2 DUP2 GT @{tag} JUMPI SWAP1 {tag}: DEST SUB"
        if op in ("mul", "add"):
            # Keep the checked product live and push a constant offset last.
            if op == "add" and x[0] == "lit" and y[0] == "temp":
                a, b = b, a
            return f"{a} {b} {op.upper()}!"
        guard = "" if op == "div" and y[0] == "lit" and y[1] else "!"
        return f"{b} {a} {op.upper()}{guard}"

    def result(self, index, *, save=None, site=None, keep=False):
        if index not in self.remaining:
            raise ValueError("unexpected product output")
        self.remaining.remove(index)
        pair = self.plan.results[index]
        if site is None:
            code = self._word(pair)
        else:
            if pair[0] != "temp" or pair[1] in self.scheduled:
                raise ValueError("expected a fresh kernel output")
            fn = self.plan.steps[pair[1]]
            if not isinstance(fn, pure.Call):
                raise ValueError("expected a kernel at the result boundary")
            self.scheduled.add(pair[1])
            code = f"@{site} {fn.jump(resolve=self._word)} {site}: DEST"
        if save is not None:
            self.freeze(pair, save)
            if keep:
                code += " DUP1"
                self.top = pair
            code += f" {save} STORE"
        return code

    def spill(self, pair, offset):
        """Materialize a dependency of a later call before its other inputs are reused."""
        text = self._word(pair)
        self.freeze(pair, offset)
        return f"{text} {offset} STORE"

    def finish(self):
        if self.top is not None or self.remaining or len(self.scheduled) != len(self.plan.steps):
            raise ValueError("product dropped an output or a potentially failing operation")


def settle(plan, emit, *, before, updated, output, fees, amp, rate, admin, initial, final,
           branch="abs", site="priced"):
    """Fuse one lane at a time, recycling the lane's old balance for repricing."""
    n = len(output)
    if not n or len(plan.results) != 2*n + 1 or len(plan.sizes) != 7:
        raise ValueError("expected reserve and fee vectors followed by one invariant")
    scratch = [base + 32*i for base in (before, updated, fees) for i in range(n)]
    if len(set(scratch)) != 3*n or any(not 0 <= x < 2**256 or x % 32 for x in scratch):
        raise ValueError("overlapping or unaligned product scratch")
    if len(set(output)) != n or any(type(x) is not int or not 0 <= x < 2**256 for x in output):
        raise ValueError("invalid or duplicate reserve slot")

    # Scalars may be reused after an earlier lane has committed its reserve
    # or reused its scratch word. Do not permit hidden read-after-write aliases.
    for src in (amp, rate, admin, initial, final):
        tokens = src.split()
        if len(tokens) not in (1, 2) or not tokens[0].isdecimal() or int(tokens[0]) >= 2**256:
            raise ValueError("expected an immediate or a single scalar load")
        if len(tokens) == 2:
            offset, op = int(tokens[0]), tokens[1]
            if op not in ("SLOAD", "MLOAD", "LOAD"):
                raise ValueError("expected a scalar load")
            if op == "SLOAD" and offset in output:
                raise ValueError("scalar aliases a reserve write")
            if op == "MLOAD" and any(abs(offset-x) < 32 for x in scratch):
                raise ValueError("scalar aliases product scratch")

    def load(base):
        return tuple(f"{base+i*32} MLOAD" for i in range(n))
    args = (load(before), load(updated), (amp,), (rate,), (admin,), (initial,), (final,))
    schedule = plan.bind(args, branch=branch)
    kind, last = plan.results[-1]
    if kind != "temp" or not isinstance(fn := plan.steps[last], pure.Call) or len(fn.args) != n + 1:
        raise ValueError("expected a final repricing kernel")
    for i, offset in enumerate(output):
        # Identify the lane-local roots at the input to the rate conversion.
        x = fn.args[i]
        while x[0] == "temp":
            step = plan.steps[x[1]]
            if not isinstance(step, tuple) or step[0] not in ("mul", "div") or step[2][0] != "lit":
                break
            x = step[1]
        key = plan.results[n+i]
        if x[0] != "temp" or plan.steps[x[1]] != ("sub", ("arg", n+i), key):
            raise ValueError("missing lane-local repricing delta")
        # Keep the just-computed fee on the stack for its first use.
        at = fees+32*i
        emit(schedule.result(n+i, save=at, keep=True))
        emit(schedule.spill(x, before+32*i))
        schedule.retired.add(("arg", i))
        if schedule.top is not None:
            raise ValueError("fee not consumed by repricing delta")
        emit(f"{schedule.result(i)} {offset} SSTORE")
    emit(f"{schedule.result(2*n, site=site)} SWAP1 JUMP")
    schedule.finish()
