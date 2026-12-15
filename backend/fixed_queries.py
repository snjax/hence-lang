"""Untrusted Fixed lowering for word queries with pure stack kernels.

Kernels maps (Lean declaration, static bool or None) to (label, stack arity).
The host owns the ABI prefix, rejection/reply code and linked kernel proofs.
Only replay over the final image can establish the generated paths.
"""
from dataclasses import dataclass
import json

if __package__:
    from . import fixed, fixed_updates
else:
    import fixed
    import fixed_updates

INFERENCE = "FormalEVM.IR.Auto.InferQueries"


def evaluate(module, expr, inference=INFERENCE):
    fixed._lake("build", module, inference)
    source = (f"import {module}\nimport {inference}\nset_option maxHeartbeats 3000000\n"
              f"#eval IO.println (Lean.toJson ({expr})).compress\n")
    return json.loads(fixed._lake("env", "lean", "--stdin", source=source))


def selection(module, methods, indices, storage, kernels):
    """Infer directly from selected endpoints without a separate named plan."""
    heads = sorted({head for head, _ in kernels})
    fixed.validate_names(module, methods, storage, *heads)
    indices = list(indices)
    if any(type(i) is not int or i < 0 for i in indices):
        raise ValueError("expected static method indices")
    return f"{methods} selecting {indices} using {storage} kernels [{','.join(heads)}]"


def load(module, methods, indices, storage, kernels):
    expr = selection(module, methods, indices, storage, kernels)
    return Queries.parse(evaluate(module, "infer_queries " + expr), kernels)


def load_plans(module, name, kernels):
    fixed.validate_names(module, name)
    return Queries.parse(evaluate(module, name), kernels)


def _nat(n, stop=2**256):
    if type(n) is not int or not 0 <= n < stop:
        raise ValueError(f"expected a word below {stop}")
    return n


def operand(pair, width, temps):
    kind, value = pair
    limit = {"time": 1, "caller": 1, "temp": temps, "arg": width, "slot": 2**256, "lit": 2**256}
    return kind, _nat(value, limit.get(kind, 0))


def _arg(i):
    return f"{4 + 32 * i} LOAD"


@dataclass(frozen=True)
class Call:
    label: str
    args: tuple[tuple[str, int], ...]

    @classmethod
    def parse(cls, data, kernels, width, prepared=None, *, temps=1):
        key = data["head"], data["flag"]
        if (key[1] is not None and type(key[1]) is not bool) or key not in kernels:
            raise ValueError(f"unbound kernel {key}")
        label, arity = kernels[key]
        fixed.validate_names(label)
        args = tuple(operand(pair, width, temps) for pair in data["args"])
        if len(args) != arity or (prepared is not None and args.count(("temp", 0)) != int(prepared)):
            raise ValueError("kernel argument mismatch")
        return cls(label, args)

    def jump(self, temp=None, *, helper=None, resolve=None):
        if helper is not None:
            entry, label, group = helper
            if self != Call(label, tuple(map(tuple, group["operands"]))):
                raise ValueError("shared query operands or kernel disagree")
            return f"@{entry} JUMP"
        if resolve is None:
            def resolve(pair):
                return temp if pair[0] == "temp" else fixed_updates.source_word(pair)
        return " ".join([*map(resolve, reversed(self.args)), f"@{self.label} JUMP"])


@dataclass(frozen=True)
class Row:
    name: str
    inputs: tuple[str, ...]
    checks: tuple[str, ...]
    prepare: Call | None
    target: Call

    @classmethod
    def parse(cls, data, kernels):
        inputs = tuple(data["inputs"])
        if set(inputs) - {"uint256", "int128"}:
            raise ValueError("unsupported query input")
        width = len(inputs)
        signed = {i for i, kind in enumerate(inputs) if kind == "int128"}
        checks = []
        for i, bound in data["bounds"]:
            if _nat(i, width) not in signed or not _nat(bound, 2**127 + 1):
                raise ValueError("invalid index bound")
            signed.remove(i)
            checks.append(f"{bound} {_arg(i)} LT ISZERO")
        if signed:
            raise ValueError("unbounded signed argument")
        for i, j in data["different"]:
            checks.append(f"{_arg(_nat(i, width))} {_arg(_nat(j, width))} EQ")
        for i, shift in data["shifts"]:
            checks.append(f"{_arg(_nat(i, width))} {_nat(shift, 256)} SHR")
        prep = data["prepare"]
        if prep is not None:
            prep = Call.parse(prep, kernels, width, False)
        target = Call.parse(data["target"], kernels, width, prep is not None)
        return cls(data["name"], inputs, tuple(checks), prep, target)


@dataclass(frozen=True)
class Queries:
    rows: tuple[Row, ...]

    @classmethod
    def parse(cls, data, kernels):
        rows = tuple(Row.parse(row, kernels) for row in data)
        if not rows or len({r.name for r in rows}) != len(rows):
            raise ValueError("expected distinct query methods")
        return cls(rows)

    def emit(self, name, arm, emit, *, helper=None, site=None, reply="reply", reject="@reject JUMPI"):
        """Optional helper=(entry, kernel_label, fixed_kernel_group) reuses the proven operand loader."""
        row = next((r for r in self.rows if r.name == name), None)
        if row is None:
            raise ValueError(f"unbound query {name}")
        temp = None
        if row.prepare is not None:
            site = site or name + "Prepared"
            jump = row.prepare.jump(helper=helper)
            temp = f"@{site} {jump} {site}: DEST"
        arm(name)
        for check in row.checks:
            emit(f"{check} {reject}")
        emit(f"@{reply} {row.target.jump(temp)}")
