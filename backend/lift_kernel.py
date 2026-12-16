"""Generate adapters from curried Checked.Returned certificates to trace cut points."""
import re
from dataclasses import dataclass

if __package__:
    from . import lift
    from .generate import jumpdests
else:
    import lift
    from generate import jumpdests


def _name(ident):
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", ident):
        raise ValueError(f"expected Lean name, got {ident!r}")
    return ident


@dataclass(frozen=True)
class Kernel:
    name: str
    pc: int
    reject: int
    arity: int
    reserve: int
    model: str
    theorem: str
    certificate: str
    accepts: str | None = None
    price: tuple[str, tuple[int, ...]] | None = None

    def declaration(self):
        for token in (self.name, self.theorem, self.model, self.certificate):
            _name(token)
        if any(type(v) is not int or v < 0 for v in (self.pc, self.reject, self.arity, self.reserve)):
            raise ValueError("invalid kernel metadata")
        if self.arity >= 1024 or self.reserve > 1024:
            raise ValueError("kernel exceeds stack")
        args = [f"x{i}" for i in range(self.arity)]
        call = " ".join([self.model, *args])
        guard = ""
        if self.accepts is not None:
            condition = " ".join([_name(self.accepts), *args])
            guard = f"""  accepts := fun
    | [{','.join(args)}] => {condition}
    | _ => False
"""
        limit, budget = "", "KernelBudget.unknown"
        if self.price is not None:
            rule, offsets = self.price
            if any(type(n) is not int or not 0 <= n < 24576 for n in offsets):
                raise ValueError("invalid kernel price offsets")
            price = " ".join([_name(rule), *map(str, offsets)])
            limit = f"  limit := some ({price}).val\n"
            budget = f"KernelBudget.known (({price}).property {' '.join(args)})"
        pattern = "_|⟨_,_⟩"
        for x in reversed(args):
            pattern = f"_|⟨{x},{pattern}⟩"
        return f"""def {self.name} : Kernel where
  code := code
  pc := {self.pc}
  reject := {self.reject}
  arity := {self.arity}
  reserve := {self.reserve}
  apply := fun
    | [{','.join(args)}] => {call}
    | _ => none
{guard}{limit}  certified := by
    intro i m tail ret args target room size words {"allowed" if guard else "_"}
    rcases args with {pattern} <;> try (simp at size; done)
    exact ⟨_,{budget},{self.theorem} {self.certificate} target room words{" allowed" if guard else ""}⟩"""


def module(namespace, code, kernels, *, imports, queries, actions):
    """Take only theorem names and PCs. Traces, return PCs and paths come from the final image."""
    table = {k.pc: (k.name, k.arity) for k in kernels}
    if len(table) != len(kernels):
        raise ValueError("ambiguous subroutine")
    dependencies = ["FormalEVM.ThreePool.Math.Kernel"] if any(isinstance(k, SolverKernel) for k in kernels) else []
    if any(isinstance(k, SolverKernel) and k.updates for k in kernels):
        dependencies.append("FormalEVM.ThreePool.Math.Limits")
    parts = ["-- Generated from linked subroutines by backend/lift_kernel.py.",
             "import FormalEVM.IR.Auto.QueryLink", "import FormalEVM.IR.Auto.ActionTable",
             *(f"import {_name(name)}" for name in [*dependencies, *imports]),
             "", f"namespace {_name(namespace)}", "open IR.Auto.FrameProof", ""]
    for k in kernels:
        parts.extend((k.declaration(), ""))
    for fields, is_read in ((queries, True), (actions, False)):
        ty = "Query.Trace" if is_read else "Flow"
        for name, starts in fields.items():
            paths = ",\n   ".join(lift.trace(code, pc, query=is_read, effects=not is_read,
                                            kernels=table, arithmetic=not is_read)
                                  for pc in starts)
            parts.extend((f"def {_name(name)} : List {ty} :=", f"  [{paths}]", ""))
    return "\n".join([*parts, f"end {namespace}", ""])


def _branches(code, pc, targets, *blocks):
    """Match constant JUMPI targets between *blocks*, avoiding PUSH data."""
    found = []
    for index, block in enumerate(blocks):
        if not code.startswith(block, pc):
            return None
        pc += len(block)
        if index + 1 == len(blocks):
            return found
        if pc >= len(code) or code[pc] not in (0x5f, 0x60, 0x61):
            return None
        end = pc + 1 + (code[pc] - 0x5f)
        if end >= len(code) or code[end] != 0x57:
            return None
        dest = int.from_bytes(code[pc+1:end], "big")
        if dest not in targets:
            return None
        found.append(dest)
        pc = end + 1


def amplification(code, *, allow_active=False):
    """Find one ramp entry, direction branches and revert target without a symbol table.

    This is only discovery. The caller must bind checkRamp to the real final
    bytes before runRamp can be used by any invocation. When explicitly
    enabled, a standalone live suffix has pc == live. Its proof requires a
    separate time predicate at each call site.
    """
    targets = set(jumpdests(code))
    found, active = [], []
    for pc in targets:
        entry = _branches(code, pc, targets, bytes.fromhex("5b848411"), bytes.fromhex("9093505050509056"))
        if entry is None and not allow_active:
            continue
        live = pc if entry is None else entry[0]
        branch = _branches(code, live, targets, bytes.fromhex("5b93829080919003809110"),
                           bytes.fromhex("9190920391808410"), bytes.fromhex("8303"))
        if branch is None:
            continue
        reject, up = branch
        if code.startswith(lift.REJECT, reject) and code.startswith(bytes.fromhex("5b839003"), up):
            (active if entry is None else found).append((pc, live, up, reject))
    if not found:
        found = active
    if len(found) != 1:
        raise ValueError(f"expected one amplification kernel, found {len(found)}")
    return found[0]


@dataclass(frozen=True)
class SolverKernel:
    """Use one checked four-word adapter for either schedule of each recurrence."""
    pc: int
    reject: int
    start: int | None
    updates: bool

    arity = 4
    reserve = 25

    @property
    def name(self):
        return "invariantD" if self.start is not None else "solveY"

    def declaration(self):
        inv = self.start is not None
        labels = [self.pc, self.reject] + ([self.start] if inv else [])
        if any(type(n) is not int or not 0 <= n < 24576 for n in labels):
            raise ValueError("invalid solver offset")
        ns = "FormalEVM.ThreePool.Math"
        adapter = "invariantKernel" if inv else "reserveKernel"
        check = "checkInv" if inv else "checkOut"
        source = "invUpdate" if inv else "outUpdate"
        valid = f"({ns}.Auto.valid {source})" if self.updates else f"{ns}.reference"
        price = ""
        if self.updates:
            args = f"{self.pc} {self.start} {self.reject}" if inv else f"{self.pc} {self.reject}"
            limit = "limitD" if inv else "limitY"
            price = f"\n    (some ({ns}.{limit} {source} {args}))"
        initial = f" (start := {self.start})" if inv else ""
        return f"""def {self.name} : Kernel :=
  {ns}.{adapter} (c := code)
    (pc := {self.pc}){initial} (reject := {self.reject})
    {valid} {check}{price}"""


def solvers(code, *, updates=False):
    """Find D and y without trusting the assembler's label map.

    Match the common coefficient preparation, leaving loop schedules to the
    proof. checkInv/checkOut from three_math.binding must cover this exact
    code, including both entire loops at their recovered locations.
    """
    targets = set(jumpdests(code))
    d, y = [], []
    for pc in targets:
        # The two guarded sums either return zero or enter D initialization.
        branch = _branches(code, pc, targets, bytes.fromhex("5b81818101908110"),
                           bytes.fromhex("83908101908110"), b"\x80", bytes.fromhex("93505050509056"))
        if branch is not None:
            reject, other, start = branch
            if (reject == other and code.startswith(lift.REJECT, reject)
                    and code.startswith(bytes.fromhex("5b936003818102"), start)):
                d.append(SolverKernel(pc, reject, start, updates))
        # A guarded multiplication followed by the sum of retained reserves.
        branch = _branches(code, pc, targets, bytes.fromhex("5b916003818102918183041490151715"),
                           bytes.fromhex("81838101908110"), bytes.fromhex("926003818102"))
        if branch is not None:
            reject, other = branch
            if reject == other and code.startswith(lift.REJECT, reject):
                y.append(SolverKernel(pc, reject, None, updates))
    if len(d) != 1 or len(y) != 1 or d[0].reject != y[0].reject:
        raise ValueError(f"expected one pair of D and y sharing a reject, found {len(d)} and {len(y)}")
    return d[0], y[0]
