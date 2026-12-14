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

    def declaration(self):
        for token in (self.name, self.theorem, self.model, self.certificate):
            _name(token)
        if any(type(v) is not int or v < 0 for v in (self.pc, self.reject, self.arity, self.reserve)):
            raise ValueError("invalid kernel metadata")
        if self.arity >= 1024 or self.reserve > 1024:
            raise ValueError("kernel exceeds stack")
        args = [f"x{i}" for i in range(self.arity)]
        call = " ".join([self.model, *args])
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
  certified := by
    intro i m tail ret args target room size words
    rcases args with {pattern} <;> try (simp at size; done)
    exact ⟨_,{self.theorem} {self.certificate} target room words⟩"""


def module(namespace, code, kernels, *, imports, queries, actions):
    """Take only theorem names and PCs. Traces, return PCs and paths come from the final image."""
    table = {k.pc: (k.name, k.arity) for k in kernels}
    if len(table) != len(kernels):
        raise ValueError("ambiguous subroutine")
    parts = ["-- Generated from linked subroutines by backend/lift_kernel.py.",
             "import FormalEVM.IR.Auto.QueryLink", "import FormalEVM.IR.Auto.ActionTable",
             *(f"import {_name(name)}" for name in imports),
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
        if pc >= len(code) or code[pc] not in (0x60, 0x61):
            return None
        end = pc + 1 + (code[pc] - 0x5f)
        if end >= len(code) or code[end] != 0x57:
            return None
        dest = int.from_bytes(code[pc+1:end], "big")
        if dest not in targets:
            return None
        found.append(dest)
        pc = end + 1


def amplification(code):
    """Find one ramp entry, direction branches and revert target without a symbol table.

    This is only discovery. The caller must bind checkRamp to the real final
    bytes before runRamp can be used by any invocation.
    """
    targets = set(jumpdests(code))
    found = []
    for pc in targets:
        entry = _branches(code, pc, targets, bytes.fromhex("5b848411"), bytes.fromhex("9093505050509056"))
        if entry is None:
            continue
        (live,) = entry
        branch = _branches(code, live, targets, bytes.fromhex("5b93829080919003809110"),
                           bytes.fromhex("9190920391808410"), bytes.fromhex("8303"))
        if branch is None:
            continue
        reject, up = branch
        if code.startswith(lift.REJECT, reject) and code.startswith(bytes.fromhex("5b839003"), up):
            found.append((pc, live, up, reject))
    if len(found) != 1:
        raise ValueError(f"expected one amplification kernel, found {len(found)}")
    return found[0]
