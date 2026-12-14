"""Generate adapters from curried Checked.Returned certificates to trace cut points."""
import re
from dataclasses import dataclass

if __package__:
    from . import lift
else:
    import lift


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
            paths = ",\n   ".join(lift.trace(code, pc, query=is_read, effects=not is_read, kernels=table)
                                  for pc in starts)
            parts.extend((f"def {_name(name)} : List {ty} :=", f"  [{paths}]", ""))
    return "\n".join([*parts, f"end {namespace}", ""])
