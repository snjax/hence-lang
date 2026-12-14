import FormalEVM.DSL.ViewRouter
import FormalEVM.DSL.Json
import FormalEVM.EVM.Keccak

namespace FormalEVM.DSL.ViewRouter

/-- Report a premise only when present in the parsed mode. Use the original
argument names so the expression can be read without positional indices. -/
def report (g : Group) : Lean.Json :=
  Lean.toJson (g.entries.map fun v => Lean.Json.mkObj [
    ("method", Lean.toJson v.spec.method), ("arguments", Lean.toJson v.names),
    ("selector", Lean.toJson (EVM.methodID v.spec.signature.canonical)),
    ("mode", Lean.toJson (match v.spec.mode with
      | .abi => "abi" | .assumed _ => "assumed" | .certified => "certified")),
    ("assume", Lean.toJson (if v.claim.isEmpty then none else some ("result = " ++ " ".intercalate v.claim)))])

end FormalEVM.DSL.ViewRouter
