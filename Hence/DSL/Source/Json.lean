import Hence.DSL.Json
import Hence.DSL.Source

namespace Hence.DSL.Source

/-- Use the nominal source ABI for fixed byte strings. -/
def Program.abiJson (p : Program) : Lean.Json :=
  abiJsonWith p.contract.abi p.output

end Hence.DSL.Source
