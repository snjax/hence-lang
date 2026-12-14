import FormalEVM.DSL.Json
import FormalEVM.DSL.Source

namespace FormalEVM.DSL.Source

/-- Use the nominal source ABI for fixed byte strings. -/
def Program.abiJson (p : Program) : Lean.Json :=
  abiJsonWith p.contract.abi p.output

end FormalEVM.DSL.Source
