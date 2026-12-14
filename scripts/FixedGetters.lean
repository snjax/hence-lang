import FormalEVM.IR.Auto.FieldRead
import Lean.Data.Json

/- Untrusted input for the Fixed code generator. Keep declaration order for
   lifting. Bytecode placement may group scalars and arrays independently. -/
namespace FormalEVM.IR.Auto.Surface
open Lean

def getters {σ : Type} (rows : List (FieldRead σ)) : IO Unit :=
  IO.println (toJson (rows.map fun r => Json.arr #[
    toJson r.name, toJson r.slot, toJson r.kind.abi, toJson r.count])).compress

end FormalEVM.IR.Auto.Surface
