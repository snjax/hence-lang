import FormalEVM.DSL.Fixed.Core
import FormalEVM.EVM.Keccak
import Lean.Data.Json

/- Input to backend/fixed.py. The caller imports the module containing
   the interface and evaluates this function on the declaration. -/
namespace FormalEVM.DSL.Fixed
open Lean

/-- Untrusted routing hints. Sort by canonical signature so that source
    reordering does not change the order of comparisons in a bucket. -/
def Interface.catalogue (a : Interface) : IO Unit := do
  unless a.valid do throw (IO.userError "invalid fixed ABI")
  let methods := a.methods.mergeSort (fun h k => h.canonical ≤ k.canonical)
  let events := a.events.mergeSort (fun e f => e.canonical ≤ f.canonical)
  IO.println (Json.mkObj [
    ("methods", toJson (methods.map fun h => Json.arr #[
      toJson h.name, toJson (EVM.methodID h.canonical), toJson h.layout.length, toJson h.view])),
    ("events", toJson (events.map fun e => Json.arr #[
      toJson e.name, toJson (EVM.keccak e.canonical.toUTF8.toList)]))]).compress

end FormalEVM.DSL.Fixed
