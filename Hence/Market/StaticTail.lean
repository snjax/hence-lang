import Hence.Market.Operation
import Hence.IR.GatedServiceTail
import Hence.World.TailGraph
import Hence.World.TailNonempty

namespace Hence.Market.StaticTail
open IR World.Execution
open DSL.Exchange.Full (program)
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000

def width (x : Operation) := 4 + 32 * x.endpoint.types.length

def sites : List (Nat × Nat) :=
  Operation.all.map fun x => GatedService.site code x.pc (width x)

theorem prefixes :
    Operation.all.all (fun x => GatedService.prefixOK code x.pc (width x)) = true := by
  simp only [GatedService.prefixDrop code]
  decide +kernel

/-- All named operations, including payable selectors. The empty-data
receive entry has no selector and is not a static request. -/
theorem tails (body : ∀ row ∈ sites, Tail.Body code row.1 row.2) :
    GatedService.TailIndependent code program :=
  GatedService.tailsOfSites Operation.all Operation.endpoint Operation.pc checked
    Operation.surface Operation.known prefixes body

open World.Execution.Tail in
theorem checkedBodies (ok : Graph.all Nonempty.target code sites = true) :
    GatedService.TailIndependent code program :=
  tails (Graph.bodies (jump := Nonempty.target) Nonempty.transport ok)

end Hence.Market.StaticTail
