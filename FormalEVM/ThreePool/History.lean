import FormalEVM.IR.Auto.SourceHistory
import FormalEVM.ThreePool.Ready
import FormalEVM.ThreePool.Preservation
import FormalEVM.ThreePool.Words

namespace FormalEVM.ThreePool
open EVM World.Execution DSL.ThreePool IR.Auto IR.Auto.Coverage

theorem Ready.closed : Closed Ready storage methods :=
  .ofBounds (P := Bounds)
    ⟨fun h => ⟨h.fits,h.valid,h.bounds⟩, fun h => h.2.2.ready h.1 h.2.1⟩
    addressable
    (fun _ mem _ c xs h => (h.safe mem c xs).weaken (fun _ x => x.1))
    Words.maintained

variable {a : Pool} {j final : State} {addr : World.Address}

theorem Ready.transition {f : World.Frame} {o : Outcome}
    (start : Ready a (project j addr)) (image : j.ledger.code addr = code)
    (atPool : Direct addr f) (actual : run j f = some o) :
    ∃ b, Step methods storage j a f o b ∧ Online addr code Ready o.pending b :=
  complete.next Ready.supplied Ready.closed ⟨image,start⟩ atPool actual

/-- All supported invocations, in and across transactions. Reverts and
exceptions appear in Explains with their actual receipts, while the
state projection omits them. Successful transitions preserve the LP token
and re-establish the full precondition for all methods. -/
theorem Ready.history {calls : List Invocation} {receipts : List Outcome}
    (start : Ready a (project j addr)) (image : j.ledger.code addr = code)
    (atPool : ∀ i ∈ calls, Direct addr i.frame)
    (actual : series calls j = some (receipts,final)) :
    ∃ b, Explains (Online addr code Ready) (Step methods storage) calls j a receipts final b ∧
      Online addr code Ready final b ∧ DSL.Fixed.History methods a b ∧ b.token = a.token := by
  obtain ⟨b,proof,next⟩ := complete.history Ready.supplied Ready.closed
    ⟨image,start⟩ atPool actual
  have source := sourceHistory proof
  exact ⟨b,proof,next,source,(start.bounds.history source).2⟩

end FormalEVM.ThreePool
