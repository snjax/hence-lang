import FormalEVM.DSL.Examples.TokenComplete
import FormalEVM.Token.Cells
import FormalEVM.World.Frame

namespace FormalEVM.IR.Auto.TokenSeed
open DSL.Examples.Token (Reachable Request deployed)

structure Seed where
  address : World.Address
  creator : World.Address
  transfers : List (World.Address × Nat) := []
  approvals : List (World.Address × World.Address × Nat) := []

/-- Only the transfer recipients and allowance cells supplement the deployment
    balance. Each approval affects its pair, even when made by the creator. -/
def Seed.extra (s : Seed) : List Token.Cell :=
  (s.transfers.filterMap fun (dst, _) =>
    if dst = s.creator then none else some (.balance dst.val)) ++
  (s.approvals.map fun (owner, spender, _) => .allowance owner.val spender.val)

/-- Proofs are erased during evaluation. Only successful requests enter the
    history, so a rejected transfer cannot silently seed an unchanged balance. -/
private abbrev Model := {state : DSL.State // Reachable state}

private def applyRequest (state : Model) (sender : World.Address) (r : Request) : Option Model :=
  if (r.output state.val sender.val false).result = .success 1 then
    some ⟨r.after state.val sender.val false,
      .call state.property ((r.exact_iff (isStatic := false) state.property.valid.1
        state.property.valid.2 sender.isLt).mpr ⟨rfl,rfl⟩)⟩
  else none

private def prepare (s : Seed) : Option Model := do
  if nz : s.creator.val ≠ 0 then
    let initial : Model := ⟨deployed s.creator.val, DSL.Examples.Token.initial s.creator.isLt nz⟩
    let funded ← s.transfers.foldlM (init := initial) fun state (dst, amount) =>
      if fits : amount < 2^256 then applyRequest state s.creator (.transfer dst ⟨amount,fits⟩)
      else none
    s.approvals.foldlM (init := funded) fun state (owner, spender, amount) =>
      if fits : amount < 2^256 then applyRequest state owner (.approve spender ⟨amount,fits⟩)
      else none
  else none

/-- Run the declared distributions in order, then the approvals. The address
    binds the model to its deployment in the caller's registry. -/
def Seed.initial (s : Seed) : Option DSL.State := (prepare s).map Subtype.val

theorem Seed.reachable {s : Seed} {model : DSL.State} (ok : s.initial = some model) :
    Reachable model := by
  obtain ⟨state, _, rfl⟩ := Option.map_eq_some_iff.mp ok
  exact state.property

end FormalEVM.IR.Auto.TokenSeed
