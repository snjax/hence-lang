import FormalEVM.IR.Auto.Batch.PairOrigin

/-! The same finite allowance domain covers provider setup and child calls.
Amounts, gas limits, frame order and parent commit decisions are unconstrained. -/
namespace FormalEVM.IR.Auto.Batch.PairScope
open EVM DSL.Fixed Timed

variable {σ : Type} {ds : List (Endpoint σ)} {r w : List Nat} {qs : List Request}

def Selected (ds : List (Endpoint σ)) (r w : List Nat) (qs : List Request)
    (chunks : List (List Calls.Visit)) (x : World.Address) :=
  ∀ vs ∈ chunks, ∀ v ∈ vs, v.frame.owner = x → Within ds r w qs v.frame

def VisitScope (ds : List (Endpoint σ)) (r w : List Nat) (qs : List Request) :=
  let extra := fun (_ : World.Address) => collect ds r w (qs.map probe)
  ∀ chunks x, Selected ds r w qs chunks x →
    let live := scope (PairHistory.visitedKeys ds r w chunks extra x)
    LP.Separate live ∧ ∀ f, Within ds r w qs f → PairHistory.Covers ds r w live f

theorem visits (h : check (fun k => LP.limit k.1 k.2) (collect ds r w (qs.map probe)) = true) :
    VisitScope ds r w qs := by
  intro chunks x inside live
  let extra := fun (_ : World.Address) => collect ds r w (qs.map probe)
  have subset : PairHistory.visitedKeys ds r w chunks extra x ⊆ extra x := by
    intro k member
    rcases List.mem_append.mp member with base | observed
    · exact base
    obtain ⟨vs,hv,seen⟩ := List.mem_flatMap.mp observed
    obtain ⟨v,mem,used⟩ := List.mem_flatMap.mp seen
    split at used
    · rename_i own
      exact inside vs hv v mem own used
    contradiction
  exact ⟨fun _ _ _ _ a b eq => separate h (subset a) (subset b) eq,
    fun _ input => includes (fun _ used => List.mem_append_left _ (input used))⟩

end FormalEVM.IR.Auto.Batch.PairScope
