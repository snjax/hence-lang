import FormalEVM.DSL.Examples.V1Progress
import FormalEVM.V1.History

namespace FormalEVM.V1
open World World.Execution DSL.Examples.V1
set_option maxRecDepth 14000

def surplusA (z : System) := held z.left - z.pool (.scalar "reserveA")
def surplusB (z : System) := held z.right - z.pool (.scalar "reserveB")

/-- The two accounting margins are separate. Additional units of one token
    cannot cover a shortfall on the other side. -/
structure Preserved (z t : System) : Prop where
  pool : Progress z.pool t.pool
  marginA : surplusA z ≤ surplusA t
  marginB : surplusB z ≤ surplusB t

variable {k : Scopes} {j final : State} {z t last : System}
  {f : Frame} {out : Outcome} {calls : List Invocation} {receipts : List Outcome}

theorem Preserved.refl (z : System) : Preserved z z :=
  ⟨.refl _,Nat.le_refl _,Nat.le_refl _⟩

theorem Step.preserves (h : Linked k j z) (step : Step k j z f out t) : Preserved z t := by
  cases step with
  | rejected => exact .refl _
  | tokenA _ proof =>
    exact ⟨.refl _,Nat.sub_le_sub_right proof.covered _,Nat.le_refl _⟩
  | tokenB _ proof =>
    exact ⟨.refl _,Nat.le_refl _,Nat.sub_le_sub_right proof.covered _⟩
  | decoded _ _ _ _ change =>
    cases change with
    | unchanged => exact .refl _
    | payment proof =>
      have ok := (proof.spec _ _).mpr ⟨rfl,rfl⟩
      exact ⟨progress h.valid.pool.valid ok, Nat.le_of_eq proof.surplusA.symm,
        Nat.le_of_eq proof.surplusB.symm⟩

theorem preserveHistory (trace : Explains (Linked k) (Step k) calls j z receipts final last) :
    Preserved z last := by
  induction trace with
  | nil => exact .refl _
  | cons _ entry _ next _ ih =>
    have p := next.preserves entry
    exact ⟨p.pool.trans ih.pool,Nat.le_trans p.marginA ih.marginA,Nat.le_trans p.marginB ih.marginB⟩

theorem noDilution (h : Linked k j z) (ok : ∀ i ∈ calls, Supported k i.frame) :
    ∃ receipts final last, series calls j = some (receipts,final) ∧
      Linked k final last ∧ Preserved z last := by
  obtain ⟨rs,endState,t,run,trace,linked⟩ := history h ok
  exact ⟨rs,endState,t,run,linked,preserveHistory trace⟩

end FormalEVM.V1
