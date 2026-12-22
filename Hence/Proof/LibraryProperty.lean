import Hence.DSL.Property.Binary
import Hence.Proof.LibraryPlacement

namespace Hence.Proof.LibraryClient
open World World.Execution DSL.Property.Binary
set_option maxHeartbeats 1000000
variable {lib : DSL.Contract} {name : String} {init rt locInit loc extInit ext : Bytes}
  {base total lb lt eb et sig good bad sharedGood sharedBad : Nat} {early unknown : EVM.Input → Nat}
  {rs : List LibraryABI.Row} {a : Address} {law : Law}

/-- A single result for a decoded input, independent of placement. Each
    implementation has its own installation and gas hypotheses. In particular
    proving the direct case does not require a deployed library. -/
def Satisfies (law : Law) (a : Address) (rt loc ext : Bytes)
    (sig good bad sharedGood sharedBad : Nat) : Prop :=
  ∀ i, accepts sig i → ∃ v, Fits v ∧ law (x i) (y i) v ∧
  ∀ (j : State) (f : Frame), Calls.precompile f.codeAt = false → Pure.input f = i →
    (j.ledger.code f.codeAt = loc → price good bad v ≤ f.gas →
      run j f = some ⟨j,valueExit v,f.gas-price good bad v,[]⟩) ∧
    (j.ledger.code f.codeAt = ext → j.ledger.code a = rt →
      funded j f a sharedGood sharedBad v →
      ∃ o, run j f = some o ∧ o.exit = valueExit v)

private theorem outputInj {v w : Option Nat} (same : DSL.Outcome.ofValue v = DSL.Outcome.ofValue w) : v = w := by
  cases v <;> cases w <;> simp [DSL.Outcome.ofValue] at same ⊢ <;> assumption

/-- Bind projected calls back to the very same method in the source library. -/
theorem Delivery.lift
    (d : Delivery lib name a rt sig good bad sharedGood sharedBad
      locInit loc extInit ext lb lt eb et)
    (cert : LibraryABI.Certified lib init rt base total early unknown rs)
    (prop : Model lib name law) : Satisfies law a rt loc ext sig good bad sharedGood sharedBad := by
  obtain ⟨r,rfl,rfl,rfl,mem,_,_,h⟩ := d.checked
  rw [← cert.cover,List.mem_map] at mem
  obtain ⟨q,hq,eq⟩ := mem
  have args : r.method.inputs = [.uint,.uint] := eq ▸ (cert.checked _ hq).args
  intro i hit
  let ctx : DSL.Context := {args := [x i,y i]}
  have shape : ctx.args = Surface.args r.method.toSignature i := by rw [Surface.args,args]; rfl
  have sender : DSL.Ty.address.fits ctx.sender = true := by change DSL.Ty.address.fits 0 = true; decide
  obtain ⟨v,fits,holds,spec⟩ := prop (x i) (y i) (xWord i) (yWord i) ctx rfl sender
  have hv := (h.semantics i hit ctx shape sender (DSL.Outcome.ofValue v) ctx.read).2.mp
    ((spec _ _).mpr ⟨rfl,rfl⟩)
  have same := outputInj hv.1
  subst v
  refine ⟨_,fits,holds,?_⟩
  rintro j f ordinary rfl
  constructor
  · intro code paid
    rw [h.direct j f ordinary code,quote,ite_eq_left ⟨hit.1.1,hit.1.2,hit.2⟩]
    cases out : output r.method (Pure.input f) <;> rw [out] at paid <;>
      dsimp only [Pure.expected] <;> split <;> first | rfl | (rename_i low; exact absurd low (Nat.not_lt.mpr paid))
  · intro host installed paid
    rw [h.linked j f ordinary host installed,report_funded hit paid]
    exact ⟨_,rfl,rfl⟩

end Hence.Proof.LibraryClient
