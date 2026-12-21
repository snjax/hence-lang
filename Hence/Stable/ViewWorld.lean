import Hence.DSL.View
import Hence.Stable.View

namespace Hence.Stable.View
open World World.Execution
open DSL.Examples.Stable (Valid)
set_option maxRecDepth 12000
attribute [local irreducible] arg

variable {j : State} {f : Frame} {s : DSL.State} {q : Query}

def Query.charge (q : Query) (j : State) (f : Frame) :=
  entryCost q.method + q.cost (Pure.input f) (project j f.owner)

def Query.afterRead (q : Query) (j : State) (f : Frame) :=
  patch j f.owner (q.after (Pure.input f) (project j f.owner))

theorem noWrite (q : Query) (j : State) (f : Frame) : (q.afterRead j f).ledger = j.ledger := by
  have same : (patch j f.owner (project j f.owner)).ledger = j.ledger :=
    congrArg (·.ledger) (patch_project j f.owner)
  cases q <;> exact same

def Query.receipt (q : Query) (j : State) (f : Frame) (n : Nat) : Outcome :=
  if f.gas < q.charge j f then ⟨j,.exception,0,[]⟩
  else ⟨q.afterRead j f,.returned (EVM.write 32 n),f.gas-q.charge j f,[]⟩

theorem returned (native : Calls.precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code) (free : Free j f)
    (ok : Decodes q.method (Pure.input f)) (rep : StorageRep (project j f.owner) s) :
    run j f = some (q.receipt j f (q.value (Pure.input f) s)) := by
  let p := beginBody j f q.method
  let n := q.value (Pure.input f) s
  let st := project j f.owner
  let cost := q.cost (Pure.input f) st
  let after := q.after (Pure.input f) st
  have path := reads (context j f) rep ok
  have pre := enter installed free ok
  have path' : EVM.Storage.Plain (image p) (Pure.input p.env) (context p.journal p.env)
      p.cpu (project p.journal p.env.owner) cost (reply n) after := by
    rw [show image p = code from installed]
    exact path
  simp only [run,native,Bool.false_eq_true,↓reduceIte,Query.receipt]
  by_cases hcost : f.gas < q.charge j f
  · rw [ite_eq_left hcost]
    have low := hcost
    change f.gas < entryCost q.method + cost at low
    by_cases h : f.gas < entryCost q.method
    · exact pre.2 h
    exact pre.1 (Nat.le_of_not_gt h) j _
      (storage_short path' (by change f.gas - entryCost q.method < cost; omega) j)
  · rw [ite_eq_right hcost]
    have funds := hcost
    change ¬f.gas < entryCost q.method + cost at funds
    let endp := applyStorage p cost (reply n) after
    have seg := Path.storage path' (by change cost ≤ f.gas - entryCost q.method; omega)
    have done := halt_pure (p := endp) (revert := false) (cost := 0)
      (data := EVM.write 32 n) (by
        rw [show image endp = code from installed]
        exact last _ _) (Nat.zero_le _)
    have final := (pre.1 (by omega)).trans seg j _ (halt done j)
    have gas : endp.env.gas - 0 = f.gas - (entryCost q.method + cost) := by
      change f.gas - entryCost q.method - cost - 0 = _
      rw [Nat.sub_zero,Nat.sub_sub]
    rw [gas] at final
    exact final

def Query.admits (q : Query) (s : DSL.State) (f : Frame) :=
  DSL.Examples.Stable.admits (Stable.method q.method).name
    {args := arguments (Pure.input f) q.method,sender := f.sender.val,read := s,static := f.readOnly} []

theorem exactResult (h : Valid s) (rep : StorageRep (project j f.owner) s)
    (ok : Decodes q.method (Pure.input f)) (out : DSL.Outcome) (t : DSL.State) :
    q.admits s f out t ↔ out = {result := .success (q.value (Pure.input f) s)} ∧ t = s := by
  exact DSL.Contract.wordView DSL.Examples.Stable.checked
    (m := Stable.method q.method)
    (ctx := {args := arguments (Pure.input f) q.method,sender := f.sender.val, read := s,static := f.readOnly})
    (by cases q <;> rfl) (by cases q <;> rfl) (by cases q <;> decide +kernel)
    ok.2.2 f.sender.isLt h.1 (by cases q <;> rfl) (fits rep ok) out t

/-- The same n is the unique mathematical result and the word returned by
    the installed runtime. The only permitted ledger change on reads is none.
    Slot warmth and frame gas are explicit. -/
theorem certified (native : Calls.precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code) (free : Free j f)
    (h : Valid s) (rep : StorageRep (project j f.owner) s)
    (ok : Decodes q.method (Pure.input f)) :
    ∃ n, (Stable.method q.method).output.fits n = true ∧ n < 2^256 ∧
      (∀ out t, q.admits s f out t ↔ out = {result := .success n} ∧ t = s) ∧
      run j f = some (q.receipt j f n) ∧ (q.receipt j f n).pending.ledger = j.ledger := by
  refine ⟨q.value (Pure.input f) s,fits rep ok,?_,exactResult h rep ok,
    returned native installed free ok rep,?_⟩
  · have fit := fits rep ok
    generalize (Stable.method q.method).output = ty at fit
    cases ty <;> simp [DSL.Ty.fits] at fit <;> omega
  · unfold Query.receipt
    split
    · rfl
    · exact noWrite q j f

end Hence.Stable.View
