import FormalEVM.V1.View

namespace FormalEVM.V1.View
open World World.Execution
open DSL.Examples.V1 (Reachable)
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
  cases q <;> try exact same
  simp only [Query.afterRead, Query.after]
  split <;> exact same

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
  obtain ⟨pc,exit,path⟩ := reads (Pure.input f) (context j f) rep q
  have pre := enter installed free ok
  have path' : EVM.Storage.Plain (image p) (Pure.input p.env) (context p.journal p.env)
      p.cpu (project p.journal p.env.owner) cost (reply pc n) after := by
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
    let endp := applyStorage p cost (reply pc n) after
    have seg := Path.storage path' (by change cost ≤ f.gas - entryCost q.method; omega)
    have done := halt_pure (p := endp) (revert := false) (cost := 0)
      (data := EVM.write 32 n) (by
        rw [show image endp = code from installed]
        exact last _ _ _ exit) (Nat.zero_le _)
    have final := (pre.1 (by omega)).trans seg j _ (halt done j)
    have gas : endp.env.gas - 0 = f.gas - (entryCost q.method + cost) := by
      change f.gas - entryCost q.method - cost - 0 = _
      rw [Nat.sub_zero,Nat.sub_sub]
    rw [gas] at final
    exact final

def Query.admits (q : Query) (s : DSL.State) (f : Frame) :=
  DSL.Examples.V1.admits (V1.method q.method).name
    {args := arguments (Pure.input f) q.method,sender := f.sender.val,read := s,static := f.readOnly} []

theorem exactResult (h : Reachable s) (rep : StorageRep (project j f.owner) s)
    (ok : Decodes q.method (Pure.input f)) (out : DSL.Outcome) (t : DSL.State) :
    q.admits s f out t ↔ out = {result := .success (q.value (Pure.input f) s)} ∧ t = s := by
  cases q with
  | a => exact reservesA_success h f.sender.isLt (Nat.lt_trans rep.a (by decide))
  | b => exact reservesB_success h f.sender.isLt (Nat.lt_trans rep.b (by decide))
  | shares => exact totalShares_iff h f.sender.isLt
  | units =>
    have addr : arg (Pure.input f) 4 >>> 160 = 0 := (clean_iff _ _).mp ok.2.2 rfl
    rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff_lt (by decide)] at addr
    exact balanceOf_iff h f.sender.isLt addr

/-- The same n is the unique mathematical result and the word returned by
    the installed runtime. The only permitted ledger change on reads is none.
    Slot warmth and frame gas are explicit. -/
theorem certified (native : Calls.precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code) (free : Free j f)
    (h : Reachable s) (rep : StorageRep (project j f.owner) s)
    (ok : Decodes q.method (Pure.input f)) :
    ∃ n, (V1.method q.method).output = .uint ∧ n < 2^256 ∧
      (∀ out t, q.admits s f out t ↔ out = {result := .success n} ∧ t = s) ∧
      run j f = some (q.receipt j f n) ∧ (q.receipt j f n).pending.ledger = j.ledger := by
  refine ⟨q.value (Pure.input f) s,by cases q <;> rfl,?_,exactResult h rep ok,
    returned native installed free ok rep,?_⟩
  · cases q with
    | a => exact Nat.lt_trans rep.a (by decide)
    | b => exact Nat.lt_trans rep.b (by decide)
    | shares => exact Nat.lt_trans rep.shares (by decide)
    | units => exact units_fit h _
  · unfold Query.receipt
    split
    · rfl
    · exact noWrite q j f

end FormalEVM.V1.View
