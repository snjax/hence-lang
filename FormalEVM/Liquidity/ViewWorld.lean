import FormalEVM.DSL.Pure
import FormalEVM.Liquidity.View

namespace FormalEVM.Liquidity.View
open World World.Execution
open DSL.Examples.Liquidity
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
    (ok : Decodes q.method (Pure.input f)) (h : Bounds s)
    (rep : Represents (project j f.owner) s) :
    run j f = some (q.receipt j f (q.value (Pure.input f) s)) := by
  let p := beginBody j f q.method
  let n := q.value (Pure.input f) s
  let st := project j f.owner
  let cost := q.cost (Pure.input f) st
  let after := q.after (Pure.input f) st
  have path := reads (Pure.input f) (context j f) rep h ok
  have pre := enter installed free ok
  have path' : EVM.Storage.Plain (image p) (Pure.input p.env) (context p.journal p.env)
      p.cpu (project p.journal p.env.owner) cost (reply 152 n) after := by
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
    let endp := applyStorage p cost (reply 152 n) after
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
  DSL.Examples.Liquidity.admits (Liquidity.method q.method).name
    {args := arguments (Pure.input f) q.method,sender := f.sender.val,read := s,static := f.readOnly} []

theorem fits (h : Bounds s) (q : Query) (i : EVM.Input) : q.value i s < 2^256 := by
  cases q with
  | a => exact Nat.lt_of_le_of_lt h.a (by decide)
  | b => exact Nat.lt_of_le_of_lt h.b (by decide)
  | shares => exact Nat.lt_of_le_of_lt h.shares (by decide)
  | units => exact Nat.lt_of_le_of_lt (Nat.le_trans (h.valid.limit (arg i 4)) h.shares) (by decide)

theorem exactResult (h : Bounds s) (ok : Decodes q.method (Pure.input f))
    (out : DSL.Outcome) (t : DSL.State) :
    q.admits s f out t ↔ out = {result := .success (q.value (Pure.input f) s)} ∧ t = s := by
  let m := Liquidity.method q.method
  let i := Pure.input f
  let ctx : DSL.Context :=
    {args := arguments i q.method,sender := f.sender.val,read := s,static := f.readOnly}
  have look : DSL.Examples.Liquidity.method m.name = some m := by cases q <;> rfl
  have body : m.body = [] := by cases q <;> rfl
  have user : DSL.Ty.address.fits ctx.sender = true := by
    change DSL.Ty.address.fits f.sender.val = true
    simp [DSL.Ty.fits, f.sender.isLt]
  have eval : m.result.eval {ctx with responses := []} = some (q.value i s) := by cases q <;> rfl
  have ty : m.output = .uint := by cases q <;> rfl
  change DSL.Examples.Liquidity.admits m.name ctx [] out t ↔ _
  rw [DSL.Contract.admits_pure_iff DSL.Examples.Liquidity.checked look body ok.2.2 user h.valid.invariant]
  simp [DSL.Method.outputValue,DSL.Expr.output,ty,eval,DSL.Ty.fits,
    fits h q i,DSL.Outcome.ofValue]
  rfl

theorem certified (native : Calls.precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code) (free : Free j f)
    (h : Bounds s) (rep : Represents (project j f.owner) s)
    (ok : Decodes q.method (Pure.input f)) :
    ∃ n, (Liquidity.method q.method).output = .uint ∧ n < 2^256 ∧
      (∀ out t, q.admits s f out t ↔ out = {result := .success n} ∧ t = s) ∧
      run j f = some (q.receipt j f n) ∧ (q.receipt j f n).pending.ledger = j.ledger := by
  refine ⟨q.value (Pure.input f) s,by cases q <;> rfl,fits h _ _,exactResult h ok,
    returned native installed free ok h rep,?_⟩
  unfold Query.receipt
  split
  · rfl
  · exact noWrite q j f

end FormalEVM.Liquidity.View
