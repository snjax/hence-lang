import FormalEVM.DSL.Semantics

namespace FormalEVM.DSL

/-- The unique public outcome of an expression-only method. -/
def Outcome.ofValue : Option Nat → Outcome
  | some n => {result := .success n}
  | none => {result := .failure .empty}

theorem Equations.nil_iff {a b : State} : Equations [] a b ↔ b = a := by
  constructor
  · intro h
    exact funext fun k => h.frame (by simp)
  · rintro rfl k
    simp [equation, Equation.holds]

theorem Method.execute_pure {m : Method} {ctx : Context} (hbody : m.body = [])
    (hargs : m.toSignature.accepts ctx.args = true) :
    m.execute ctx [] =
      some ⟨Outcome.ofValue (m.outputValue {ctx with responses := []}), []⟩ := by
  simp [Method.execute, hbody, hargs, Frame.close, underfunded, Outcome.ofValue]
  cases m.outputValue {ctx with responses := []} <;> rfl

theorem Contract.admits_pure_iff
    {contract : Contract} {name : String} {m : Method} {ctx : Context} {out : Outcome} {next : State}
    (hvalid : contract.valid = true) (hlookup : contract.method name = some m)
    (hbody : m.body = []) (hargs : m.toSignature.accepts ctx.args = true)
    (hsender : Ty.address.fits ctx.sender = true) (hstate : contract.invariant ctx.read) :
    contract.admits name ctx [] out next ↔
      out = Outcome.ofValue (m.outputValue {ctx with responses := []}) ∧ next = ctx.read := by
  simp [Contract.admits, hvalid, hlookup, hsender, hstate, Method.execute_pure hbody hargs]
  cases m.outputValue {ctx with responses := []} <;>
    simp [Outcome.ofValue, Plan.realizes, Equations.nil_iff, eq_comm]
  grind

theorem Contract.stateless_invariant {contract : Contract}
    (haddresses : contract.addresses = []) (hinv : contract.invariants = []) (s : State) :
    contract.invariant s := by
  simp [invariant,haddresses,hinv]

theorem Contract.stateless_pure_iff
    {contract : Contract} {name : String} {m : Method} {ctx : Context} {out : Outcome} {next : State}
    (hvalid : contract.valid = true) (hlookup : contract.method name = some m)
    (hbody : m.body = []) (hargs : m.toSignature.accepts ctx.args = true)
    (hsender : Ty.address.fits ctx.sender = true) (haddresses : contract.addresses = [])
    (hinv : contract.invariants = []) :
    contract.admits name ctx [] out next ↔
      out = Outcome.ofValue (m.outputValue {ctx with responses := []}) ∧ next = ctx.read :=
  admits_pure_iff hvalid hlookup hbody hargs hsender (stateless_invariant haddresses hinv _)

theorem Contract.pure_exists {contract : Contract} {name : String} {m : Method} {ctx : Context}
    (hvalid : contract.valid = true) (hlookup : contract.method name = some m)
    (hbody : m.body = []) (hargs : m.toSignature.accepts ctx.args = true)
    (hsender : Ty.address.fits ctx.sender = true) (hstate : contract.invariant ctx.read) :
    contract.admits name ctx [] (Outcome.ofValue (m.outputValue {ctx with responses := []})) ctx.read :=
  (admits_pure_iff hvalid hlookup hbody hargs hsender hstate).mpr ⟨rfl,rfl⟩

theorem Contract.pure_unique
    {contract : Contract} {name : String} {m : Method} {ctx : Context} {o₁ o₂ : Outcome} {a b : State}
    (hlookup : contract.method name = some m) (hbody : m.body = [])
    (hargs : m.toSignature.accepts ctx.args = true)
    (first : contract.admits name ctx [] o₁ a) (second : contract.admits name ctx [] o₂ b) :
    o₁ = o₂ ∧ a = b := by
  have lhs := (admits_pure_iff first.1 hlookup hbody hargs first.2.1 first.2.2.1).mp first
  have rhs := (admits_pure_iff first.1 hlookup hbody hargs first.2.1 first.2.2.1).mp second
  exact ⟨lhs.1.trans rhs.1.symm, lhs.2.trans rhs.2.symm⟩

end FormalEVM.DSL
