import FormalEVM.DSL.Pure

namespace FormalEVM.DSL

/-- The natural number denoted by a uint view is its only result whenever
    it fits its ABI type. A view cannot change a single mathematical key. -/
theorem Contract.uintView {c : Contract} {m : Method} {ctx : Context} {n : Nat}
    (valid : c.valid = true) (found : c.method m.name = some m)
    (pure : m.body = []) (output : m.output = .uint) (accepted : m.toSignature.accepts ctx.args = true)
    (user : ctx.sender < 2^160) (initial : c.invariant ctx.read)
    (eval : m.result.eval {ctx with responses := []} = some n) (fit : n < 2^256)
    (out : Outcome) (next : State) :
    c.admits m.name ctx [] out next ↔ out = {result := .success n} ∧ next = ctx.read := by
  rw [Contract.admits_pure_iff valid found pure accepted (by simp [Ty.fits,user]) initial]
  simp [Method.outputValue,output,Expr.output,eval,Ty.fits,fit,Outcome.ofValue]

end FormalEVM.DSL
