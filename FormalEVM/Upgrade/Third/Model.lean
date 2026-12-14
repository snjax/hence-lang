import FormalEVM.Upgrade.Third.Dispatch

namespace FormalEVM.Upgrade.Third
open EVM World.Examples.Quota
set_option maxRecDepth 5000

abbrev remaining (owner : Nat) := DSL.Key.field "remaining" owner
abbrev reported (owner : Nat) := DSL.Key.field "spentMilli" owner

/-- The independent V3 state. Old counter keys have no meaning in this schema. -/
def remap (s : DSL.State) : DSL.State
  | .scalar "admin" => s admin
  | .field "remaining" a => s (limit a) - s (used a)
  | .field "spentMilli" a => s (used a) * 1000
  | _ => 0

theorem amounts (s : DSL.State) (a : Nat) :
    remap s (remaining a) = s (limit a) - s (used a) ∧
    remap s (reported a) = s (used a)*1000 := ⟨rfl,rfl⟩

variable {s t : DSL.State} {e : Storage.Env} {i : Input} {a n : Nat}

theorem entitlement (valid : protocol.invariant s) (addr : a < 2^160) :
    remap s (remaining a) * 1000 + remap s (reported a) = s (limit a) * 1000 := by
  rw [(amounts s a).1,(amounts s a).2]
  have h := (invariant.mp valid).2.2.1 _ addr
  omega

theorem migratedInvariant (valid : protocol.invariant s) :
    reporting.invariant (remap s) := by
  have adm : remap s admin < 2^160 := (invariant.mp valid).1
  have ok (a : Nat) (addr : a < 2^160) :
      remap s (remaining a)*1000 + remap s (reported a) ≤ 10^24*1000 := by
    rw [entitlement valid addr]
    exact Nat.mul_le_mul_right _ ((invariant.mp valid).2.1 _ addr)
  simpa [reporting,DSL.Examples.QuotaReport,DSL.Contract.invariant,DSL.Invariant.holdsAt,
    DSL.Expr.eval,DSL.Ty.fits,remaining,reported,admin] using And.intro adm ok

/-- The old and new grants allow exactly the same requests. -/
theorem canSpend (valid : protocol.invariant s) (active : s version = 2) (env : e.Valid)
    (i : Input) :
    Allowed s e i .consume ↔
      arg i 0 ≤ remap s (remaining e.caller) ∧ e.static = false := by
  rw [Allowed,active,(amounts _ _).1]
  have h := (invariant.mp valid).2.2.1 _ env.1
  cases e.static <;> simp <;> omega

def debits (a n : Nat) : List DSL.Update :=
  [.debit (remaining a) n,.credit (reported a) (n*1000)]

/-- One physical counter increase implements two independent mathematical effects. -/
theorem spendRemap (funds : s (used a) + n ≤ s (limit a)) :
    DSL.Equations (debits a n) (remap s)
      (remap (DSL.replace s (used a) (s (used a)+n))) := by
  intro k
  by_cases h : k = remaining a
  · subst k
    simp [debits,DSL.Equation.holds,DSL.equation,DSL.Update.target,
      remaining,reported,remap,DSL.replace,used,limit]
    simp only [used,limit] at funds
    omega
  by_cases g : k = reported a
  · subst k
    simp [debits,DSL.Equation.holds,DSL.equation,DSL.Update.target,
      remaining,reported,remap,DSL.replace,used]
    omega
  rw [DSL.equation_untouched (by simp [debits,DSL.Update.target,Ne.symm h,Ne.symm g])]
  simp only [DSL.Equation.holds,Nat.zero_le, true_and,Nat.add_zero]
  cases k with
  | scalar f =>
    by_cases x : f = "admin"
    · subst f; rfl
    · simp [remap,x]
  | relation => rfl
  | field f b =>
    by_cases x : f = "remaining"
    · subst f
      have neq : a ≠ b := fun eq => h (by rw [eq])
      simp [remap,DSL.replace,limit,used,neq]
    by_cases y : f = "spentMilli"
    · subst f
      have neq : a ≠ b := fun eq => g (by rw [eq])
      simp [remap,DSL.replace,used,neq]
    · simp [remap,x,y]

abbrev spend := reporting.methods[0]'(by decide +kernel)
abbrev readGrant := reporting.methods[1]'(by decide +kernel)
abbrev readReport := reporting.methods[2]'(by decide +kernel)

def planV3 (e : Storage.Env) (s : DSL.State) (n : Nat) : DSL.Plan :=
  if n ≤ s (remaining e.caller) then
    if e.static then blocked
    else {result := .success 0,updates := debits e.caller n}
  else denied

theorem spendExecV3 (e : Storage.Env) (s : DSL.State) (amount : n < 2^256) :
    spend.execute {args := [n],sender := e.caller,read := s,static := e.static} [] =
      some (planV3 e s n) := by
  simp [spend,reporting,DSL.Examples.QuotaReport,DSL.Method.execute,
    DSL.Signature.accepts,DSL.Ty.fits,amount,List.foldlM,DSL.Frame.step,DSL.Frame.apply,
    DSL.enabled, DSL.Expr.eval, DSL.Failure.fromNotice,planV3,remaining]
  by_cases funds : n ≤ s (.field "remaining" e.caller)
  · have yes : ¬s (.field "remaining" e.caller) < n := Nat.not_lt.mpr funds
    cases e.static <;> simp [funds,yes,DSL.Frame.fail,DSL.Frame.close,DSL.Expr.key,
      DSL.Expr.eval,DSL.Change.update,DSL.Method.outputValue,DSL.Expr.output,
      DSL.Ty.fits,DSL.underfunded,DSL.Equation.underfunded,DSL.equation,
      DSL.Update.target,blocked,debits,remaining,reported]
  · simp [funds]; rfl

def ctx (s : DSL.State) (e : Storage.Env) (args : List Nat) : DSL.Context :=
  {args,sender := e.caller,read := s,static := e.static}

theorem readV3 (valid : protocol.invariant s) (env : e.Valid) (addr : a < 2^160) :
    reporting.admits "available" (ctx (remap s) e [a]) []
      ⟨.success (s (limit a) - s (used a)),[]⟩ (remap s) := by
  have cap := (invariant.mp valid).2.1 _ addr
  have fit : remap s (remaining a) < 2^256 := by rw [(amounts s a).1]; omega
  refine ⟨DSL.Examples.QuotaReport.checked,by simp [ctx,DSL.Ty.fits,env.1],
    migratedInvariant valid,?_⟩
  rw [show reporting.method "available" = some readGrant by rfl]
  refine ⟨{result := .success (remap s (remaining a))},?_,rfl,?_,migratedInvariant valid⟩
  · simp only [remaining] at fit
    simp [ctx,readGrant,reporting,DSL.Examples.QuotaReport,DSL.Method.execute,
      DSL.Signature.accepts,DSL.Ty.fits,addr,DSL.Frame.close,DSL.Method.outputValue,
      DSL.Expr.output,DSL.Expr.eval,DSL.underfunded,remaining,fit]
  · exact fun _ => ⟨Nat.zero_le _,rfl⟩

theorem reportV3 (valid : protocol.invariant s) (env : e.Valid) (addr : a < 2^160) :
    reporting.admits "spentMilli" (ctx (remap s) e [a]) []
      ⟨.success (s (used a)*1000),[]⟩ (remap s) := by
  have cap := (invariant.mp valid).2.1 _ addr
  have diff := (invariant.mp valid).2.2.1 _ addr
  have fit : remap s (reported a) < 2^256 := by rw [(amounts s a).2]; omega
  refine ⟨DSL.Examples.QuotaReport.checked,by simp [ctx,DSL.Ty.fits,env.1],
    migratedInvariant valid,?_⟩
  rw [show reporting.method "spentMilli" = some readReport by rfl]
  refine ⟨{result := .success (remap s (reported a))},?_,rfl,?_,migratedInvariant valid⟩
  · simp only [reported] at fit
    simp [ctx,readReport,reporting,DSL.Examples.QuotaReport,DSL.Method.execute,
      DSL.Signature.accepts,DSL.Ty.fits,addr,DSL.Frame.close,DSL.Method.outputValue,
      DSL.Expr.output,DSL.Expr.eval,DSL.underfunded,reported,fit]
  · exact fun _ => ⟨Nat.zero_le _,rfl⟩

theorem consumeV3 (valid : protocol.invariant s) (env : e.Valid) (active : s version = 2)
    (fit : n < 2^256) :
    reporting.admits "consume" (ctx (remap s) e [n]) []
      (spendPlan e s n).toOutcome
      (if n ≤ remap s (remaining e.caller) ∧ e.static = false then
        remap (DSL.replace s (used e.caller) (s (used e.caller)+n)) else remap s) := by
  refine ⟨DSL.Examples.QuotaReport.checked,by simp [ctx,DSL.Ty.fits,env.1],
    migratedInvariant valid,?_⟩
  rw [show reporting.method "consume" = some spend by rfl]
  refine ⟨_,spendExecV3 e (remap s) fit,?_⟩
  have enough : n ≤ remap s (remaining e.caller) ↔
      s (used e.caller) + n ≤ s (limit e.caller) := by
    rw [(amounts _ _).1]
    have h := (invariant.mp valid).2.2.1 _ env.1
    omega
  simp only [spendPlan,planV3,enough,active,true_and]
  by_cases ok : s (used e.caller) + n ≤ s (limit e.caller)
  · cases w : e.static
    · simp only [ok,↓reduceIte,Bool.false_eq_true,and_self]
      exact ⟨trivial,spendRemap ok,migratedInvariant (spendInvariant valid ok)⟩
    · simp [ok,blocked,DSL.Plan.realizes,ctx]
  · simp [ok,denied,DSL.Plan.realizes,ctx]

theorem rebaseV3 (valid : protocol.invariant s) (env : e.Valid) (active : s version = 2)
    (auth : e.caller = s admin) (w : e.static = false) :
    migration.admits "rebase" (ctx s e []) [] ⟨.success 0,[]⟩ (DSL.replace s version 3) := by
  have invariant3 (t : DSL.State) (addr : t admin < 2^160) (v : t version ≤ 3) :
      migration.invariant t := by
    simp [migration,DSL.Examples.QuotaRebase,DSL.Contract.invariant,DSL.Invariant.holdsAt,
      DSL.Expr.eval,DSL.Ty.fits,admin,version] at addr v ⊢
    exact ⟨addr,v⟩
  have addr := (invariant.mp valid).1
  refine ⟨DSL.Examples.QuotaRebase.checked,by simp [ctx,DSL.Ty.fits,env.1],
    invariant3 s addr (by omega),?_⟩
  rw [show migration.method "rebase" = some Request.rebase.methodOf by rfl]
  refine ⟨{result := .success 0,updates := [.assign version 3]},?_,rfl,setEquations _ _ _,
    invariant3 (DSL.replace s version 3) addr (by simp [DSL.replace])⟩
  simp only [admin,version] at active auth
  simp [ctx,w,Request.methodOf,migration,DSL.Examples.QuotaRebase,DSL.Method.execute,
    DSL.Signature.accepts,DSL.Ty.fits,List.foldlM,DSL.Frame.step,DSL.Frame.apply,DSL.enabled,
    DSL.Expr.eval,active,auth,version]
  exact ⟨rfl,rfl⟩

end FormalEVM.Upgrade.Third
