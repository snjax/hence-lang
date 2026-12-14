import FormalEVM.DSL.Exchange.State

namespace FormalEVM.DSL.Exchange

def installed (s : State) (creator asset : Nat) : State :=
  let s := replace s (.scalar "factory") creator
  let s := replace s (.scalar "token") asset
  let s := replace s (.scalar "tokenName") LP.nameWord
  let s := replace s (.scalar "tokenSymbol") LP.symbolWord
  replace s (.scalar "tokenDecimals") 18

def setupResult (s : State) (creator asset : Nat) (static : Bool) : Outcome × State :=
  if factory s = 0 ∧ token s = 0 ∧ asset ≠ 0 then
    if static then LP.failed .staticViolation s
    else (⟨.success 0,[]⟩,installed s creator asset)
  else LP.failed .empty s

variable {s t : State} {creator asset : Nat} {static : Bool} {out : Outcome}

theorem Valid.installed (h : Valid s) (sender : creator < 2^160)
    (address : asset < 2^160) (nz : asset ≠ 0) :
    Valid (Exchange.installed s creator asset) :=
  ⟨⟨h.lp.issued,h.lp.fits,h.lp.limits⟩,sender,address,h.metadata.self,
   (ite_eq_right nz).symm,(ite_eq_right nz).symm,(ite_eq_right nz).symm⟩

theorem installed_ledger (s : State) (creator asset : Nat) :
    LP.supply (installed s creator asset) = LP.supply s ∧
    LP.balance (installed s creator asset) = LP.balance s ∧
    LP.allowance (installed s creator asset) = LP.allowance s := ⟨rfl,rfl,rfl⟩

private def writes (creator asset : Nat) : List Update :=
  [.assign (.scalar "factory") creator,.assign (.scalar "token") asset,
   .assign (.scalar "tokenName") LP.nameWord,.assign (.scalar "tokenSymbol") LP.symbolWord,
   .assign (.scalar "tokenDecimals") 18]

private theorem unique :
    Equations (writes creator asset) s t ↔ t = installed s creator asset := by
  have eq (k : Key) : (equation k (writes creator asset)).holds (s k) (t k) ↔
      t k = installed s creator asset k := by
    by_cases a : .scalar "factory" = k
    · subst k; simp [writes,equation,Update.target,Equation.holds,installed,replace]
    by_cases b : .scalar "token" = k
    · subst k; simp [writes,equation,Update.target,Equation.holds,installed,replace]
    by_cases c : .scalar "tokenName" = k
    · subst k; simp [writes,equation,Update.target,Equation.holds,installed,replace]
    by_cases d : .scalar "tokenSymbol" = k
    · subst k; simp [writes,equation,Update.target,Equation.holds,installed,replace]
    by_cases e : .scalar "tokenDecimals" = k
    · subst k; simp [writes,equation,Update.target,Equation.holds,installed,replace]
    simp [writes,equation,Update.target,Equation.holds,installed,replace,a,b,c,d,e]
  exact ⟨fun h => funext fun k => (eq k).mp (h k),fun h k => (eq k).mpr (congrFun h k)⟩

private theorem covered (s : State) (creator asset : Nat) :
    underfunded s (writes creator asset) = false := rfl

set_option maxHeartbeats 2000000 in
theorem setup_iff (h : Valid s) (sender : creator < 2^160) (address : asset < 2^160) :
    contract.admits "setup" {sender := creator,args := [asset],read := s,static} [] out t ↔
    (out,t) = setupResult s creator asset static := by
  have lookup : contract.method "setup" = some setup := rfl
  simp [Contract.admits,valid,Ty.fits,sender,h.pre,lookup,setup,
    Method.execute,Signature.accepts,address,List.foldlM,Frame.step,Frame.apply,
    enabled,Expr.eval,Failure.fromNotice,setupResult,factory,token]
  by_cases a : s (.scalar "factory") = 0
  · by_cases b : s (.scalar "token") = 0
    · by_cases c : asset = 0
      · simp [a,b,c,Frame.fail,Frame.close,Plan.realizes,LP.failed] <;> grind
      have post := (h.installed sender address c).pre
      have funded := covered s creator asset
      have eq := @unique s t creator asset
      unfold writes at funded eq
      cases static <;>
        simp [a,b,c,Frame.fail,Frame.close,Expr.key,Expr.eval,Change.update,Method.outputValue,
          Expr.output,Ty.fits,funded,Plan.realizes,LP.failed,eq] <;> grind
    · simp [a,b,Frame.fail,Frame.close,Plan.realizes,LP.failed] <;> grind
  · simp [a,Frame.fail,Frame.close,Plan.realizes,LP.failed] <;> grind

theorem no_second_setup (s : State) {creator asset : Nat} (nz : asset ≠ 0)
    (creator' asset' : Nat) (static : Bool) :
    setupResult (installed s creator asset) creator' asset' static =
      LP.failed .empty (installed s creator asset) := by
  have tok : token (installed s creator asset) = asset := rfl
  simp [setupResult,tok,nz]

end FormalEVM.DSL.Exchange
