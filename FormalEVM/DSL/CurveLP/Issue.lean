import FormalEVM.DSL.CurveLP.State

namespace FormalEVM.DSL.CurveLP

def assignResult (s : State) (caller to : Nat) (static : Bool) : Outcome × State :=
  if caller ≠ minter s then LP.failed .empty s
  else if static then LP.failed .staticViolation s
  else (⟨.success 0,[]⟩,appoint s to)

def mintResult (s : State) (caller to n : Nat) (static : Bool) : Outcome × State :=
  if caller ≠ minter s ∨ to = 0 ∨ 2^256 ≤ LP.supply s + n then LP.failed .empty s
  else if static then LP.failed .staticViolation s
  else (LP.sent 0 to n,LP.mint s to n)

def burnResult (s : State) (caller fromAddr n : Nat) (static : Bool) : Outcome × State :=
  if caller ≠ minter s ∨ fromAddr = 0 ∨ LP.balance s fromAddr < n then LP.failed .empty s
  else if static then LP.failed .staticViolation s
  else (LP.sent fromAddr 0 n,LP.burn s fromAddr n)

variable {s t : State} {caller a n : Nat} {out : Outcome} {static : Bool}

theorem issuerEq (s : State) : s (.scalar "issuer") = minter s := rfl
theorem supplyEq (s : State) : s (.scalar "shares") = LP.supply s := rfl
theorem balanceEq (s : State) (a : Nat) : s (.field "units" a) = LP.balance s a := rfl

theorem updated {writes : List Update} {r : State} (post : Valid r)
    (h : (Equations writes s t ∧ LP.contract.invariant t) ↔ t = r) :
    (Equations writes s t ∧ contract.invariant t) ↔ t = r := by
  exact ⟨fun p => h.mp ⟨p.1,(invariant_iff.mp p.2).2⟩,
    fun eq => ⟨(h.mpr eq).1,eq.symm ▸ post.pre⟩⟩

private theorem changeIssuer (v : Valid s) (fits : a < 2^160) :
    (Equations [.assign (.scalar "issuer") a] s t ∧ contract.invariant t) ↔ t = appoint s a := by
  constructor
  · rintro ⟨eq,_⟩
    funext k
    by_cases same : Key.scalar "issuer" = k <;>
      simpa [equation,Equation.holds,Update.target,appoint,replace,same] using eq k
  · rintro rfl
    refine ⟨?_,(v.appoint fits).pre⟩
    intro k
    by_cases same : Key.scalar "issuer" = k <;>
      simp [equation,Equation.holds,Update.target,appoint,replace,same]

theorem set_minter_iff (v : Valid s) (sender : caller < 2^160) (target : a < 2^160) :
    contract.admits "set_minter" {sender := caller,args := [a],read := s,static} [] out t ↔
      (out,t) = assignResult s caller a static := by
  have lookup : contract.method "set_minter" = some reassign := rfl
  by_cases admin : caller = minter s <;> cases static <;>
    simp [Contract.admits,valid,v.pre,lookup,reassign,onlyIssuer,Method.execute,
      Signature.accepts,Ty.fits,sender,target,List.foldlM,Frame.step,Frame.apply,enabled,
      Expr.eval,Failure.fromNotice,Frame.fail,Frame.close,Expr.key,Change.update,
      Method.outputValue,Expr.output,Plan.realizes,LP.failed,underfunded,equation,
      Equation.underfunded,Update.target,assignResult,issuerEq,admin,v.issuer,changeIssuer v target] <;>
    simp [eq_comm]

set_option maxHeartbeats 2000000
theorem mint_iff (v : Valid s) (sender : caller < 2^160) (target : a < 2^160)
    (word : n < 2^256) :
    contract.admits "mint" {sender := caller,args := [a,n],read := s,static} [] out t ↔
      (out,t) = mintResult s caller a n static := by
  have lookup : contract.method "mint" = some (issue true) := rfl
  simp [Contract.admits,valid,v.pre,lookup,issue,onlyIssuer,Method.execute,Signature.accepts,
    Ty.fits,sender,target,word,List.foldlM,Frame.step,Frame.apply,enabled,Expr.eval,
    Failure.fromNotice,LP.log,wireArgs,Expr.output,mintResult,issuerEq,supplyEq]
  by_cases admin : caller = minter s
  case neg => simp [admin,Frame.fail,Frame.close,Plan.realizes,LP.failed] <;> simp [eq_comm]
  by_cases zero : a = 0
  case pos => simp [admin,zero,Frame.fail,Frame.close,Plan.realizes,LP.failed] <;> simp [eq_comm]
  by_cases room : LP.supply s + n < 2^256
  case neg => simp [admin,zero,room,Nat.le_of_not_gt room,Frame.fail,Frame.close,Plan.realizes,
    LP.failed] <;> simp [eq_comm]
  have success := updated (v.mint a room) (LP.mint_eq (t := t) v.lp room)
  cases static <;>
    simp [admin,zero,room,Nat.not_le_of_lt room,Frame.fail,Frame.close,Plan.realizes,LP.failed,
      LP.sent,Expr.eval,Expr.key,Change.update,Method.outputValue,Expr.output,Ty.fits,
      underfunded,equation,Equation.underfunded,Update.target,success] <;> simp [eq_comm]

theorem burnFrom_iff (v : Valid s) (sender : caller < 2^160) (target : a < 2^160)
    (word : n < 2^256) :
    contract.admits "burnFrom" {sender := caller,args := [a,n],read := s,static} [] out t ↔
      (out,t) = burnResult s caller a n static := by
  have lookup : contract.method "burnFrom" = some (issue false) := rfl
  simp [Contract.admits,valid,v.pre,lookup,issue,onlyIssuer,Method.execute,Signature.accepts,
    Ty.fits,sender,target,word,List.foldlM,Frame.step,Frame.apply,enabled,Expr.eval,
    Failure.fromNotice,LP.log,wireArgs,Expr.output,burnResult,issuerEq,balanceEq]
  by_cases admin : caller = minter s
  case neg => simp [admin,Frame.fail,Frame.close,Plan.realizes,LP.failed] <;> simp [eq_comm]
  by_cases zero : a = 0
  case pos => simp [admin,zero,Frame.fail,Frame.close,Plan.realizes,LP.failed] <;> simp [eq_comm]
  by_cases funds : n ≤ LP.balance s a
  case neg => simp [admin,zero,funds,Nat.lt_of_not_ge funds,Frame.fail,Frame.close,
    Plan.realizes,LP.failed] <;> simp [eq_comm]
  have success := updated (v.burn funds) ((LP.burn_eq (t := t) v.lp).trans
    (and_iff_right funds))
  have total : n ≤ LP.supply s := Nat.le_trans funds (v.lp.issued.bound a)
  cases static <;>
    simp [admin,zero,funds,Nat.not_lt_of_ge funds,Frame.fail,Frame.close,Plan.realizes,LP.failed,
      LP.sent,Expr.eval,Expr.key,Change.update,Method.outputValue,Expr.output,Ty.fits,
      underfunded,equation,Equation.underfunded,Update.target,success,balanceEq,supplyEq,
      Nat.not_lt_of_ge total] <;> simp [eq_comm]

end FormalEVM.DSL.CurveLP
