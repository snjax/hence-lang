import FormalEVM.DSL.LP.State

namespace FormalEVM.DSL.LP

variable {s t : State} {owner spender src dst caller n : Nat}
  {static : Bool} {out : Outcome} {v : View}

theorem View.fits (v : View) (h : LP.Valid s) : v.value s < 2^256 := by
  cases v with
  | totalSupply => exact h.fits
  | balanceOf a => exact h.balance a
  | allowance a b => exact h.limits a b
  | _ => simp only [value]; decide

private theorem read_exec (h : Valid s) (args : v.Valid) (caller : Nat) (static : Bool) :
    ∃ m, contract.method v.method = some m ∧
      m.execute {sender := caller,args := v.args,read := s,static} [] =
        some {result := .success (v.value s)} := by
  have bound := v.fits h
  cases v <;> refine ⟨_,rfl,?_⟩ <;>
    simp [View.Valid,View.args,View.value,supply,balance,allowance] at args bound <;>
    simp [Method.execute,Signature.accepts,Ty.fits,View.args,View.value,read,
      Frame.close,underfunded,Method.outputValue,Expr.output,Expr.eval,
      supply,balance,allowance,nameWord,symbolWord] <;> grind

theorem view_iff (h : Valid s) (sender : caller < 2^160) (args : v.Valid) :
    contract.admits v.method {sender := caller,args := v.args,read := s,static} [] out t ↔
    out = ⟨.success (v.value s),[]⟩ ∧ t = s := by
  obtain ⟨m,look,run⟩ := read_exec h args caller static
  have frame : Equations [] s t ↔ t = s := by
    constructor
    · exact fun eq => funext fun k => eq.frame (by simp)
    · rintro rfl k; simp [equation,Equation.holds]
  have pre := invariant_iff.mpr h.issued
  simp [Contract.admits,valid,Ty.fits,sender,pre,look,run,Plan.realizes,frame]
  grind

private theorem covered (s : State) (src dst n : Nat) :
    underfunded s [.unknown (.field "units" src),.credit (.field "units" dst) n] = false := by
  by_cases same : src = dst <;>
    simp [underfunded,equation,Update.target,Equation.underfunded,same]
  simp [Ne.symm same]

private theorem coveredSpend (s : State) (src dst caller n : Nat) (h : n ≤ allowance s src caller) :
    underfunded s [.unknown (.field "units" src),.credit (.field "units" dst) n,
      .debit (.relation "limit" src caller) n] = false := by
  unfold allowance at h
  by_cases same : src = dst
  · subst dst
    simp [underfunded,equation,Update.target,Equation.underfunded,Nat.not_lt_of_ge h]
  · simp [underfunded,equation,Update.target,Equation.underfunded,same,Ne.symm same,Nat.not_lt_of_ge h]

set_option maxHeartbeats 1500000 in
theorem transfer_iff (h : Valid s) (sender : src < 2^160) (recipient : dst < 2^160)
    (fits : n < 2^256) :
    contract.admits "transfer" {sender := src,args := [dst,n],read := s,static} [] out t ↔
    (out,t) = sendResult s src dst n static := by
  have lookup : contract.method "transfer" = some transferMethod := rfl
  simp [Contract.admits,valid,invariant_iff.mpr h.issued,lookup,transferMethod,movement,log,
    Method.execute,Signature.accepts,Ty.fits,recipient,sender,fits,
    List.foldlM,Frame.step,Frame.apply,enabled,Expr.eval,Failure.fromNotice,
    wireArgs,Expr.output,sendResult,balance]
  by_cases funded : n ≤ s (.field "units" src)
  · cases static <;>
      simp [funded,Nat.not_lt_of_ge funded,Frame.fail,Frame.close,Expr.key,Expr.eval,
        Change.update,Method.outputValue,Expr.output,Ty.fits,covered,Plan.realizes,
        failed,sent,transfer_eq h funded] <;> simp [eq_comm]
  · simp [funded,Nat.lt_of_not_ge funded,Frame.fail,Frame.close,Plan.realizes,failed] <;> simp [eq_comm]

theorem approve_iff (h : Valid s) (sender : owner < 2^160) (recipient : spender < 2^160)
    (fits : n < 2^256) :
    contract.admits "approve" {sender := owner,args := [spender,n],read := s,static} [] out t ↔
      (out,t) = approveResult s owner spender n static := by
  have lookup : contract.method "approve" = some approveMethod := rfl
  cases static <;>
    simp [Contract.admits,valid,invariant_iff.mpr h.issued,lookup,approveMethod,log,
      Method.execute,Signature.accepts,Ty.fits,recipient,sender,fits,
      List.foldlM,Frame.step,Frame.apply,enabled,Expr.eval,
      wireArgs,Expr.output,approveResult,Frame.fail,Frame.close,Expr.key,Change.update,
      Method.outputValue,Plan.realizes,failed,underfunded,equation,Equation.underfunded,
      Update.target,approve_eq h fits] <;> simp [eq_comm]

set_option maxHeartbeats 2000000 in
theorem transferFrom_iff (h : Valid s) (sender : caller < 2^160)
    (source : src < 2^160) (recipient : dst < 2^160) (fits : n < 2^256) :
    contract.admits "transferFrom" {sender := caller,args := [src,dst,n],read := s,static} [] out t ↔
    (out,t) = spendResult s src dst caller n static := by
  have lookup : contract.method "transferFrom" = some transferFromMethod := rfl
  simp [Contract.admits,valid,invariant_iff.mpr h.issued,lookup,transferFromMethod,movement,log,
    Method.execute,Signature.accepts,Ty.fits,recipient,sender,source,fits,
    List.foldlM,Frame.step,Frame.apply,enabled,Expr.eval,Failure.fromNotice,
    wireArgs,Expr.output,spendResult,balance,allowance]
  by_cases funded : n ≤ s (.field "units" src)
  case neg => simp [funded,Nat.lt_of_not_ge funded,Frame.fail,Frame.close,Plan.realizes,failed] <;> simp [eq_comm]
  cases static
  case true => simp [funded,Nat.not_lt_of_ge funded,Frame.fail,Frame.close,Plan.realizes,failed] <;> simp [eq_comm]
  by_cases allowed : n ≤ s (.relation "limit" src caller)
  · simp [funded,Nat.not_lt_of_ge funded,allowed,Nat.not_lt_of_ge allowed,
      Frame.close,Expr.key,Expr.eval,Change.update,Method.outputValue,Expr.output,Ty.fits,
      coveredSpend s src dst caller n allowed,Plan.realizes,sent,spend_eq h funded allowed]
  · simp [funded,Nat.not_lt_of_ge funded,allowed,Nat.lt_of_not_ge allowed,Frame.fail,
      Frame.close,Expr.key,Expr.eval,Change.update,Plan.realizes,failed] <;> simp [eq_comm]

end FormalEVM.DSL.LP
