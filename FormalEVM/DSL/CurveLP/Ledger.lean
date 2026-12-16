import FormalEVM.DSL.CurveLP.Issue
import FormalEVM.DSL.LP.Execution
import FormalEVM.DSL.Includes

namespace FormalEVM.DSL.CurveLP

def approveResult (s : State) (caller a n : Nat) (static : Bool) : Outcome × State :=
  if n ≠ 0 ∧ LP.allowance s caller a ≠ 0 then LP.failed .empty s
  else LP.approveResult s caller a n static

def unlimited := 2^256 - 1

def free (s : State) (a caller : Nat) :=
  caller = minter s ∨ LP.allowance s a caller = unlimited

instance (s : State) (a caller : Nat) : Decidable (free s a caller) := by
  unfold free
  infer_instance

def delegatedResult (s : State) (src dst caller n : Nat) (static : Bool) : Outcome × State :=
  if free s src caller then LP.sendResult s src dst n static
  else LP.spendResult s src dst caller n static

variable {s t : State} {caller a b n : Nat} {out : Outcome} {static : Bool}

private def shared : Contract := {LP.contract with methods := [LP.transferMethod]}
set_option maxRecDepth 20000
private theorem component : contract.includes shared = true := by decide +kernel
private theorem original : LP.contract.includes shared = true := by decide +kernel

theorem transfer_iff (v : Valid s) (sender : caller < 2^160) (recipient : b < 2^160)
    (word : n < 2^256) :
    contract.admits "transfer" {sender := caller,args := [b,n],read := s,static} [] out t ↔
      (out,t) = LP.sendResult s caller b n static := by
  have same : (out,t) = LP.sendResult s caller b n static → minter t = minter s := by
    intro eq
    rw [show t = _ from congrArg Prod.snd eq]
    unfold LP.sendResult
    split <;> first | rfl | split <;> rfl
  have eq := LP.transfer_iff (static := static) (out := out) (t := t) v.lp sender recipient word
  rw [Contract.admits_included original rfl] at eq
  rw [Contract.admits_included component rfl,invariant_iff (s := t)]
  constructor
  · exact fun h => eq.mp ⟨h.1,LP.invariant_iff.mpr v.lp.issued,h.2.2.2⟩
  · intro e
    exact ⟨(eq.mpr e).1,v.pre,by rw [same e]; exact v.issuer,(eq.mpr e).2.2⟩

theorem allowanceEq (s : State) (a b : Nat) :
    s (.relation "limit" a b) = LP.allowance s a b := rfl

set_option maxHeartbeats 2000000
theorem approve_iff (v : Valid s) (sender : caller < 2^160) (spender : a < 2^160)
    (word : n < 2^256) :
    contract.admits "approve" {sender := caller,args := [a,n],read := s,static} [] out t ↔
      (out,t) = approveResult s caller a n static := by
  have lookup : contract.method "approve" = some approve := rfl
  have success := updated (v.approve caller a word) (LP.approve_eq (t := t) v.lp word)
  simp [Contract.admits,valid,v.pre,lookup,approve,LP.approveMethod,LP.log,Method.execute,
    Signature.accepts,Ty.fits,sender,spender,word,List.foldlM,Frame.step,Frame.apply,enabled,
    Expr.eval,wireArgs,Expr.output,Failure.fromNotice,approveResult,allowanceEq]
  by_cases reset : n = 0 <;> by_cases fresh : LP.allowance s caller a = 0 <;> cases static <;>
    simp [reset,fresh,Frame.fail,Frame.close,Expr.key,Expr.eval,Change.update,
      Method.outputValue,Expr.output,Ty.fits,Plan.realizes,LP.approveResult,LP.failed,
      underfunded,equation,Equation.underfunded,Update.target,success] <;> try simp [eq_comm]
  all_goals subst n; exact fun _ => success

private theorem covered (s : State) (a b n : Nat) :
    underfunded s [.unknown (.field "units" a),.credit (.field "units" b) n] = false := by
  by_cases same : a = b <;>
    simp [underfunded,equation,Update.target,Equation.underfunded,same]
  simp [Ne.symm same]

private theorem coveredSpend (s : State) (a b caller n : Nat) (h : n ≤ LP.allowance s a caller) :
    underfunded s [.unknown (.field "units" a),.credit (.field "units" b) n,
      .debit (.relation "limit" a caller) n] = false := by
  by_cases same : a = b
  · subst b
    simp [underfunded,equation,Update.target,Equation.underfunded,allowanceEq,Nat.not_lt_of_ge h]
  · simp [underfunded,equation,Update.target,Equation.underfunded,same,Ne.symm same,allowanceEq,Nat.not_lt_of_ge h]

theorem transferFrom_iff (v : Valid s) (sender : caller < 2^160) (src : a < 2^160)
    (dst : b < 2^160) (word : n < 2^256) :
    contract.admits "transferFrom" {sender := caller,args := [a,b,n],read := s,static} [] out t ↔
      (out,t) = delegatedResult s a b caller n static := by
  have lookup : contract.method "transferFrom" = some delegated := rfl
  simp [Contract.admits,valid,v.pre,lookup,delegated,LP.transferFromMethod,LP.log,LP.movement,
    Method.execute,Signature.accepts,Ty.fits,sender,src,dst,word,List.foldlM,Frame.step,Frame.apply,
    enabled,Expr.eval,Failure.fromNotice,wireArgs,Expr.output,delegatedResult,free,unlimited,
    LP.sendResult,LP.spendResult,balanceEq,allowanceEq,issuerEq]
  by_cases funded : n ≤ LP.balance s a
  case neg => simp [funded,Nat.lt_of_not_ge funded,Frame.fail,Frame.close,Plan.realizes,
    LP.failed] <;> simp [eq_comm]
  cases static
  case true => simp [funded,Nat.not_lt_of_ge funded,Frame.fail,Frame.close,Plan.realizes,
    LP.failed] <;> simp [eq_comm]
  have success := updated (v.transfer b funded) (LP.transfer_eq (t := t) v.lp funded)
  by_cases admin : caller = minter s
  case pos => simp [admin,funded,Nat.not_lt_of_ge funded,Frame.close,Expr.key,
    Expr.eval,Change.update,Method.outputValue,Expr.output,Ty.fits,covered,Plan.realizes,LP.sent,success]
  by_cases full : LP.allowance s a caller = 2^256 - 1
  case pos => simp [admin,full,funded,Nat.not_lt_of_ge funded,Frame.close,Expr.key,
    Expr.eval,Change.update,Method.outputValue,Expr.output,Ty.fits,covered,Plan.realizes,LP.sent,success]
  by_cases paid : n ≤ LP.allowance s a caller
  · have spent := updated (v.spend b caller funded) (LP.spend_eq (t := t) v.lp funded paid)
    simp [admin,full,funded,paid,Nat.not_lt_of_ge funded,Nat.not_lt_of_ge paid,Frame.close,
      Expr.key,Expr.eval,Change.update,Method.outputValue,Expr.output,Ty.fits,
      coveredSpend s a b caller n paid,Plan.realizes,LP.sent,spent]
  · simp [admin,full,funded,paid,Nat.not_lt_of_ge funded,Nat.lt_of_not_ge paid,Frame.fail,
      Frame.close,Expr.key,Expr.eval,Change.update,Plan.realizes,LP.failed] <;> simp [eq_comm]

end FormalEVM.DSL.CurveLP
