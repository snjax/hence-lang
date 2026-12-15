import FormalEVM.DSL.Exchange.Liquidity.Fresh
import FormalEVM.DSL.Exchange.Liquidity.Funded

namespace FormalEVM.DSL.Exchange.Full.Liquidity
open Service (Answer)

set_option maxHeartbeats 2000000

variable {a : Ambient} {s : State} {caller minimum maximum deadline : Nat}
    {static : Bool} {rs : List Answer}

/-- A different public name or pricing policy on an existing pool does not
    affect admission or the choice between first and subsequent deposits. -/
def issueWith (name : String) (pricing : Service.Body)
    (floor : Term.Floor := Term.defaultFloor) : Service.Entry :=
  { Term.issuance with name, body := match Term.issuance.body with
    | .branch checks choice _ _ => .branch checks choice pricing (Term.freshWith floor)
    | other => other }

theorem enterIssue {name : String} {pricing : Service.Body} {floor : Term.Floor}
    (lo : minimum < 2^256) (hi : maximum < 2^256) (time : deadline < 2^256) :
    (issueWith name pricing floor).execute a.value (frame a s caller [minimum,maximum,deadline] static) rs =
      if a.timestamp < deadline ∧ 0 < maximum ∧ 0 < a.value then
        if 0 < LP.supply s then
          pricing.run [.uint] (frame a s caller [minimum,maximum,deadline] static) {pending := rs}
        else
          (Term.freshWith floor).run [.uint] (frame a s caller [minimum,maximum,deadline] static) {pending := rs}
      else done rs [] [] := by
  simp [Service.Entry.execute,issueWith,Term.issuance,Ty.fits,lo,hi,time,frame]
  by_cases t : a.timestamp < deadline
  · by_cases m : 0 < maximum
    · by_cases v : 0 < a.value
      · by_cases p : 0 < LP.supply s
        all_goals
          have supply : (0 < s (.scalar "shares")) = (0 < LP.supply s) := rfl
          simp [Service.Body.run,Service.Execution.step,Term.demand,Term.check,Term.act,
            Term.value,Term.shares,Frame.step,Frame.apply,enabled,Expr.eval,Ambient.inject,
            t,m,v,supply,p]
      · simp [Service.Body.run,Service.Execution.step,Term.demand,Term.check,Term.act,
          Term.value,Frame.step,Frame.apply,enabled,Expr.eval,Ambient.inject,t,m,v,
          Failure.fromNotice,Frame.fail,Service.Execution.close,done]
    · simp [Service.Body.run,Service.Execution.step,Term.demand,Term.check,Term.act,
        Frame.step,Frame.apply,enabled,Expr.eval,Ambient.inject,t,m,
        Failure.fromNotice,Frame.fail,Service.Execution.close,done]
  · simp [Service.Body.run,Service.Execution.step,Term.demand,Term.check,Term.act,
      Frame.step,Frame.apply,enabled,Expr.eval,Ambient.inject,t,
      Failure.fromNotice,Frame.fail,Service.Execution.close,done]

theorem add_iff {o : Service.Outcome} {t : State} (ok : a.Valid) (pre : Ambient.Clean s)
    (h : Valid s) (sender : caller < 2^160)
    (lo : minimum < 2^256) (hi : maximum < 2^256) (time : deadline < 2^256) :
    program.admits (.named "addLiquidity") a
      {sender := caller,args := [minimum,maximum,deadline],read := s,static} rs o t ↔
    add a s caller minimum maximum deadline static rs = some (o,t) := by
  apply Matches.admits ok pre h sender _ o t
  rw [Term.add_entry]
  change Matches a s
    ((issueWith Term.issuance.name Term.funded).execute a.value
      (frame a s caller [minimum,maximum,deadline] static) rs) _
  rw [enterIssue lo hi time,add]
  split
  next passed =>
    split
    · exact funded ok pre h sender passed.2.2 hi
    next zero =>
      exact fresh (floor := Term.defaultFloor) ok pre h sender (Nat.eq_zero_of_not_pos zero) hi passed.2.2
  · exact Matches.done pre _ _ _ _

end FormalEVM.DSL.Exchange.Full.Liquidity
