import FormalEVM.DSL.Examples.Allowance

namespace FormalEVM.DSL.Examples.Token

def fromMethod : Method := (Token.method "transferFrom").getD Token.initializer

theorem from_lookup : Token.method "transferFrom" = some fromMethod := by rfl

def fromContext (s : State) (owner dst spender n : Nat) (isStatic : Bool) : Context :=
  {sender := spender, args := [owner,dst,n], read := s, static := isStatic}

def fromPlan (s : State) (owner dst spender n : Nat) (isStatic : Bool) : Plan :=
  let available := s (limit owner spender)
  if ¬n ≤ available then
    {result := .failure (.typed "ERC20InsufficientAllowance" [spender,available,n])}
  else if owner = 0 then {result := .failure (.typed "ERC20InvalidApprover" [owner])}
  else if spender = 0 then {result := .failure (.typed "ERC20InvalidSpender" [spender])}
  else if n = 0 ∨ available = unlimited then sendPlan s owner dst n isStatic
  else if isStatic then {result := .failure .staticViolation}
  else
    let p := sendPlan s owner dst n false
    {p with updates := .debit (limit owner spender) n :: p.updates}

def spend (s : State) (owner spender n : Nat) : State :=
  let k := limit owner spender
  if n = 0 ∨ s k = unlimited then s else replace s k (s k - n)

def fromNext (s : State) (owner dst spender n : Nat) (isStatic : Bool) : State :=
  if n ≤ s (limit owner spender) ∧ owner ≠ 0 ∧ spender ≠ 0 ∧ dst ≠ 0 ∧
      n ≤ s (bal owner) ∧ isStatic = false then
    move (spend s owner spender n) (bal owner) (bal dst) n
  else s

variable {s next : State} {owner dst spender n : Nat} {isStatic : Bool} {out : Outcome}

theorem Limits.transferFrom (pre : Limits s) :
    Limits (fromNext s owner dst spender n isStatic) := by
  unfold fromNext
  split
  · next h =>
    apply Limits.move
    unfold spend
    dsimp
    split
    · exact pre
    · exact pre.assign h.2.1 h.2.2.1 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (pre _ _).1)
  · exact pre

private theorem covered (s : State) (owner dst n : Nat) :
    underfunded s [.unknown (.field "balance" owner), .credit (.field "balance" dst) n] = false := by
  by_cases alias : owner = dst <;>
    simp [underfunded,equation,Update.target,Equation.underfunded,alias]
  simp [Ne.symm alias]

private theorem coveredDebit (s : State) (owner dst spender n : Nat)
    (allowed : n ≤ s (.relation "limit" owner spender)) :
    underfunded s [.debit (.relation "limit" owner spender) n,
      .unknown (.field "balance" owner), .credit (.field "balance" dst) n] = false := by
  by_cases alias : owner = dst
  · subst dst
    simp [underfunded,equation,Update.target,Equation.underfunded,Nat.not_lt_of_ge allowed]
  · simp [underfunded,equation,Update.target,Equation.underfunded,alias,Ne.symm alias,Nat.not_lt_of_ge allowed]

set_option maxHeartbeats 3000000 in
theorem from_execute (pre : Token.invariant s) (sender : spender < 2^160)
    (source : owner < 2^160) (recipient : dst < 2^160) (fits : n < 2^256) :
    fromMethod.execute (fromContext s owner dst spender n isStatic) [] =
    some (fromPlan s owner dst spender n isStatic) := by
  have supplyBound : s (.field "balance" owner) < 2^256 :=
    Nat.lt_of_le_of_lt ((invariant_iff.mp pre).bound owner) (by decide)
  simp [fromMethod,Contract.method,Token,fromContext,Method.execute,Signature.accepts,Ty.fits,
    source,recipient,fits,List.foldlM,Frame.step,Frame.apply,enabled,Expr.eval,Failure.fromNotice,
    wireArgs,Expr.output,fromPlan,limit,sender,supplyBound]
  by_cases allowed : n ≤ s (.relation "limit" owner spender)
  · simp [allowed,Nat.not_lt_of_ge allowed]
    by_cases ownerZero : owner = 0
    · simp [ownerZero,Frame.fail,Frame.close]
    by_cases spenderZero : spender = 0
    · simp [ownerZero,spenderZero,Frame.fail,Frame.close]
    simp [ownerZero,spenderZero,sendPlan,bal,unlimited,Change.update,Expr.key,Expr.eval]
    have funded := coveredDebit s owner dst spender n allowed
    by_cases nz : n = 0
    · by_cases bad : dst = 0 <;> cases isStatic <;>
        simp [nz,bad,Frame.fail,Frame.close,covered,Method.outputValue,Expr.output,Expr.eval,Ty.fits]
    have cap : unlimited = 2^256 - 1 := rfl
    by_cases maxed : s (.relation "limit" owner spender) = unlimited <;>
      simp only [cap] at maxed
    all_goals
      simp at maxed
      by_cases bad : dst = 0
      · cases isStatic <;> simp [nz,maxed,bad,Frame.fail,Frame.close]
      by_cases sufficient : n ≤ s (.field "balance" owner)
      · cases isStatic <;>
          simp [nz,maxed,bad,sufficient,Nat.not_lt_of_ge sufficient,Frame.fail,Frame.close,
            funded,covered,Method.outputValue,Expr.output,Expr.eval,Ty.fits]
      · cases isStatic <;>
          simp [nz,maxed,bad,sufficient,Nat.lt_of_not_ge sufficient,Frame.fail,Frame.close]
  · have low := Nat.lt_of_not_ge allowed
    have bound := Nat.lt_trans low fits
    simp [allowed,low,bound,Frame.fail,Frame.close]

private theorem project_debit (allowed : n ≤ s (limit owner spender)) :
    Equations [.debit (limit owner spender) n, .unknown (bal owner), .credit (bal dst) n] s next ↔
    Equations [.unknown (bal owner), .credit (bal dst) n]
      (replace s (limit owner spender) (s (limit owner spender) - n)) next := by
  apply forall_congr'
  intro k
  by_cases same : limit owner spender = k
  · subst k
    simp [equation,Update.target,Equation.holds,replace,limit,bal] at *
    omega
  · simp [equation,Update.target,replace,same]

theorem from_realizes_iff (pre : Token.invariant s) :
    (fromPlan s owner dst spender n isStatic).realizes Token s next ↔
    next = fromNext s owner dst spender n isStatic := by
  unfold fromPlan fromNext
  dsimp
  by_cases allowed : n ≤ s (limit owner spender)
  case neg => simp [allowed,Plan.realizes,eq_comm]
  rw [ite_eq_right (not_not_intro allowed)]
  by_cases ownerZero : owner = 0
  · simp [ownerZero,Plan.realizes,eq_comm]
  by_cases spenderZero : spender = 0
  · simp [ownerZero,spenderZero,Plan.realizes,eq_comm]
  rw [ite_eq_right ownerZero,ite_eq_right spenderZero]
  by_cases skip : n = 0 ∨ s (limit owner spender) = unlimited
  · rw [ite_eq_left skip,send_realizes_iff pre]
    simp [spend,skip,sendNext,ownerZero,spenderZero,allowed]
  rw [ite_eq_right skip]
  cases isStatic
  case true => simp [Plan.realizes,eq_comm]
  by_cases bad : dst = 0
  · simp [ownerZero,bad,sendPlan,Plan.realizes,eq_comm]
  by_cases funds : n ≤ s (bal owner)
  case neg => simp [funds,sendPlan,ownerZero,bad,Plan.realizes,eq_comm]
  have post := field_unchanged pre owner spender (s (limit owner spender) - n)
  simp only [sendPlan,ite_eq_right ownerZero,ite_eq_right bad,ite_eq_right (not_not_intro funds),
    Bool.false_eq_true,ite_false,Plan.realizes]
  rw [project_debit allowed,invariant_iff]
  unfold bal
  rw [(invariant_iff.mp post).transfer_iff]
  simp [spend,replace,limit,bal] at *
  grind

theorem transferFrom_iff (pre : Token.invariant s) (sender : spender < 2^160)
    (source : owner < 2^160) (recipient : dst < 2^160) (fits : n < 2^256) :
    Token.admits "transferFrom" (fromContext s owner dst spender n isStatic) [] out next ↔
    out = (fromPlan s owner dst spender n isStatic).toOutcome ∧
    next = fromNext s owner dst spender n isStatic := by
  have wire : Ty.address.fits spender = true := by simp [Ty.fits,sender]
  unfold Contract.admits
  rw [from_lookup]
  simp only [valid,from_execute pre sender source recipient fits,Option.some.injEq]
  simp [from_realizes_iff pre,fromContext,wire,pre]

end FormalEVM.DSL.Examples.Token
