import FormalEVM.DSL.Examples.TokenProof

namespace FormalEVM.DSL.Examples.Token

def limit (owner spender : Nat) : Key := .relation "limit" owner spender
def unlimited := 2^256 - 1

/-- Reachability fact used when specializing the implementation. It is proved
    from construction and assignments, independently of the supply equation. -/
def Limits (s : State) : Prop :=
  ∀ i j, s (limit i j) < 2^256 ∧ (i = 0 ∨ j = 0 → s (limit i j) = 0)

theorem Limits.zero_endpoints {s : State} (pre : Limits s) {i j : Nat}
    (positive : 0 < s (limit i j)) : i ≠ 0 ∧ j ≠ 0 := by
  have hz := (pre i j).2
  grind

theorem Limits.deploy (creator : Nat) : Limits (deployed creator) := by
  intro i j
  unfold deployed
  split <;> simp [limit,bal,replace,empty]

theorem Limits.assign {s : State} (pre : Limits s) {i j n : Nat}
    (owner : i ≠ 0) (spender : j ≠ 0) (fits : n < 2^256) :
    Limits (replace s (limit i j) n) := by
  intro x y
  by_cases eq : limit i j = limit x y
  · simp [limit] at eq
    obtain ⟨rfl,rfl⟩ := eq
    simp [replace,fits,owner,spender]
  · simpa [replace,eq] using pre x y

theorem Limits.move {s : State} (pre : Limits s) (src dst value : Nat) :
    Limits (DSL.move s (bal src) (bal dst) value) := by
  intro i j
  simpa [DSL.move,credit,replace,bal,limit] using pre i j

theorem field_unchanged {s : State} (pre : Token.invariant s) (i j n : Nat) :
    Token.invariant (replace s (limit i j) n) := by
  rw [invariant_iff] at pre ⊢
  simpa [FieldTotal,replace,limit] using pre

def approveMethod : Method := (Token.method "approve").getD Token.initializer

theorem approve_lookup : Token.method "approve" = some approveMethod := by rfl

def approvePlan (owner spender n : Nat) (isStatic : Bool) : Plan :=
  if owner = 0 then {result := .failure (.typed "ERC20InvalidApprover" [owner])}
  else if spender = 0 then {result := .failure (.typed "ERC20InvalidSpender" [spender])}
  else if isStatic then {result := .failure .staticViolation}
  else {result := .success 1, trace := [.log "Approval" [owner,spender,n]],
        updates := [.assign (limit owner spender) n]}

def approveNext (s : State) (owner spender n : Nat) (isStatic : Bool) : State :=
  if owner ≠ 0 ∧ spender ≠ 0 ∧ isStatic = false then replace s (limit owner spender) n
  else s

variable {s next : State} {owner spender dst n : Nat} {isStatic : Bool} {out : Outcome}

theorem Limits.approve (pre : Limits s) (fits : n < 2^256) :
    Limits (approveNext s owner spender n isStatic) := by
  unfold approveNext
  split
  · next h => exact pre.assign h.1 h.2.1 fits
  · exact pre

theorem approve_execute (sender : owner < 2^160) (recipient : spender < 2^160)
    (fits : n < 2^256) :
    approveMethod.execute (sendContext s owner spender n isStatic) [] =
    some (approvePlan owner spender n isStatic) := by
  simp [approveMethod,Contract.method,Token,sendContext,Method.execute,Signature.accepts,Ty.fits,
    recipient,fits,List.foldlM,Frame.step,Frame.apply,enabled,Expr.eval,Failure.fromNotice,
    wireArgs,Expr.output,approvePlan,limit,sender]
  by_cases ownerZero : owner = 0
  · simp [ownerZero,Frame.fail,Frame.close]
  by_cases spenderZero : spender = 0
  · simp [ownerZero,spenderZero,Frame.fail,Frame.close]
  cases isStatic <;>
    simp [ownerZero,spenderZero,Frame.fail,Frame.close,Expr.key,Expr.eval,
      Change.update,Method.outputValue,Expr.output,Ty.fits,underfunded,
      Equation.underfunded,equation,Update.target]

theorem approve_realizes_iff (pre : Token.invariant s) :
    (approvePlan owner spender n isStatic).realizes Token s next ↔
    next = approveNext s owner spender n isStatic := by
  unfold approvePlan approveNext
  split
  · simp [*,Plan.realizes,eq_comm]
  split
  · simp [*,Plan.realizes,eq_comm]
  split
  · simp [*,Plan.realizes,eq_comm]
  · have post := field_unchanged pre owner spender n
    simp [*,Plan.realizes,one_assignment_iff]
    grind

theorem approve_iff (pre : Token.invariant s) (sender : owner < 2^160)
    (recipient : spender < 2^160) (fits : n < 2^256) :
    Token.admits "approve" (sendContext s owner spender n isStatic) [] out next ↔
    out = (approvePlan owner spender n isStatic).toOutcome ∧
    next = approveNext s owner spender n isStatic := by
  have wire : Ty.address.fits owner = true := by simp [Ty.fits,sender]
  unfold Contract.admits
  rw [approve_lookup]
  simp only [valid,approve_execute sender recipient fits,Option.some.injEq]
  simp [approve_realizes_iff pre,sendContext,wire,pre]

end FormalEVM.DSL.Examples.Token
