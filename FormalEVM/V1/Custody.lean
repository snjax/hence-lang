import FormalEVM.V1.Model
import FormalEVM.DSL.Examples.TokenComplete

namespace FormalEVM.V1
open DSL DSL.Examples.V1
open DSL.Examples (Token)

/-- The pool does not authorize any third party to spend its assets. -/
structure Asset (s : State) : Prop where
  reachable : Token.Reachable s
  unapproved : ∀ who, s (Token.limit 256 who) = 0

/-- A successful external invocation as observed at a non-static child frame.
    Successful calls are justified against the token DSL, including its logs
    and resulting allowances, not inferred from the caller's reply alone. -/
def Child (s : State) (name : String) (args : List Nat) (next : State) : Prop :=
  ∃ events, Token.admits name {args,sender := 256,read := s} []
    {result := .success 1,trace := events} next

def held (s : State) := s (Token.bal 256)

variable {s next a b a' b' : State} {sender n : Nat}

theorem Asset.bound (h : Asset s) : held s ≤ Token.supply :=
  (Token.invariant_iff.mp h.reachable.valid.1).bound 256

theorem Asset.initial (user : sender < 2^160) (nz : sender ≠ 0) :
    Asset (Token.deployed sender) := by
  refine ⟨Token.initial user nz,fun who => ?_⟩
  simp [Token.deployed,nz,Token.bal,Token.limit,replace,empty]

theorem Asset.pull (h : Asset s) (user : sender < 2^160) (other : sender ≠ 256)
    (wire : n < 2^256) (call : Child s "transferFrom" [sender,256,n] next) :
    Asset next ∧ held next = held s + n ∧ sender ≠ 0 := by
  obtain ⟨events,step⟩ := call
  have reach : Token.Reachable next := .call h.reachable step
  obtain ⟨ok,rfl⟩ := (Token.transferFrom_iff (out := {result := .success 1,trace := events})
    (isStatic := false) h.reachable.valid.1 (by decide : 256 < 2^160) user
    (by decide : 256 < 2^160) wire).mp step
  have auth : n ≤ s (Token.limit sender 256) := by
    apply Nat.le_of_not_gt
    intro short
    simp [Token.fromPlan,Nat.not_le_of_gt short] at ok
  have nz : sender ≠ 0 := by
    intro zero
    subst sender
    simp [Token.fromPlan,auth] at ok
  have funds : n ≤ s (Token.bal sender) := by
    apply Nat.le_of_not_gt
    intro short
    simp [Token.fromPlan,Token.sendPlan,auth,nz,Nat.not_le_of_gt short] at ok
    split at ok <;> cases ok
  rw [Token.fromNext,ite_eq_left ⟨auth,nz,by decide,by decide,funds,rfl⟩] at reach ⊢
  refine ⟨⟨reach,fun who => ?_⟩,?_,nz⟩
  · simp [move,credit,replace,Token.bal,Token.limit]
    unfold Token.spend
    split <;> simpa [Token.limit,replace,other] using h.unapproved who
  · simp [move,credit,replace,held,Token.bal,other]
    unfold Token.spend
    split <;> simp [Token.limit,replace]

theorem Asset.push (h : Asset s) (user : sender < 2^160) (other : sender ≠ 256)
    (wire : n < 2^256) (call : Child s "transfer" [sender,n] next) :
    Asset next ∧ held next + n = held s := by
  obtain ⟨events,step⟩ := call
  have reach : Token.Reachable next := .call h.reachable step
  obtain ⟨ok,rfl⟩ := (Token.transfer_iff (out := {result := .success 1,trace := events})
    (isStatic := false) h.reachable.valid.1 (by decide : 256 < 2^160) user wire).mp step
  have nz : sender ≠ 0 := by
    intro zero
    simp [Token.sendPlan,zero] at ok
  have funds : n ≤ s (Token.bal 256) := by
    apply Nat.le_of_not_gt
    intro short
    simp [Token.sendPlan,nz,Nat.not_le_of_gt short] at ok
  rw [Token.sendNext,ite_eq_left ⟨by decide,nz,funds,rfl⟩] at reach ⊢
  refine ⟨⟨reach,fun who => ?_⟩,?_⟩
  · simpa [move,credit,replace,Token.bal,Token.limit] using
      h.unapproved who
  · simp [move,credit,replace,held,Token.bal,other]
    exact Nat.sub_add_cancel funds

/-- Committed effects on the two fixed token contracts. There is no
    assumption that an arbitrary "true" reply moves any value. A successful
    batch needs two independently admitted child calls. A reverted parent
    rolls back both ledgers even if a child succeeded. -/
def Committed (out : Outcome) (a b a' b' : State) : Prop :=
  match out.result, out.trace with
  | .failure _, _ | .success _, [] => a' = a ∧ b' = b
  | .success _, [.call 30 m xs (.certified "Token") .closed (.returned 1),
                 .call 40 n ys (.certified "Token") .closed (.returned 1), .log ..] =>
      Child a m.name xs a' ∧ Child b n.name ys b'
  | .success _, [.call 40 m xs (.certified "Token") .closed (.returned 1),
                 .call 30 n ys (.certified "Token") .closed (.returned 1), .log ..] =>
      Child b m.name xs b' ∧ Child a n.name ys a'
  | _, _ => False

/-- Coupling invariant. Excess tokens are allowed. The issued quantities
    remain bounded by the fixed supplies even after many swaps. -/
structure Custody (s a b : State) : Prop where
  pool : Reachable s
  left : Asset a
  right : Asset b
  coverA : s (.scalar "reserveA") ≤ held a
  coverB : s (.scalar "reserveB") ≤ held b
  shares : s (.scalar "shares") ≤ Token.supply
  base : s (.scalar "initialB") ≤ Token.supply
  zero : s (.field "units" 0) = 0

theorem Custody.initial (pool : Reachable empty) (left : Asset a) (right : Asset b) :
    Custody empty a b :=
  ⟨pool,left,right,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,rfl⟩

theorem Custody.bounds (h : Custody s a b) :
    s (.scalar "reserveA") ≤ Token.supply ∧ s (.scalar "reserveB") ≤ Token.supply ∧
    s (.scalar "shares") ≤ Token.supply ∧ s (.scalar "initialB") ≤ Token.supply :=
  ⟨Nat.le_trans h.coverA h.left.bound,Nat.le_trans h.coverB h.right.bound,h.shares,h.base⟩

theorem Custody.owner (h : Custody s a b) {lp : Nat} (issuer : Issued s lp) : lp ≠ 0 := by
  rintro rfl
  have eq := issuer.units 0
  simp [h.zero] at eq
  exact (Nat.ne_of_gt issuer.shares_pos) eq.symm

theorem Custody.after {plan : Plan} (h : Custody s a b) (pool : Reachable next)
    (move : Movement s plan next) (commit : Committed plan.toOutcome a b a' b') :
    Custody next a' b' ∧
      held a' - next (.scalar "reserveA") = held a - s (.scalar "reserveA") ∧
      held b' - next (.scalar "reserveB") = held b - s (.scalar "reserveB") := by
  cases move with
  | @unchanged s p noEffects =>
    have eq : a' = a ∧ b' = b := by
      unfold Committed at commit
      rcases noEffects with noCalls | ⟨why,failed⟩
      · cases res : plan.result <;> simp [res,noCalls] at commit <;> exact commit
      · simpa [failed] using commit
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨h,rfl,rfl⟩
  | @seed lp x y user other wire fit _ _ =>
    change Child a "transferFrom" [lp,256,x] a' ∧ Child b "transferFrom" [lp,256,y] b' at commit
    obtain ⟨left,ax,nz⟩ := h.left.pull user other wire commit.1
    obtain ⟨right,by₁,_⟩ := h.right.pull user other fit commit.2
    have ha := left.bound
    have hb := right.bound
    refine ⟨⟨pool,left,right,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;>
      simp [seeded,replace,empty,nz] <;> omega
  | @trade s caller dx dy result d user other wire fit _ bound _ =>
    have ha := h.coverA
    have hb := h.coverB
    cases d with
    | aToB =>
      simp [Direction.output] at bound
      change Child a "transferFrom" [caller,256,dx] a' ∧ Child b "transfer" [caller,dy] b' at commit
      obtain ⟨left,ax,_⟩ := h.left.pull user other wire commit.1
      obtain ⟨right,by₁⟩ := h.right.push user other fit commit.2
      refine ⟨⟨pool,left,right,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;>
        simp [Direction.update,Direction.input,Direction.output,credit,replace,h.shares,h.base,h.zero] <;>
        omega
    | bToA =>
      simp [Direction.output] at bound
      change Child b "transferFrom" [caller,256,dx] b' ∧ Child a "transfer" [caller,dy] a' at commit
      obtain ⟨right,bx,_⟩ := h.right.pull user other wire commit.1
      obtain ⟨left,ay⟩ := h.left.push user other fit commit.2
      refine ⟨⟨pool,left,right,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;>
        simp [Direction.update,Direction.input,Direction.output,credit,replace,h.shares,h.base,h.zero] <;>
        omega

theorem Custody.call {name : String} {args : List Nat} {rs : List Reply}
    {out : Outcome} {static : Bool} (h : Custody s a b)
    (step : DSL.Examples.V1.admits name {args,sender,read := s,static} rs out next)
    (commit : Committed out a b a' b') :
    Custody next a' b' ∧
      held a' - next (.scalar "reserveA") = held a - s (.scalar "reserveA") ∧
      held b' - next (.scalar "reserveB") = held b - s (.scalar "reserveB") := by
  obtain ⟨plan,rfl,move⟩ := movement h.pool.valid step
  exact h.after (.call h.pool step) move commit

end FormalEVM.V1
