import FormalEVM.DSL.Examples.TokenComplete

namespace FormalEVM.Vault
open DSL
open DSL.Examples (Token)

/-- The pool does not authorize any third party to spend its assets. -/
structure Asset (pool : Nat) (s : State) : Prop where
  reachable : Token.Reachable s
  unapproved : ∀ who, s (Token.limit pool who) = 0

/-- A successful external invocation as observed at a non-static child frame.
    Successful calls are justified against the token DSL, including its logs
    and resulting allowances, not inferred from the caller's reply alone. -/
def Child (pool : Nat) (s : State) (name : String) (args : List Nat) (next : State) : Prop :=
  ∃ events, Token.admits name {args,sender := pool,read := s} []
    {result := .success 1,trace := events} next

def held (pool : Nat) (s : State) := s (Token.bal pool)

variable {s next : State} {pool sender n : Nat}

theorem Asset.bound (h : Asset pool s) : held pool s ≤ Token.supply :=
  (Token.invariant_iff.mp h.reachable.valid.1).bound pool

theorem Asset.initial (user : sender < 2^160) (nz : sender ≠ 0) :
    Asset pool (Token.deployed sender) := by
  refine ⟨Token.initial user nz,fun who => ?_⟩
  simp [Token.deployed,nz,Token.bal,Token.limit,replace,empty]

theorem Asset.pull (h : Asset pool s) (addr : pool < 2^160) (positive : pool ≠ 0)
    (user : sender < 2^160) (other : sender ≠ pool)
    (wire : n < 2^256) (call : Child pool s "transferFrom" [sender,pool,n] next) :
    Asset pool next ∧ held pool next = held pool s + n ∧ sender ≠ 0 := by
  obtain ⟨events,step⟩ := call
  have reach : Token.Reachable next := .call h.reachable step
  obtain ⟨ok,rfl⟩ := (Token.transferFrom_iff (out := {result := .success 1,trace := events})
    (isStatic := false) h.reachable.valid.1 addr user
    addr wire).mp step
  have auth : n ≤ s (Token.limit sender pool) := by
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
    simp [Token.fromPlan,Token.sendPlan,positive,auth,nz,Nat.not_le_of_gt short] at ok
    split at ok <;> cases ok
  rw [Token.fromNext,ite_eq_left ⟨auth,nz,positive,positive,funds,rfl⟩] at reach ⊢
  refine ⟨⟨reach,fun who => ?_⟩,?_,nz⟩
  · simp [move,credit,replace,Token.bal,Token.limit]
    unfold Token.spend
    split <;> simpa [Token.limit,replace,other] using h.unapproved who
  · simp [move,credit,replace,held,Token.bal,other]
    unfold Token.spend
    split <;> simp [Token.limit,replace]

theorem Asset.push (h : Asset pool s) (addr : pool < 2^160) (positive : pool ≠ 0)
    (user : sender < 2^160) (other : sender ≠ pool)
    (wire : n < 2^256) (call : Child pool s "transfer" [sender,n] next) :
    Asset pool next ∧ held pool next + n = held pool s := by
  obtain ⟨events,step⟩ := call
  have reach : Token.Reachable next := .call h.reachable step
  obtain ⟨ok,rfl⟩ := (Token.transfer_iff (out := {result := .success 1,trace := events})
    (isStatic := false) h.reachable.valid.1 addr user wire).mp step
  have nz : sender ≠ 0 := by
    intro zero
    simp [Token.sendPlan,positive,zero] at ok
  have funds : n ≤ s (Token.bal pool) := by
    apply Nat.le_of_not_gt
    intro short
    simp [Token.sendPlan,positive,nz,Nat.not_le_of_gt short] at ok
  rw [Token.sendNext,ite_eq_left ⟨positive,nz,funds,rfl⟩] at reach ⊢
  refine ⟨⟨reach,fun who => ?_⟩,?_⟩
  · simpa [move,credit,replace,Token.bal,Token.limit] using
      h.unapproved who
  · simp [move,credit,replace,held,Token.bal,other]
    exact Nat.sub_add_cancel funds

end FormalEVM.Vault
