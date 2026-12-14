import FormalEVM.DSL.Semantics

namespace FormalEVM.DSL

/-- Frame-local values supplied by the execution model. The balance is
    the entry balance including any payment on this call. An accepting
    ABI adapter must additionally check payability of the chosen method. -/
structure Ambient where
  self : Nat
  balance : Nat
  timestamp : Nat := 0
  value : Nat := 0
  deriving Repr, DecidableEq

namespace Ambient

structure Valid (a : Ambient) : Prop where
  address : a.self < 2^160
  balance : a.balance < 2^256
  timestamp : a.timestamp < 2^256
  payment : a.value ≤ a.balance

/-- Persistent states use a canonical representation at the four reserved
    keys. Otherwise two different states could project to the same call. -/
structure Clean (s : State) : Prop where
  address : s (.scalar "$self") = 0
  balance : s (.scalar "$balance") = 0
  timestamp : s (.scalar "$timestamp") = 0
  payment : s (.scalar "$value") = 0

theorem clean_empty : Clean empty := ⟨rfl,rfl,rfl,rfl⟩

def inject (a : Ambient) (s : State) : State := fun k =>
  if k = .scalar "$self" then a.self
  else if k = .scalar "$balance" then a.balance
  else if k = .scalar "$timestamp" then a.timestamp
  else if k = .scalar "$value" then a.value
  else s k

variable {a : Ambient} {s t : State}

theorem inject_eq (hs : Clean s) (ht : Clean t) : a.inject s = a.inject t ↔ s = t := by
  refine ⟨fun h => ?_,congrArg a.inject⟩
  funext k
  have := congrFun h k
  unfold inject at this
  split at this
  · subst k; exact hs.address.trans ht.address.symm
  split at this
  · subst k; exact hs.balance.trans ht.balance.symm
  split at this
  · subst k; exact hs.timestamp.trans ht.timestamp.symm
  split at this
  · subst k; exact hs.payment.trans ht.payment.symm
  exact this

/-- Install the same read-only frame on both sides of the relation. No
    frame variable is an ABI parameter or a persistent storage coordinate. -/
def admits (a : Ambient) (c : Contract) (name : String) (ctx : Context)
    (replies : List Reply) (out : Outcome) (t : State) : Prop :=
  a.Valid ∧ Clean ctx.read ∧ Clean t ∧
    c.admits name {ctx with read := a.inject ctx.read} replies out (a.inject t)

theorem exact_result {c : Contract} {name : String} {ctx : Context} {replies : List Reply}
    {out : Outcome} {candidate : Outcome × State}
    (ok : a.Valid) (pre : Clean ctx.read) (post : Clean candidate.2)
    (result : ∀ o u, c.admits name {ctx with read := a.inject ctx.read} replies o u ↔
      o = candidate.1 ∧ u = a.inject candidate.2) :
    a.admits c name ctx replies out t ↔ (out,t) = candidate := by
  rw [admits,result]
  constructor
  · rintro ⟨_,_,ht,eq,same⟩
    exact Prod.ext eq ((inject_eq ht post).mp same)
  · rintro rfl
    exact ⟨ok,pre,post,rfl,rfl⟩

end Ambient
end FormalEVM.DSL
