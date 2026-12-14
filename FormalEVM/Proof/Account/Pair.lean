import FormalEVM.Proof.Account.Compatible

namespace FormalEVM.Proof.Account
open World World.Execution EVM.Deployment

/-- Concrete compilation target. The gas schedules of the two revisions may differ. -/
structure Revision where
  model : DSL.Contract
  init : Bytes
  runtime : Bytes
  prices : Prices
  intrinsic : Nat
  paid : Nat
  fee : Nat

def Revision.cost (r : Revision) := 22113 + r.prices.updateCost + r.fee
def Revision.deploy (r : Revision) := max r.intrinsic r.paid
abbrev Revision.Valid (r : Revision) :=
  Package r.prices r.model r.init r.runtime r.intrinsic r.paid r.fee

/-- The new implementation can replay every committed prefix. Every continuation
    of the new version can be replayed on the first one. -/
def Revision.Cutover (r s : Revision) (slot u : String) (e : DSL.Expr) : Prop :=
  ∀ {target : Address} {l : Calls.Ledger Accounts} {gas : Nat} {access : AccessList},
    Calls.precompile target = false → vacant l target →
    r.deploy + accessFee access ≤ gas → ∀ creator,
    ∃ j, launch r.init l creator target gas access = some j ∧
      ∀ calls, (∀ i ∈ calls, Direct target i.frame) →
        ∃ receipts final last, Audit r.model r.cost target r.runtime slot u e
          calls j DSL.empty receipts final last ∧
          Migration r.model s.model r.cost s.cost target r.runtime s.runtime slot u e
            j final last (updates u calls receipts)

/-- Keep the frame (including sender, value, static mode and arbitrary calldata)
    and change only its budget. This property compares successes. Exact failure
    behaviour and gas consumption are specified separately in each package. -/
def Revision.Preserves (r s : Revision) (slot : String) : Prop :=
  ∀ {target : Address} {j : State} {z : DSL.State} {f : Frame} {a : Outcome}
    {data : Bytes} {gas : Nat},
    Linked target r.runtime slot j z → Direct target f →
    run j f = some a → a.exit = .returned data → s.cost ≤ gas →
    ∃ b, run (rebind j target s.runtime) {f with gas} = some b ∧
      b.exit = .returned data ∧ b.pending.ledger.state.current = a.pending.ledger.state.current ∧
      b.observed = a.observed

def Revision.SameHistories (r s : Revision) (u : String) : Prop :=
  ∀ {target : Address} {l : Calls.Ledger Accounts} {gas gas' frameGas frameGas' : Nat}
    {access : AccessList}, Calls.precompile target = false → vacant l target →
    r.deploy + accessFee access ≤ gas → s.deploy + accessFee access ≤ gas' →
    r.cost ≤ frameGas → s.cost ≤ frameGas' → ∀ creator ys,
    Reachable r.init l creator target gas access u frameGas ys ↔
    Reachable s.init l creator target gas' access u frameGas' ys

/-- One shared state field, public surface and mathematical expression. Both
    directions are certified, including a later return to the first revision. -/
structure Pair (r s : Revision) (slot v u : String) (e : DSL.Expr) (g h : Bool) : Prop where
  first : r.Valid
  second : s.Valid
  source : DSL.Account.Shape r.model slot v u e g
  dest : DSL.Account.Shape s.model slot v u e h
  forward : r.Cutover s slot u e
  backward : s.Cutover r slot u e
  preserve : r.Preserves s slot
  reverse : s.Preserves r slot
  streams : r.SameHistories s u

def Revision.Compatible (r s : Revision) : Prop :=
  ∃ slot v u e g h, Pair r s slot v u e g h

theorem pair {r s : Revision} {slot v u : String} {e : DSL.Expr} {g h : Bool}
    (first : r.Valid) (second : s.Valid)
    (source : DSL.Account.Shape r.model slot v u e g)
    (dest : DSL.Account.Shape s.model slot v u e h) :
    Pair r s slot v u e g h where
  first := first
  second := second
  source := source
  dest := dest
  forward := fun native free budget => first.upgrade second source dest native free budget
  backward := fun native free budget => second.upgrade first dest source native free budget
  preserve := fun link loc ran ok => first.sameReturn second source dest link loc ran ok
  reverse := fun link loc ran ok => second.sameReturn first dest source link loc ran ok
  streams := fun native free a b x y => first.sameHistories second source dest native free a b x y

end FormalEVM.Proof.Account
