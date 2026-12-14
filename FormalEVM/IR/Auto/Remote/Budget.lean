import FormalEVM.IR.Auto.Remote.Core

/-! Compose the metering of a local stretch before or after a remote call.
The threshold may exceed the price when an SSTORE stipend check applies. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote
open EVM World World.Execution

abbrev Payment := Nat → Option Outcome

def fund (p : Process) (gas : Nat) : Process :=
  { p with env := {p.env with gas} }

def payment (entry : State) (p : Process) : Payment := fun gas => eval entry (fund p gas)

def debit (entry : State) (obs : List Observation) (cost need : Nat) (tail : Payment) :
    Payment := fun gas =>
  if gas < need then some ⟨entry,.exception,0,obs⟩ else tail (gas-cost)

variable {entry : State} {obs : List Observation} {cost need more threshold : Nat}
   {pay : Payment} {p q : Process}

theorem debit.zero : debit entry obs 0 0 pay = pay := by
  funext n
  simp [debit]

theorem debit.join (ok : cost ≤ need) :
    debit entry obs cost need (debit entry obs more threshold pay) =
    debit entry obs (cost+more) (max need (cost+threshold)) pay := by
  funext n
  simp only [debit,Nat.sub_sub]
  repeat' first | rfl | split | omega

theorem Point.fund {j : State} {f : World.Frame} {held : Bool} {pc : Nat}
    {xs ws : List Nat} {t : Storage.State} (h : Point j f held pc xs ws t p) (gas : Nat) :
    Point j f held pc xs ws t (Remote.fund p gas) := by
  refine ⟨?_,h.depth,h.ledger,h.slots,h.cpu⟩
  unfold Remote.fund
  rw [h.env]

/-- Both ordinary semantic postconditions and metered ones can be propagated
through a local region. The equation holds for all possible budgets. -/
structure Relay where
  entry : State
  holds : Process → Prop
  prepend : ∀ {p q : Process} {cost need : Nat}, cost ≤ need →
    q.env.gas = p.env.gas - cost → q.observations = p.observations →
    payment entry p = debit entry p.observations cost need (payment entry q) →
    holds q → holds p

theorem Relay.linear (r : Relay) (eq : ∀ gas,
    Gate.Linear (fund p gas) cost (fund q (gas-cost)))
    (gas : q.env.gas = p.env.gas-cost) (obs : q.observations = p.observations) :
    r.holds q → r.holds p := by
  refine r.prepend (need:=cost) (Nat.le_refl _) gas obs ?_
  funext n
  simp only [payment,debit]
  split
  · exact (eq n).low (by assumption) _
  · exact (eq n).paid (Nat.le_of_not_lt (by assumption)) _

/-- An ordinary proof that forgets the price only needs the exhausted case. -/
structure Transport where
  entry : State
  post : List Observation → Option Outcome → Prop
  low : ∀ obs, post obs (some ⟨entry,.exception,0,obs⟩)

def Transport.relay (h : Transport) : Relay where
  entry := h.entry
  holds p := h.post p.observations (eval h.entry p)
  prepend := by
    intro p q cost need _ gas obs eq tail
    have atGas := congrFun eq p.env.gas
    change eval h.entry p = if p.env.gas < need then _ else _ at atGas
    rw [atGas]
    split
    · exact h.low _
    · rw [←gas,←obs]
      exact tail

instance : Coe Transport Relay := ⟨Transport.relay⟩

end FormalEVM.IR.Auto.FrameProof.Remote
