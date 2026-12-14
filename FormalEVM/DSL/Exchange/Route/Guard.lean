import FormalEVM.DSL.Exchange.Route.Admits
import FormalEVM.DSL.Exchange.Liquidity.Guard

namespace FormalEVM.DSL.Exchange.Full.Route
open Liquidity
open Service (Answer)

/-- For clean ABI arguments only nonpayability and an explicit self recipient
    on the direct exchange route are tested before TSTORE. Factory resolution
    and the economic predicates are evaluated with the lock held. -/
def Order.active (d : Order) (a : Ambient) : Bool :=
  decide (a.value = 0 ∧ (d.market = .token ∨ d.recipient ≠ some a.self))

variable {a : Ambient} {s t : State} {rs : List Answer} {caller : Nat} {static locked : Bool}
    {d : Order} {o : Service.Outcome}

theorem inactive (off : d.active a = false) :
    quote a s caller d static rs = stop s rs := by
  simp only [Order.active,decide_eq_false_iff_not] at off
  unfold quote
  split
  next hv =>
    cases hm : d.market
    · exact (off ⟨hv,.inl hm⟩).elim
    · exact ite_eq_left (Classical.byContradiction fun ne => off ⟨hv,.inr ne⟩)
  · rfl

theorem guarded_iff (ok : a.Valid) (pre : Ambient.Clean s)
    (h : Valid s) (sender : caller < 2^160) (valid : d.Valid) :
    program.guardedAdmits locked (d.active a) (.named d.name) a
      {sender := caller,args := d.args,read := s,static} rs o t ↔
    guarded s rs locked (d.active a) static (quote a s caller d static rs) = some (o,t) :=
  Liquidity.guarded_iff (admits_iff ok pre h sender valid)

end FormalEVM.DSL.Exchange.Full.Route
