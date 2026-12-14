import FormalEVM.DSL.Exchange.Route.Admits

namespace FormalEVM.DSL.Exchange.Full.Route
open Service (Answer)
open Liquidity (Trace ask registry)

/-- Conditions at the price subroutine. A successful output quote can
    return zero when only the peer ABI is known. -/
structure ReadyPrice (a : Ambient) (d : Order) (peer n r : Nat) : Prop where
  zero : a.value = 0
  chosen : d.market = .exchange → peer = d.address ∧ d.recipient ≠ some a.self
  peerFit : peer < 2^160
  enabled : d.admissible a peer
  input : d.exact = .input → n = d.amount
  qtyFit : n < 2^256
  reserveFit : r < 2^256

def reads (d : Order) (peer n r : Nat) : List Answer :=
  let rs : List Answer := [.abi (.returned r)]
  let qs := if d.exact == .output then .abi (.returned n) :: rs else rs
  if d.market == .token then .abi (.returned peer) :: qs else qs

def observed (a : Ambient) (s : State) (d : Order) (peer n r : Nat) : Trace :=
  let tr : Trace := [.call (.abi (token s) 0 balanceOf [a.self] .abi .closed) (.abi (.returned r))]
  let qs := if d.exact == .output then
      .call (.abi peer 0 peerPrice [d.amount] .abi .closed) (.abi (.returned n)) :: tr else tr
  if d.market == .token then
    .call (.abi (factory s) 0 registry [d.address] .abi .closed) (.abi (.returned peer)) :: qs else qs

theorem afterReads {a : Ambient} {s : State} {d : Order} {peer n r caller : Nat}
    {static : Bool} {rs : List Answer} (h : ReadyPrice a d peer n r) :
    quote a s caller d static (reads d peer n r ++ rs) =
    Trade.priceThen s rs (observed a s d peer n r)
      (settle a s caller peer d static rs (observed a s d peer n r) n)
      (price d.exact r a.balance n) := by
  have ff : registry.output.fits peer = true := decide_eq_true h.peerFit
  have qf : peerPrice.output.fits n = true := decide_eq_true h.qtyFit
  have rf : balanceOf.output.fits r = true := decide_eq_true h.reserveFit
  cases market : d.market
  · simp [quote,h.zero,market,reads,observed,ask,ff,resolved,h.enabled]
    cases ex : d.exact
    · simp [ex,priced,ask,rf,h.input ex]
    · simp [ex,priced,ask,rf,qf]
  · obtain ⟨rfl,other⟩ := h.chosen market
    simp [quote,h.zero,market,reads,observed,other,resolved,h.enabled]
    cases ex : d.exact
    · simp [ex,priced,ask,rf,h.input ex]
    · simp [ex,priced,ask,rf,qf]

end FormalEVM.DSL.Exchange.Full.Route
