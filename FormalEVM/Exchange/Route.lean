import FormalEVM.Exchange.Price
import FormalEVM.Exchange.Peer
import FormalEVM.DSL.Exchange.Route.Reads
import FormalEVM.DSL.Exchange.Route.Peer

namespace FormalEVM.Exchange.Route
open EVM DSL.Exchange.Full DSL.Exchange.Full.Route Price IR.ServiceRoute

/-- The local price block is entered after the optional factory lookup,
    optional quote, and reserve read. A linked peer proves positivity via
    Route.quoted. An arbitrary ABI-only response does not imply it. -/
theorem routed {a : DSL.Ambient} {s t : DSL.State} {o : DSL.Service.Outcome}
    {caller r n peer : Nat} {d : Order} {static : Bool} {rs : List DSL.Service.Answer}
    {c : Bytes} {pc reject reply : Nat}
    (ok : a.Valid) (pre : DSL.Ambient.Clean s) (h : DSL.Exchange.Valid s)
    (sender : caller < 2^160) (valid : d.Valid) (got : ReadyPrice a d peer n r)
    (positive : d.exact = .output → 0 < n)
    (checked : check c pc reject reply d.exact = true) (i : Input) (m : Bytes) :
    let q := DSL.Exchange.price d.exact r a.balance n
    let tr := observed a s d peer n r
    Path c i ⟨pc,[r,a.balance,n],m⟩ (fee reject reply d.exact q)
      (landing reject reply m (evaluate d.exact r a.balance n) q) ∧
    (program.admits (.named d.name) a {sender := caller,args := d.args,read := s,static}
        (reads d peer n r ++ rs) o t ↔
      DSL.Exchange.Full.Trade.priceThen s rs tr (settle a s caller peer d static rs tr n) q =
        some (o,t)) := by
  have pos : 0 < n := by
    cases ex : d.exact with
    | input => rw [got.input ex]; exact got.enabled.2.1
    | output => exact positive ex
  exact ⟨Price.run checked i m _ _ _ got.reserveFit ok.balance got.qtyFit pos,
    by rw [admits_iff ok pre h sender valid,afterReads got]⟩

/-- Serialize the actual quote request from the read trace and dispatch
    it as an entry of the same service at the peer. -/
theorem quoteDispatch {qty : Nat} (fit : qty < 2^256) (peer : Nat) :
    ∃ i, message (.abi peer 0 peerPrice [qty] .abi .closed) = some i ∧
      i.value = 0 ∧ route program i = (.named peerPrice.name,[qty]) := by
  apply Service.Full.peer (by decide +kernel)
  simp [DSL.Signature.accepts,peerPrice,DSL.Ty.fits,fit]

/-- Both payment variants invoke the transfer arm, including when the
    outer order is a Swap. The recipient survives ABI encoding. -/
theorem paidDispatch (e : DSL.Exchange.Exact) {qty deadline recipient : Nat}
    (fit : qty < 2^256) (whenFit : deadline < 2^256) (toFit : recipient < 2^160)
    (peer value : Nat) :
    ∃ i, message (.abi peer value (swap e) [qty,deadline,recipient] .abi .closed) = some i ∧
      i.value = value ∧ route program i = (.named (swap e).name,[qty,deadline,recipient]) := by
  apply Service.Full.peer (by cases e <;> decide +kernel)
  simp [DSL.Signature.accepts,swap,DSL.Ty.fits,fit,whenFit,toFit]

end FormalEVM.Exchange.Route
