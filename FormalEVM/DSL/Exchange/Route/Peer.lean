import FormalEVM.DSL.Exchange.Extended
import FormalEVM.DSL.Exchange.Route.Admits
import FormalEVM.DSL.Exchange.Trade.Admits

namespace FormalEVM.DSL.Exchange.Full.Route
open Service (Answer)
open Liquidity (Trace)

variable {a b : Ambient} {s t : State} {caller qty r wei to deadline : Nat} {tr : Trace}

/-- This premise is stronger than a well-formed return word. It follows
    from the concrete peer quote method with a successful reserve read. -/
structure Priced (eth reserve qty wei : Nat) : Prop where
  reserveFits : reserve < 2^256
  positive : 0 < wei
  formula : price .output eth reserve qty = .success wei

theorem quoted (ok : a.Valid) (zero : a.value = 0) (clean : Ambient.Clean s) (h : Valid s)
    (sender : caller < 2^160) (fits : qty < 2^256)
    (ran : program.admits (.named peerPrice.name) a
      {sender := caller,args := [qty],read := s,static := true}
      [.abi (.returned r)] ⟨.success [wei],tr⟩ t) :
    t = s ∧ Priced a.balance r qty wei := by
  obtain ⟨priceOK,eq⟩ := (Full.quote_iff ok zero clean h sender fits .ethToToken .output
    [.returned r]).mp ran
  refine ⟨eq,?_⟩
  by_cases z : qty = 0
  · simp [quoteResult,z] at priceOK
  by_cases rf : r < 2^256
  · simp [quoteResult,z,response,rf,ordered,Ambient.inject] at priceOK
    cases val : price .output a.balance r qty with
    | failure => simp [val,Service.liftOutcome] at priceOK
    | success p =>
      simp [val,Service.liftOutcome] at priceOK
      obtain ⟨rfl,_⟩ := priceOK
      refine ⟨rf,?_,val⟩
      simp only [price] at val
      split at val
      · cases val; exact Nat.succ_pos _
      · contradiction
  · simp [quoteResult,z,response,rf,Service.liftOutcome] at priceOK

/-- When the payment equals the previous quote, the ETH balance excluding
    that payment and the new token reserve are unchanged, and the entry is
    enabled, no refund request can intervene before token settlement. This
    conclusion makes no assumption about the token's eventual answer. -/
theorem fill {rs : List Answer} {out : Service.Outcome} {static : Bool}
    (ok : b.Valid) (clean : Ambient.Clean s) (h : Valid s)
    (sender : caller < 2^160) (fits : qty < 2^256) (limit : deadline < 2^256)
    (dest : to < 2^160)
    (active : (Trade.Order.ether .output qty deadline (some to)).active b = true)
    (priceOK : Priced (b.balance - b.value) r qty b.value) :
    program.admits (.named (swap .output).name) b
      {sender := caller,args := [qty,deadline,to],read := s,static}
      (.abi (.returned r)::rs) out t ↔
      Trade.sellETH s static caller to b.value qty [b.value] rs
        [.call (.abi (token s) 0 balanceOf [b.self] .abi .closed) (.abi (.returned r))] =
      some (out,t) := by
  let order := Trade.Order.ether .output qty deadline (some to)
  have valid : order.Valid := ⟨fits,limit,by simp [dest]⟩
  have rf : balanceOf.output.fits r = true := decide_eq_true priceOK.reserveFits
  change program.admits order.target b {sender := caller,args := order.args,read := s,static}
      (.abi (.returned r)::rs) out t ↔ _
  rw [Trade.admits_iff ok clean h sender valid]
  simp only [Trade.quote,show order.active b = true from active,ite_true,Liquidity.ask,rf]
  simp [order,Trade.Order.trade,ordered,priceOK.formula,Trade.priced,Trade.settleAt,Trade.settle]

/-- Compose the actual child entry points. The quote does not change the
    peer LP state. The same two reserves are supplied for the fill, which
    may still fail on the token interaction. -/
theorem quotedFill {u : State} {rs : List Answer} {out : Service.Outcome} {static : Bool}
    (query : a.Valid) (zero : a.value = 0) (paid : b.Valid)
    (same : a.balance = b.balance - b.value) (clean : Ambient.Clean s) (h : Valid s)
    (sender : caller < 2^160) (fits : qty < 2^256) (limit : deadline < 2^256)
    (dest : to < 2^160)
    (active : (Trade.Order.ether .output qty deadline (some to)).active b = true)
    (ran : program.admits (.named peerPrice.name) a
      {sender := caller,args := [qty],read := s,static := true}
      [.abi (.returned r)] ⟨.success [b.value],tr⟩ u) :
    0 < b.value ∧ u = s ∧
    (program.admits (.named (swap .output).name) b
      {sender := caller,args := [qty,deadline,to],read := u,static}
      (.abi (.returned r)::rs) out t ↔
      Trade.sellETH s static caller to b.value qty [b.value] rs
        [.call (.abi (token s) 0 balanceOf [b.self] .abi .closed) (.abi (.returned r))] =
      some (out,t)) := by
  obtain ⟨rfl,priceOK⟩ := quoted query zero clean h sender fits ran
  rw [same] at priceOK
  exact ⟨priceOK.positive,rfl,fill paid clean h sender fits limit dest active priceOK⟩

end FormalEVM.DSL.Exchange.Full.Route
