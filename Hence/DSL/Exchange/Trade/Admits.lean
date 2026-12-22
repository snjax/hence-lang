import Hence.DSL.Exchange.Trade.Entry

namespace Hence.DSL.Exchange.Full.Trade
open Liquidity
open Service (Answer)

variable {a : Ambient} {s t : State} {rs : List Answer} {caller : Nat} {static : Bool}
    {order : Order} {o : Service.Outcome}

theorem Order.bounds (ok : a.Valid) (sender : caller < 2^160) (valid : order.Valid) :
    let d := order.trade a caller
    d.amount < 2^256 ∧ d.limit < 2^256 ∧ d.recipient < 2^160 ∧
      (d.silent = true → d.direction = .ethToToken ∧ d.exact = .input) := by
  have fits := Nat.lt_of_le_of_lt ok.payment ok.balance
  cases order <;> (try (rename_i to; cases to)) <;> (try cases ‹Exact›)
  all_goals
    simp [Order.Valid,Order.trade] at valid ⊢
    omega

theorem Order.positive (active : order.active a = true) :
    0 < (order.trade a caller).amount := by
  cases order <;> (try cases ‹Exact›)
  all_goals simp [Order.active,Order.trade] at active ⊢ <;> omega

theorem Order.free (active : order.active a = true) :
    (order.trade a caller).direction = .tokenToEth → a.value = 0 := by
  cases order <;> (try cases ‹Exact›)
  all_goals simp [Order.active,Order.trade] at active ⊢ <;> exact active.2.1

theorem Order.values (order : Order) :
    let d := order.trade a caller
    let c := frame a s caller order.args static
    Eval c [] (Build.destination order) d.recipient ∧
      Eval c [] (Build.quantity order) d.amount ∧ Eval c [] (Build.bound order) d.limit := by
  cases order <;> (try (rename_i to; cases to)) <;> (try cases ‹Exact›)
  all_goals exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

/-- Simultaneously characterize successful, reverting and static exchanges
    with the entire list of answers, events and the unchanged local ledger.
    Recipient balances belong to the world executing these requests. -/
theorem admits_iff (ok : a.Valid) (pre : Ambient.Clean s)
    (h : Valid s) (sender : caller < 2^160) (valid : order.Valid) :
    program.admits order.target a {sender := caller,args := order.args,read := s,static} rs o t ↔
      quote a s caller order static rs = some (o,t) := by
  apply Matches.admits ok pre h sender _ o t
  rw [Build.gate order a s caller static rs valid]
  unfold quote
  split
  · rename_i active
    obtain ⟨nf,mf,dest,quiet⟩ := Order.bounds ok sender valid
    obtain ⟨ht,hn,hm⟩ := Order.values (a := a) (s := s) (caller := caller) (static := static) order
    exact reserve _ _ ok pre h sender nf mf dest quiet (Order.free active) ht hn hm order.strict
  · exact Matches.done pre _ _ _ _

end Hence.DSL.Exchange.Full.Trade
