import Hence.Market.Layout
import Hence.Market.Direct.Pay
import Hence.Market.Direct.Token

namespace Hence.Market.Direct
open World World.Execution
open Liquidity (Origin Live)
open DSL.Exchange.Full.Liquidity (Trace)
open DSL.Exchange.Full.Trade
set_option maxRecDepth 40000
set_option maxHeartbeats 800000
attribute [local irreducible] arg

variable {o : Origin} {p : Process} {tr : Trace} {m : Bytes}
  {sold bought n : Nat} {to : Address} {a : DSL.Ambient}

theorem Checks.payTokens (h : Live o p o.source)
    (cpu : p.cpu = ⟨Layout.payEth,[sold,bought,n,to.val],m⟩)
    (mem : m.length = 64) (fit : sold < 2^256) (self : p.env.owner.val = a.self) :
    Checks o p tr (fun rs =>
      sellToken a o.source false p.env.sender.val to.val sold bought n rs tr) := by
  apply Checks.advance (sendEther (snapshot p) m n to.val sold bought p h.img rfl cpu) rfl
  unfold sellToken
  refine Checks.pay (to:=to) (pc:=Layout.sendEth) (m:=m) (tail:=[sold,bought,n,to.val])
    (h.step _ _) rfl mem (by simp) (.inr rfl) ?_
  intro q live pos same t
  have halt := Checks.collectTokens (tr:=t) (to:=to) live pos mem fit
  rw [same] at halt
  rw [←self]
  exact halt

theorem Checks.deliverExact (h : Live o p o.source)
    (cpu : p.cpu = ⟨2353,[sold,to.val],m⟩)
    (mem : m.length = 64) (fit : bought < 2^256)
    (buy : arg (snapshot p) 4 = bought) (named : p.env.data.length ≠ 0) :
    Checks o p tr (fun rs =>
      sellETH o.source false p.env.sender.val to.val sold bought [sold] rs tr) := by
  have path := deliver (snapshot p) m sold to.val
  rw [buy] at path
  apply Checks.advance (path p h.img rfl cpu) rfl
  have halt := Checks.deliverTokens (tr:=tr) (to:=to) (n:=sold) (sold:=sold) (m:=m)
    (h.step 10 ⟨2358,[bought,sold,sold,to.val],m⟩) rfl mem fit
  simp only [World.Execution.next,named,↓reduceIte] at halt
  exact halt

private theorem sameArg {d e : Snapshot} (h : d.input.data = e.input.data) :
    arg d 4 = arg e 4 := by unfold arg; rw [h]

theorem Checks.refunding (h : Live o p o.source)
    (cpu : p.cpu = ⟨2332,[sold,to.val],m⟩)
    (mem : m.length = 64) (fit : bought < 2^256)
    (buy : arg (snapshot p) 4 = bought) (named : p.env.data.length ≠ 0)
    (paid : sold ≤ p.env.value) (fits : p.env.value < EVM.modulus) :
    Checks o p tr (fun rs =>
      if 0 < p.env.value-sold then
        DSL.Exchange.Full.Trade.pay o.source false rs tr p.env.sender.val (p.env.value-sold)
          (sellETH o.source false p.env.sender.val to.val sold bought [sold])
      else sellETH o.source false p.env.sender.val to.val sold bought [sold] rs tr) := by
  have start := wantsRefund (snapshot p) m sold to.val paid
  change ReadPath code _ _ _ ⟨if 0 < p.env.value - sold then 2339 else 2353,[sold,to.val],m⟩ at start
  by_cases refund : 0 < p.env.value-sold
  · simp only [refund,↓reduceIte] at start ⊢
    have path := start.trans (refundCall (snapshot p) m sold to.val paid fits)
    apply Checks.advance (path p h.img rfl cpu) rfl
    refine Checks.pay (to:=p.env.sender) (pc:=2348) (m:=m) (tail:=[sold,to.val])
      (h.step _ _) rfl mem (by simp) (.inl rfl) ?_
    intro q live pos same t
    have fr : q.env = {p.env with gas := q.env.gas} := same
    have eq : arg (snapshot q) 4 = arg (snapshot p) 4 := by
      exact sameArg (show q.env.data = p.env.data by rw [fr])
    have qnamed : q.env.data.length ≠ 0 := by rw [fr]; exact named
    have halt := Checks.deliverExact (tr:=t) (to:=to) live pos mem fit (eq.trans buy) qnamed
    rw [fr] at halt
    exact halt
  · simp only [refund,↓reduceIte] at start ⊢
    apply Checks.advance (start p h.img rfl cpu) rfl
    exact Checks.deliverExact (to:=to) (m:=m) (h.step _ _) rfl mem fit buy named

end Hence.Market.Direct
