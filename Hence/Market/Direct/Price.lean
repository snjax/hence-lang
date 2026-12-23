import Hence.Market.Direct.Before
import Hence.Market.Price
import Hence.Exchange.Trade

namespace Hence.Market.Direct
open EVM World.Execution DSL.Exchange DSL.Exchange.Full.Trade

set_option maxRecDepth 14000
set_option maxHeartbeats 620000

/-- All shared price bounds compare a lower amount to an upper amount.
    Strictness costs one ISZERO unless settlement can also shorten the stack path. -/
def withinPrice (strict : Bool) (lo hi : Nat) := if strict then lo < hi else lo ≤ hi

instance (strict : Bool) (lo hi : Nat) : Decidable (withinPrice strict lo hi) := by
  unfold withinPrice
  split <;> infer_instance

abbrev payoutOK := withinPrice payoutStrict
def payoutFailure := if payoutStrict then 26 else 23

abbrev saleOK (side : Exact) := withinPrice (saleStrict side)
def saleFailure (side : Exact) := if saleStrict side then 29 else 26
def saleCost (side : Exact) := saleFailure side + (if side == .input then 20 else 12)

namespace Arm

def preCost : Arm → Nat
  | .ether .input _ | .receive => 54
  | .ether .output _ => 58
  | .token .. => 31

def pair (d : Snapshot) (r : Nat) (k : Arm) :=
  Exchange.Trade.reserves (k.trade d).direction (d.balance-d.input.value) r

def result (d : Snapshot) (r : Nat) (k : Arm) : DSL.Result :=
  let t := k.trade d
  ordered t.direction t.exact (d.balance-d.input.value) r t.amount

def quoteFee (d : Snapshot) (r : Nat) (k : Arm) :=
  k.preCost + Price.cost (k.trade d).exact (k.result d r)

def afterQuote (d : Snapshot) (m : Bytes) (r : Nat) (k : Arm) :=
  let t := k.trade d
  let pair := k.pair d r
  Price.landingAt m k.price (k.stack d)
    (Exchange.Price.evaluate t.exact pair.1 pair.2 t.amount) (k.result d r)

theorem quoteReturn (k : Arm) : k.price ∈ jumpdests code := by
  rw [destinations]
  cases k <;> (try cases ‹Exact›) <;> simp only [price] <;> decide

theorem little (d : Snapshot) (k : Arm) : (k.stack d).length ≤ 2 := by
  cases k <;> (try cases ‹Exact›) <;> simp [stack]

end Arm

variable {d : Snapshot} {k : Arm} {m : Bytes} {r : Nat}

theorem prePrice (ok : (env d).Valid) (active : (k.order d).active (env d) = true)
    (len : m.length = 64) (rd : EVM.read 32 m = r) :
    let t := k.trade d
    let pair := k.pair d r
    ReadPath code d ⟨k.reserve,k.stack d,m⟩ k.preCost
      ⟨Price.entry t.exact,pair.1::pair.2::t.amount::k.price::k.stack d,m⟩ := by
  dsimp only
  have free : (k.trade d).direction = .tokenToEth → d.input.value = 0 :=
    Order.free active
  cases k with
  | ether e to =>
    cases e
    · exact beforeEtherIn d _ r m len rd ok _
    · exact beforeEtherOut d _ r m len rd ok
  | token e to =>
    unfold Arm.pair
    rw [free rfl,Nat.sub_zero]
    cases e
    · exact beforeTokenIn d _ r m len rd
    · exact beforeTokenOut d _ r m len rd
  | receive => exact beforeEtherIn d _ r m len rd ok _

/-- The reserve is the observed static return word. This imposes no
    ERC-20 honesty assumption. Both zero liquidity and arithmetic overflow
    have a checked path to the same rejection handler at 63. -/
theorem quoted (ok : (env d).Valid) (sender : d.caller < 2^160)
    (valid : (k.order d).Valid) (active : (k.order d).active (env d) = true)
    (len : m.length = 64) (rd : EVM.read 32 m = r) :
    ReadPath code d ⟨k.reserve,k.stack d,m⟩ (k.quoteFee d r) (k.afterQuote d m r) := by
  have eth : d.balance - d.input.value < modulus :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) ok.balance
  have received : r < modulus := rd ▸ EVM.read_lt 32 m
  have rn := Order.bounds ok sender valid
  have sn := k.little d
  have range : (k.pair d r).1 < modulus ∧ (k.pair d r).2 < modulus := by
    unfold Arm.pair
    cases (k.trade d).direction
    · exact ⟨eth,received⟩
    · exact ⟨received,eth⟩
  have price := Price.run (k.trade d).exact d.input m _ _ _ k.price (k.stack d)
    range.1 range.2 rn.1 (.inl (Order.positive active)) k.quoteReturn (by omega)
  refine ReadPath.trans (prePrice ok active len rd) (.pure ?_)
  unfold Arm.afterQuote Arm.result
  rw [Exchange.Trade.same]
  exact price

end Hence.Market.Direct
