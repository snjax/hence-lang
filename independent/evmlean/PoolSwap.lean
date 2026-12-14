import PoolSeed

namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State)
open FormalEVM.EVM
open FormalEVM.V1 (StorageRep Custody Committed arg)
open FormalEVM.DSL.Examples.V1 (Direction settledPlan exactIn exactOut input_bound)
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

variable {ka kb : Token.Scope} {s t : State} {z a b : DSL.State}
  {data : ByteArray} {st : Storage.State} {d : Direction} {buy : Bool}

def debit (d : Direction) (buy : Bool) (s : State) (z : DSL.State) :=
  V1.Quote.debit (z d.input) (z d.output) buy.toNat (amount s)

def credit (d : Direction) (buy : Bool) (s : State) (z : DSL.State) :=
  V1.Quote.credit (z d.input) (z d.output) buy.toNat (amount s)

def exchange (d : Direction) (buy : Bool) (s : State) (z : DSL.State) :=
  let dx := debit d buy s z
  let dy := credit d buy s z
  (settledPlan d (sender s) dx dy (if buy then dx else dy)).toOutcome

private theorem lengths {x y n l caller : Nat}
    (bound : y ≤ 10^24) (wire : n < 2^256) (fit : l < 2^256)
    (ok : V1.Quote.allowed 256 caller x y buy.toNat n l) :
    V1.Quote.debit x y buy.toNat n < 2^256 ∧ V1.Quote.credit x y buy.toNat n < 2^256 ∧
      V1.Quote.credit x y buy.toNat n ≤ y := by
  cases buy
  · change caller ≠ 256 ∧ 0 < x ∧ 0 < l ∧ l ≤ exactIn x y n at ok
    have le : exactIn x y n ≤ y := by
      by_cases zero : y = 0
      · simp [exactIn,zero]
      exact Nat.le_of_lt (input_bound ok.2.1 (Nat.pos_of_ne_zero zero) n)
    exact ⟨wire, Nat.lt_of_le_of_lt le (Nat.lt_of_le_of_lt bound (by decide : 10^24 < 2^256)),le⟩
  · change caller ≠ 256 ∧ 0 < x ∧ 0 < n ∧ n < y ∧ exactOut x y n ≤ l at ok
    exact ⟨Nat.lt_of_le_of_lt ok.2.2.2.2 fit,wire,Nat.le_of_lt ok.2.2.2.1⟩

private theorem plainExchange {u x l : Nat}
    (h : Custody z a b) (hu : u < 2^160) (hx : x < 2^256) (hl : l < 2^256)
    (bound : z d.output ≤ 10^24)
    (allowed : V1.Quote.allowed 256 u (z d.input) (z d.output) buy.toNat x l) :
    let dx := V1.Quote.debit (z d.input) (z d.output) buy.toNat x
    let dy := V1.Quote.credit (z d.input) (z d.output) buy.toNat x
    DSL.Examples.V1.admits (if buy then d.buy else d.swap) (DSL.Examples.V1.request z u x l)
      DSL.Examples.V1.replies (settledPlan d u dx dy (if buy then dx else dy)).toOutcome
        (d.update z dx dy) := by
  cases buy
  · exact (V1.Quote.swap_iff d h.pool.valid.1 hu hx hl bound).mp
      ((V1.Quote.accepted_iff (mode:=0) (asset:=d.inAsset) (amount:=x) (limit:=l)
        (pool:=256) (caller:=u) (x:=z d.input) (y:=z d.output)).mpr allowed)
  · exact (V1.Quote.buy_iff d h.pool.valid.1 hu hx hl).mp
      ((V1.Quote.accepted_iff (mode:=1) (asset:=d.inAsset) (amount:=x) (limit:=l)
        (pool:=256) (caller:=u) (x:=z d.input) (y:=z d.output)).mpr allowed)

theorem Agreement.exchange (h : Agreement ka kb s z a b) (mounted : Mounted s)
    (good : acceptsTrade s buy (z d.input) (z d.output)) (rw : s.executionEnv.perm = true) :
    let dx := debit d buy s z
    let dy := credit d buy s z
    Step s (V1.Quote.trade d buy) z (Pool.exchange d buy s z) (d.update z dx dy) ∧
      dx < 2^256 ∧ dy < 2^256 ∧ dy ≤ z d.output := by
  have allowed : V1.Quote.allowed 256 (sender s) (z d.input) (z d.output)
      buy.toNat (amount s) (limit s) := by
    simp only [acceptsTrade,Slots.env,mounted.self] at good
    exact good
  have bound : z d.output ≤ 10^24 := by
    obtain ⟨a',b',_⟩ := h.valid.bounds
    cases d
    · exact b'
    · exact a'
  have name : (V1.method (V1.Quote.trade d buy)).name = if buy then d.buy else d.swap := by
    cases d <;> cases buy <;> rfl
  have args : V1.arguments (Pure.input s) (V1.Quote.trade d buy) = [amount s,limit s] := by
    cases d <;> cases buy <;> rfl
  have rs : responses (V1.Quote.trade d buy) = DSL.Examples.V1.replies := by
    cases d <;> cases buy <;> rfl
  dsimp only
  refine ⟨?_,lengths (buy:=buy) bound (amount_lt s) (limit_lt s) allowed⟩
  rw [Step,inputs,name,args,rw,rs]
  exact plainExchange (buy:=buy) (d:=d) h.valid (user s) (amount_lt s) (limit_lt s) bound allowed

def pick {α : Type} (d : Direction) (x y : α) := match d with
  | .aToB => x
  | .bToA => y

theorem pickAssets (d : Direction) (m : Agreement ka kb s z a b) :
    V1.Asset (pick d a b) ∧ Book (pick d ka kb) s.accountMap (inputCoin d) (pick d a b) ∧
    V1.Asset (pick d b a) ∧ Book (pick d kb ka) s.accountMap (outputCoin d) (pick d b a) := by
  cases d
  · exact ⟨m.valid.left,m.first,m.valid.right,m.second⟩
  · exact ⟨m.valid.right,m.second,m.valid.left,m.first⟩

theorem pickKeys (d : Direction) (left : Tracks ka (sender s)) (right : Tracks kb (sender s)) :
    Tracks (pick d ka kb) (sender s) ∧ Tracks (pick d kb ka) (sender s) := by
  cases d
  · exact ⟨left,right⟩
  · exact ⟨right,left⟩

theorem paidTrade {a' b' : DSL.State} {start : List Storage.Log} {v : State}
    (h : Payments (collect s (debit d buy s z)) (send s (debit d buy s z) (credit d buy s z))
      (inputCoin d) (outputCoin d) (pick d ka kb) (pick d kb ka)
      (pick d a b) (pick d b a) a' b' start v) :
    ∃ u w, Committed (exchange d buy s z) a b u w ∧
      Children (exchange d buy s z) a b u w start (journal v) ∧
      Book ka v.accountMap 30 u ∧ Book kb v.accountMap 40 w := by
  obtain ⟨middle,first,second⟩ := h.logs
  cases d
  · exact ⟨a',b',⟨first.child,second.child⟩,⟨middle,first,second⟩,h.first,h.second⟩
  · exact ⟨b',a',⟨first.child,second.child⟩,⟨middle,first,second⟩,h.second,h.first⟩

theorem answer (d : Direction) (buy : Bool) (dx dy : Nat) :
    V1.Commit.reply buy dx dy = encoded (V1.Quote.trade d buy) (if buy then dx else dy) := by
  cases d <;> cases buy <;> rfl

theorem trade.sound (h : trade s (Slots.project s) d buy (z d.input) (z d.output)
    (.ok (.success t data)))
    (model : Agreement ka kb s z a b) (mounted : Mounted s)
    (left : Tracks ka (sender s)) (right : Tracks kb (sender s)) :
    Receipt ka kb s z a b (V1.Quote.trade d buy) t data := by
  dsimp only [trade] at h
  split at h
  case isFalse => exact False.elim h.impossible
  rename_i good
  unfold tradeRun at h
  obtain ⟨assetA,bookA,assetB,bookB⟩ := pickAssets d model
  obtain ⟨keysA,keysB⟩ := pickKeys d left right
  obtain ⟨v,u,w,rw,env,prior,paid,_,last⟩ := h.succeeds (model.rep.stable rfl rfl rfl)
    assetA assetB bookA bookB keysA keysB (by cases d <;> decide) (by cases d <;> decide)
  obtain ⟨bytes,hist,same,other⟩ := last.result
  obtain ⟨a',b',approved,logs,postA,postB⟩ := paidTrade (d:=d) (s:=s) (z:=z) (buy:=buy)
    (a:=a) (b:=b) (ka:=ka) (kb:=kb) paid
  obtain ⟨step,dx,dy,small⟩ := model.exchange (d:=d) mounted good rw
  obtain ⟨valid,surplus⟩ := model.valid.call step approved
  obtain ⟨ha,hb⟩ := V1.Custody.trade_bounds d valid
  have word := tradePacked d (Nat.lt_of_le_of_lt ha (by decide)) small
    (Nat.lt_of_le_of_lt hb (by decide))
  have self : (Slots.env v).self = 256 := by rw [Slots.env,env,mounted.self];rfl
  have caller : (Slots.env v).caller = sender s := by rw [Slots.env,env];rfl
  let dx' := debit d buy s z
  let dy' := credit d buy s z
  have rep := StorageRep.trade d (post:=exchangeStore (Slots.env v) (Slots.project v)
    d (z d.input) (z d.output) dx' dy') prior valid word rfl rfl
  refine ⟨_,_,a',b',if buy then dx' else dy',journal v,_,step,rfl,
    bytes.trans (answer d buy dx' dy'),approved,logs,
    V1.trade_logs 256 d (result:=if buy then dx' else dy') (user s) dx dy,?_,same.trans env,
    ⟨valid,finalRep hist rep,?_,?_⟩,surplus⟩
  · rw [←self,←caller]; exact hist.logs.symm
  · exact postA.same (other 30 (by rw [env,mounted.self];decide))
  · exact postB.same (other 40 (by rw [env,mounted.self];decide))

end FormalEVM.Bridge.ERC20.Pool
