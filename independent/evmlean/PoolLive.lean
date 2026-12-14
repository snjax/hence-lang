import PoolAllowed
import PoolReserve
import PoolSound

/-! Progress for the nine entry points using only the successful plans of
    the mathematical pool and its two token books. -/
namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State)
open FormalEVM.EVM
open FormalEVM.V1 (code Decodes Method)
open FormalEVM.DSL.Examples.V1 (Direction)
open Slots.Message (Request)
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

variable {ka kb : Token.Scope} {s : State} {z a b : DSL.State}
  {d : Direction} {buy : Bool} {m : Method} {out : Result}

theorem seed.live (h : seed s (Slots.project s) out)
    (model : Agreement ka kb s z a b) (mounted : Mounted s)
    (left : Tracks ka (sender s)) (right : Tracks kb (sender s))
    (depth : s.executionEnv.depth < 1024) (plan : Realizable s .seed z a b)
    (funds : fundedCost (seedSetup (Slots.project s) + 23+2+19+5) ≤ gas s) :
    Success out := by
  obtain ⟨empty,good,rw⟩ := plan.seedAllowed model mounted
  dsimp only [seed] at h
  rw [ite_eq_left empty,ite_eq_left good] at h
  unfold seedRun at h
  obtain ⟨_,_,ha,hb⟩ := plan.delivers (model.seed mounted empty good rw)
  obtain ⟨_,paid,settled⟩ := h.funded rw depth model.valid.left model.valid.right
    model.first model.second left right (by decide) (by decide) ha hb
    (by decide) (by decide) funds
  exact seedSettlement.funded settled paid

private theorem authorizeTrade {a' b' : DSL.State}
    (h : V1.Committed (exchange d buy s z) a b a' b') :
    Authorized (collect s (debit d buy s z)) (pick d a b) (pick d a' b') ∧
      Authorized (send s (debit d buy s z) (credit d buy s z)) (pick d b a) (pick d b' a') := by
  cases d <;> exact h

theorem trade.live (h : trade s (Slots.project s) d buy (z d.input) (z d.output) out)
    (model : Agreement ka kb s z a b) (mounted : Mounted s)
    (left : Tracks ka (sender s)) (right : Tracks kb (sender s))
    (depth : s.executionEnv.depth < 1024) (plan : Realizable s (V1.Quote.trade d buy) z a b)
    (funds : fundedCost (tradeCost s (Slots.project s) d buy (z d.input) (z d.output)) ≤ gas s) :
    Success out := by
  obtain ⟨good,rw⟩ := plan.tradeAllowed mounted
  dsimp only [trade] at h
  rw [ite_eq_left good] at h
  unfold tradeRun at h
  obtain ⟨_,_,approved⟩ := plan.delivers (model.exchange (d:=d) mounted good rw).1
  obtain ⟨ha,hb⟩ := authorizeTrade approved
  obtain ⟨assetA,bookA,assetB,bookB⟩ := pickAssets d model
  obtain ⟨keysA,keysB⟩ := pickKeys d left right
  obtain ⟨_,paid,settled⟩ := h.funded rw depth assetA assetB bookA bookB keysA keysB
    (by cases d <;> decide) (by cases d <;> decide) ha hb (by decide) (by decide) funds
  exact tradeSettlement.funded settled paid

theorem readOnly.live {q : V1.View.Query} (h : readOnly s (Slots.project s) z q out)
    (funds : viewCost q (Pure.input s) (Slots.project s) ≤ gas s) : Success out := by
  dsimp only [readOnly,Answer] at h
  rw [ite_eq_right (Nat.not_lt_of_ge funds)] at h
  obtain ⟨t,data,eq,_⟩ := h
  exact ⟨t,data,eq⟩

def required (s : State) (m : Method) (z : DSL.State) :=
  let st := Slots.project s
  let a := z (.scalar "reserveA")
  let b := z (.scalar "reserveB")
  match m with
  | .seed => fundedCost (seedSetup st+23+2+19+5)
  | .reservesA => viewCost .a (Pure.input s) st
  | .reservesB => viewCost .b (Pure.input s) st
  | .totalShares => viewCost .shares (Pure.input s) st
  | .balanceOf => viewCost .units (Pure.input s) st
  | .swapA => fundedCost (tradeCost s st .aToB false a b)
  | .swapB => fundedCost (tradeCost s st .bToA false b a)
  | .buyB => fundedCost (tradeCost s st .aToB true a b)
  | .buyA => fundedCost (tradeCost s st .bToA true b a)

/-- The views do not make any child calls. -/
def Room (s : State) (m : Method) := responses m ≠ [] → s.executionEnv.depth < 1024

theorem Classified.live (h : Classified s (Slots.project s) z out)
    (model : Agreement ka kb s z a b) (mounted : Mounted s)
    (left : Tracks ka (sender s)) (right : Tracks kb (sender s))
    (free : (lock s).toNat = 0) (dec : Decodes m (Pure.input s))
    (plan : Realizable s m z a b) (depth : Room s m) (funds : required s m z ≤ gas s) :
    Success out := by
  rcases h with ⟨bad,_⟩|⟨_,_,⟨miss,_⟩|⟨k,_,unique,result⟩⟩
  · exact False.elim (bad.elim (· free) (· dec.1))
  · exact False.elim (miss m dec)
  have eq := unique m dec
  subst k
  cases m with
  | seed => exact seed.live result model mounted left right (depth (by decide)) plan funds
  | reservesA => exact readOnly.live (q:=.a) result funds
  | reservesB => exact readOnly.live (q:=.b) result funds
  | totalShares => exact readOnly.live (q:=.shares) result funds
  | balanceOf => exact readOnly.live (q:=.units) result funds
  | swapA => exact trade.live (d:=.aToB) (buy:=false) result model mounted left right (depth (by decide)) plan funds
  | swapB => exact trade.live (d:=.bToA) (buy:=false) result model mounted left right (depth (by decide)) plan funds
  | buyA => exact trade.live (d:=.bToA) (buy:=true) result model mounted left right (depth (by decide)) plan funds
  | buyB => exact trade.live (d:=.aToB) (buy:=true) result model mounted left right (depth (by decide)) plan funds

/-- If the DSL pool plan and all its token transfers are possible, the
    funded message succeeds in Ethereum.EVM.Ξ and at the message boundary. -/
theorem progress {q : Request} (installed : Pure.Installed q.accounts q.target code)
    (small : q.raw.data.toList.length < modulus) (mounted : Mounted (q.start code))
    (model : Agreement ka kb (q.start code) z a b)
    (left : Tracks ka q.source.val) (right : Tracks kb q.source.val)
    (free : (lock (q.start code)).toNat = 0) (dec : Decodes m (Pure.input (q.start code)))
    (plan : Realizable (q.start code) m z a b) (depth : Room (q.start code) m)
    (funds : required (q.start code) m z ≤ q.gas.toNat) :
    ∃ t data, reference (q.start code) (q.gas.toNat+1) = .ok (.success t data) ∧
      q.xi code = exit (.ok (.success t data)) ∧
      q.send = (t.accountMap,t.machineState.gasAvailable.toUInt256,t.substate,true,data) ∧
      Closed (.ok (.success t data)) ∧ Receipt ka kb (q.start code) z a b m t data := by
  obtain ⟨routes,closed,xi,send⟩ := ensemble installed small mounted model left right
  obtain ⟨t,data,ok⟩ := routes.live model mounted left right free dec plan depth funds
  rw [ok] at closed xi send
  obtain ⟨sent,_,k,_,unique,receipt⟩ := send
  have eq := unique m dec
  subst k
  exact ⟨t,data,ok,xi,sent,closed,receipt⟩

end FormalEVM.Bridge.ERC20.Pool
