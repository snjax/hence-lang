import FormalEVM.V1.Custody
import FormalEVM.V1.Events
import FormalEVM.V1.View
import FormalEVM.V1.Quote

namespace FormalEVM.V1
open DSL DSL.Examples.V1 EVM

variable {st post : Storage.State} {s next a b a' b' : DSL.State} {lp x y dx dy : Nat}

theorem Custody.fits (h : Custody s a b) :
    s (.scalar "reserveA") < 2^128 ∧ s (.scalar "reserveB") < 2^128 ∧
    s (.scalar "shares") < 2^128 ∧ s (.scalar "initialB") < 2^128 := by
  obtain ⟨ha,hb,hs,hi⟩ := h.bounds
  have small : DSL.Examples.Token.supply < 2^128 := by decide +kernel
  exact ⟨Nat.lt_of_le_of_lt ha small,Nat.lt_of_le_of_lt hb small,
    Nat.lt_of_le_of_lt hs small,Nat.lt_of_le_of_lt hi small⟩

theorem Custody.seed_bounds (h : Custody (seeded lp x y) a b) :
    x ≤ 10^24 ∧ y ≤ 10^24 := by
  obtain ⟨ha,hb,_⟩ := h.bounds
  simpa [seeded,replace,DSL.Examples.Token.supply] using And.intro ha hb

theorem Custody.trade_bounds (d : Direction) (h : Custody (d.update s dx dy) a b) :
    s d.input + dx ≤ 10^24 ∧ s d.output - dy ≤ 10^24 := by
  rw [← d.reserveIn s dx dy,← d.reserveOut s dx dy]
  obtain ⟨ha,hb,_⟩ := h.bounds
  cases d
  · exact ⟨ha,hb⟩
  · exact ⟨hb,ha⟩

theorem StorageRep.seed (h : Custody (seeded lp x y) a b)
    (owner : lp < 2^160) (reserves : post.current 0 = packedReserves x y)
    (issued : post.current 1 = packedReserves x y) (provider : post.current 2 = lp) :
    StorageRep post (seeded lp x y) := by
  obtain ⟨ha,hb,hs,hi⟩ := h.fits
  refine ⟨?_,?_,fun who => ?_,ha,hb,hs,hi,?_⟩ <;>
    simp [seeded,replace,empty,reserves,issued,provider,owner]

theorem StorageRep.trade (d : Direction) (prior : StorageRep st s)
    (h : Custody (d.update s dx dy) a b)
    (reserves : post.current 0 = Quote.reserves d (s d.input + dx) (s d.output - dy))
    (issued : post.current 1 = st.current 1) (provider : post.current 2 = st.current 2) :
    StorageRep post (d.update s dx dy) := by
  obtain ⟨ha,hb,hs,hi⟩ := h.fits
  refine ⟨?_,?_,fun who => ?_,ha,hb,hs,hi,provider.symm ▸ prior.owner⟩
  · cases d <;> simpa [Quote.reserves,Direction.update,Direction.input,Direction.output,
      credit,replace] using reserves
  · cases d <;> simpa [Direction.update,Direction.input,Direction.output,credit,replace]
      using issued.trans prior.issued
  · rw [provider]
    cases d <;> simpa [Direction.update,Direction.input,Direction.output,credit,replace]
      using prior.units who

/-- The pool-local portion of the log, appended after committed child calls.
    Constructors use the exact event schemas, including indexed fields. -/
inductive PoolLogs (self : Nat) : List (String × List Nat) → List Storage.Log → Prop
  | none : PoolLogs self [] []
  | seed {caller x y : Nat}
      (declared : (⟨"Seed",[.address,.uint,.uint],[true,false,false]⟩ : DSL.Event) ∈
        DSL.Examples.V1.events)
      (user : caller < 2^160) (fitsA : x < 2^256) (fitsB : y < 2^256) :
      PoolLogs self [("Seed",[caller,x,y])] [seedLog self caller x y]
  | swap {caller asset dx dy : Nat}
      (declared : (⟨"Swap",[.address,.address,.uint,.uint],[true,true,false,false]⟩ : DSL.Event) ∈
        DSL.Examples.V1.events)
      (user : caller < 2^160) (token : asset < 2^160) (fitsIn : dx < 2^256)
      (fitsOut : dy < 2^256) :
      PoolLogs self [("Swap",[caller,asset,dx,dy])] [swapLog self caller asset dx dy]

theorem seed_logs (self : Nat) (owner : lp < 2^160) (wire : x < 2^256) (fit : y < 2^256) :
    PoolLogs self (seedPlan lp x y).toOutcome.logs [seedLog self lp x y] :=
  .seed (by decide +kernel) owner wire fit

theorem trade_logs {caller result : Nat} (self : Nat) (d : Direction)
    (user : caller < 2^160) (wire : dx < 2^256) (fit : dy < 2^256) :
    PoolLogs self (settledPlan d caller dx dy result).toOutcome.logs
      [swapLog self caller d.inAsset dx dy] :=
  .swap (by decide +kernel) user (by cases d <;> decide) wire fit

/-- Three slot equalities suffice for every path. The matching event selects
    the precise write set. Warmth, refund and child log prefixes may change. -/
def Written (st post : Storage.State) (next : DSL.State) : List (String × List Nat) → Prop
  | [] => post.current 0 = st.current 0 ∧ post.current 1 = st.current 1 ∧
          post.current 2 = st.current 2
  | [("Seed",[caller,a,b])] =>
      post.current 0 = packedReserves a b ∧ post.current 1 = packedReserves a b ∧
      post.current 2 = caller
  | [("Swap",[_,_,_,_])] =>
      post.current 0 = packedReserves (next (.scalar "reserveA")) (next (.scalar "reserveB")) ∧
      post.current 1 = st.current 1 ∧ post.current 2 = st.current 2
  | _ => False

def poolEvents (self : Nat) : List (String × List Nat) → List Storage.Log
  | [("Seed",[caller,a,b])] => [seedLog self caller a b]
  | [("Swap",[caller,token,dx,dy])] => [swapLog self caller token dx dy]
  | _ => []

theorem StorageRep.stable (h : StorageRep st s) (slot0 : post.current 0 = st.current 0)
    (slot1 : post.current 1 = st.current 1) (slot2 : post.current 2 = st.current 2) :
    StorageRep post s :=
  ⟨slot0.trans h.reserves,slot1.trans h.issued,by rw [slot2]; exact h.units,
    h.a,h.b,h.shares,h.initialB,slot2.symm ▸ h.owner⟩

theorem StorageRep.restore {plan : Plan} (self : Nat) (prior : StorageRep st s)
    (move : Movement s plan next) (h : Custody next a b)
    (slots : Written st post next plan.toOutcome.logs) :
    StorageRep post next ∧
      PoolLogs self plan.toOutcome.logs (poolEvents self plan.toOutcome.logs) := by
  cases move with
  | unchanged passive =>
    have noLogs : plan.toOutcome.logs = [] := by
      rcases passive with nil | ⟨why,bad⟩
      · cases res : plan.result <;> simp [Outcome.logs,nil,res]
      · simp [Outcome.logs,bad]
    rw [noLogs] at slots ⊢
    exact ⟨prior.stable slots.1 slots.2.1 slots.2.2,.none⟩
  | seed user _ wire fit _ _ =>
    exact ⟨.seed h user slots.1 slots.2.1 slots.2.2,seed_logs self user wire fit⟩
  | @trade s caller dx dy result d user _ wire fit _ _ _ =>
    refine ⟨.trade d prior h ?_ slots.2.1 slots.2.2,trade_logs self d user wire fit⟩
    rw [← d.reserveIn s dx dy,← d.reserveOut s dx dy]
    cases d <;> exact slots.1

/-- Compositional postcondition for any decoded call. The environment
    supplies admitted token transitions (or parent rollback) and the actual
    slot values. This theorem discharges both representation obligations. -/
theorem StorageRep.call {sender : Nat} {name : String} {args : List Nat} {static : Bool}
    {out : DSL.Outcome} {rs : List Reply} (self : Nat) (prior : StorageRep st s)
    (custody : Custody s a b)
    (step : DSL.Examples.V1.admits name {args,sender,read := s,static} rs out next)
    (commit : Committed out a b a' b')
    (slots : Written st post next out.logs) :
    Custody next a' b' ∧ StorageRep post next ∧
      PoolLogs self out.logs (poolEvents self out.logs) := by
  have h := (custody.call step commit).1
  obtain ⟨plan,rfl,move⟩ := movement custody.pool.valid step
  exact ⟨h,prior.restore self move h slots⟩

end FormalEVM.V1
