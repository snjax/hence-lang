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

end FormalEVM.V1
