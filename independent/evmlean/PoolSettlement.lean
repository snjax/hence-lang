import PoolTrace
import PoolRelease
import PoolStores

/-! Both V1 settlement paths to their terminal instructions. A successful
    path always clears key 0 of transient storage, leaves the other
    accounts alone, and has the exact resulting projection (including
    warm storage keys, logs, and refunds modulo the EVM word size). -/
namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State UInt256)
open FormalEVM.EVM
open FormalEVM.V1 (code arg)
open FormalEVM.V1.Commit
open FormalEVM.DSL.Examples.V1 (Direction)
set_option maxRecDepth 17000
set_option maxHeartbeats 1400000

variable {s t : State} {i : Input} {n : Nat} {a b : Frame} {post : Storage.State}
  {meter : Storage.Meter} {x y dx dy : Nat} {d : Direction} {buy : Bool}

theorem replay (ready : Pure.Ready code i a s) (small : a.memory.length ≤ 2^32)
    (mirror : Slots.Mirror s (Slots.project s)) (budget : gas s < n)
    (region : Slots.Region code i a.pc a.stack)
    (path : Storage.Measured code i (Slots.env s) a (Slots.project s) meter b post) :
    Access s i meter.cost meter.need b post (reference s n) := by
  have first : Resume s i 0 a (reference s n) := by
    rw [Resume,ite_eq_right (Nat.not_lt_zero _)]
    exact ⟨s,n,ready,⟨rfl,rfl,rfl⟩,rfl,budget,rfl⟩
  simpa only [Nat.zero_add,Nat.zero_max] using!
    (first.access mirror small).follow (Nat.le_refl _) region path

def seedSettlement (i : Input) (s : State) (out : Result) :=
  let e := Slots.env s
  let st := Slots.project s
  let bill := seedFee e st (seedWord (arg i 4) (arg i 36))
  lock s = ⟨1⟩ ∧ Settled s bill.cost bill.need 0 [] (initialStore e st (arg i 4) (arg i 36)) out

def tradeSettlement (d : Direction) (buy : Bool) (x y dx dy : Nat) (s : State) (out : Result) :=
  let e := Slots.env s
  let st := Slots.project s
  let bill := exchangeFee e st d x y dx dy
  lock s = ⟨1⟩ ∧ Settled s bill.cost bill.need 18 (reply buy dx dy)
    (exchangeStore e st d x y dx dy) out

theorem seedFinish (ready : Pure.Ready code i (seedStart i (Slots.env s)) s)
    (mirror : Slots.Mirror s (Slots.project s)) (budget : gas s < n)
    (active : lock s = ⟨1⟩) (w : s.executionEnv.perm = true) :
    seedSettlement i s (reference s n) := by
  have writable : (Slots.env s).static = false := by simp only [Slots.env,w,Bool.not_true]
  have reached := replay ready (by simp [seedStart]) mirror budget
    (Slots.Pool.at389 _) (seedPath i _ _ writable)
  exact ⟨active,reached.release w rfl (by simp) (fun _ k r h => stop r h k)⟩

private theorem sendReply {st : Storage.State}
    (r : Slots.Ready code i 757 [buy.toNat] (tradeMem dx dy) t)
    (h : Slots.Mirror t st) (budget : gas t < n) :
    Answer t 18 18 (reply buy dx dy) st (reference t n) := by
  have fresh : Access t i 0 0 ⟨757,[buy.toNat],tradeMem dx dy⟩ st (reference t n) := by
    rw [Access,ite_eq_right (Nat.not_lt_zero _)]
    refine ⟨t,n,r,h,.same ⟨rfl,rfl,rfl⟩,?_,rfl,budget,rfl⟩
    intro e
    have bad := congrArg List.length e
    simp [tradeMem] at bad
  have selected := fresh.more (Slots.Pool.at757 _ _) (chooseReturn i _ _ buy dx dy)
  exact selected.finish rfl (returned i buy dx dy)

theorem tradeFinish (ready : Pure.Ready code i (tradeStart (Slots.env s) d buy x y dx dy) s)
    (mirror : Slots.Mirror s (Slots.project s)) (budget : gas s < n)
    (active : lock s = ⟨1⟩) (w : s.executionEnv.perm = true) :
    tradeSettlement d buy x y dx dy s (reference s n) := by
  have writable : (Slots.env s).static = false := by simp only [Slots.env,w,Bool.not_true]
  have reached := replay ready (by simp [tradeStart]) mirror budget
    (Slots.Pool.at688 _ _ _ _ _ _ _) (tradePath i _ _ writable d buy x y dx dy)
  exact ⟨active,reached.release w rfl (by simp) (fun _ _ r h => sendReply r h)⟩

end FormalEVM.Bridge.ERC20.Pool
