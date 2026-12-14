import FormalEVM.Liquidity.CommitRelease
import FormalEVM.Liquidity.CommitPaths

namespace FormalEVM.Liquidity.Commit
open EVM DSL.Examples.V1
open V1 (swapTopic swapLog)
open V1.Commit (combine appendLog packCost tradeMem reply tradeStart tradeEnd traded tradeFee tradeReceipt)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

variable {x y dx dy : Nat}

theorem newReserves (i : Input) (e : Storage.Env) (s : Storage.State)
    (d : Direction) (mode : Nat) (m : Bytes)
    (plus : x + dx < 2^128) (minus : dy ≤ y) (small : y - dy < 2^128) :
    Storage.Plain code i e ⟨732,[dx,dy,x,y,d.inAsset,mode],m⟩ s (packCost d)
      ⟨752,[0,V1.Quote.reserves d (x+dx) (y-dy),d.inAsset,mode],m⟩ s := by
  have h := changeReserves i e s dx dy x y d.inAsset mode m
  have sub : (y + modulus - dy) % modulus = y - dy := by
    rw [show y + modulus - dy = y - dy + modulus by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (Nat.lt_trans small (by decide : 2^128 < modulus))]
  rw [sub,Nat.mod_eq_of_lt (Nat.lt_trans plus (by decide : 2^128 < modulus))] at h
  cases d
  · have p := pack i e s (y-dy) (x+dx) 30 mode m
    rw [combine plus small] at p
    exact Storage.join h p
  · have p := pack i e s (x+dx) (y-dy) 40 mode m
    rw [combine small plus] at p
    exact Storage.join (Storage.join h (rev i e s (y-dy) (x+dx) 40 mode m)) p

theorem chooseReturn (i : Input) (e : Storage.Env) (s : Storage.State) (buy : Bool) (dx dy : Nat) :
    Storage.Plain code i e ⟨757,[buy.toNat],tradeMem dx dy⟩ s 18
      ⟨766,[if buy then 32 else 64,32],tradeMem dx dy⟩ s := by
  cases buy <;> exact choose i e s _ _

theorem returned (i : Input) (buy : Bool) (dx dy : Nat) :
    EVM.step code i ⟨766,[if buy then 32 else 64,32],tradeMem dx dy⟩ =
      .halt 0 false (reply buy dx dy) := by
  have len : (tradeMem dx dy).length = 128 := by simp [tradeMem]
  change Action.halt (expand (tradeMem dx dy) (if buy then 32 else 64) 32) false
    (slice (tradeMem dx dy) (if buy then 32 else 64) 32) = _
  rw [expand,len]
  cases buy <;> rfl

theorem swapBinding : read 32 (code.drop 695) = swapTopic := by decide +kernel
attribute [local irreducible] swapTopic

variable (i : Input) (e : Storage.Env) (s : Storage.State)

theorem logTrade (w : e.static = false) (x y dx dy asset mode : Nat) :
    Storage.Plain code i e
      ⟨688,[dx,dy,x,y,asset,mode],write 32 1 ++ write 32 e.caller ++ write 32 dy ++ write 32 dx⟩
      s (23 + 2012) ⟨732,[dx,dy,x,y,asset,mode],tradeMem dx dy⟩
      (appendLog s (swapLog e.self e.caller asset dx dy)) := by
  let m := tradeMem dx dy
  have len : m.length = 128 := by simp [m,tradeMem]
  have h := tradeData i e s dx dy x y asset mode e.caller
  rw [swapBinding] at h
  refine Storage.join h (Storage.one ?_ (by simp))
  change Storage.extra 0xa3 e
    ⟨731,[32,64,swapTopic,e.caller,asset,dx,dy,x,y,asset,mode],m⟩ s = _
  simp only [Storage.extra,w,expand,Storage.extend,len]
  rfl

theorem trade (w : e.static = false) (d : Direction) (buy : Bool)
    (plus : x + dx < 2^128) (minus : dy ≤ y) (small : y - dy < 2^128) :
    Storage.Measured code i e (tradeStart e d buy x y dx dy) s (tradeFee e s d x y dx dy)
      (tradeEnd buy dx dy) (traded e s d x y dx dy) := by
  have h := logTrade i e s w x y dx dy d.inAsset buy.toNat
  have k := Storage.join h (newReserves i e _ d buy.toNat _ plus minus small)
  have write := k.trans (Storage.writeStep rfl w (by simp))
  exact write.trans (tradeUnlock i e _ _ _ _)


open World World.Execution
variable {p : Process} {d : Direction} {buy : Bool}

theorem tradeExec (installed : image p = code) (w : p.env.readOnly = false)
    (cpu : p.cpu = tradeStart (context p.journal p.env) d buy x y dx dy)
    (plus : x + dx < 2^128) (minus : dy ≤ y) (small : y - dy < 2^128) (entry : State) :
    eval entry p = some (tradeReceipt p d buy x y dx dy entry) := by
  have path := trade (Pure.input p.env) (context p.journal p.env)
    (project p.journal p.env.owner) w d buy plus minus small
  rw [←cpu] at path
  exact release (extra := 18) installed w path rfl (by simp)
    (fun i e s => chooseReturn i e s buy dx dy) (fun i => returned i buy dx dy) entry

end FormalEVM.Liquidity.Commit
