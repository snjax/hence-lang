import Hence.DSL.ThreePool.Math
import Hence.IR.Checked.End

/-! Interpolate amplification with the historical direction of rounding.
    Conditional on now being in [start,finish), the duration and both
    endpoint differences are safe. The scaled distance still needs a
    checked product. Before start an underflow takes the common refusal. -/
namespace Hence.ThreePool.Math
open IR.Checked
open EVM IR.Region
open DSL.ThreePool.Math (ramp mulDiv)

/-- For callers which short-circuit before loading the start state. -/
theorem expired {initial future start finish now : Nat} (h : finish ≤ now) :
    ramp initial future start finish now = some future := by
  simp [ramp,h]

namespace Ramp

def enter : List Op := [.dup 5,.dup 5,.raw .gt]
def current : List Op := [.swap 4,.dup 3,.swap 1,.bin .sub,
  .swap 2,.swap 1,.swap 3,.raw .sub,.swap 2,.dup 1,.dup 5,.raw .lt]
def rise : List Op := [.dup 4,.swap 1,.raw .sub,.bin .mul,.raw .div,.swap 1,.raw .add]
def fall : List Op := [.dup 4,.raw .sub,.bin .mul,.raw .div,.swap 1,.raw .sub]

def adjust (a b e d : Nat) := do
  if a < b then DSL.ThreePool.Math.add a (← mulDiv (b-a) e d)
  else DSL.ThreePool.Math.sub a (← mulDiv (a-b) e d)

variable {a b e d t s u : Nat}

theorem eq (a b s u t : Nat) :
    ramp a b s u t =
    (if u ≤ t then some b else do
      let elapsed ← DSL.ThreePool.Math.sub t s
      adjust a b elapsed (u-s)) := by
  by_cases done : u ≤ t
  · simp [ramp,done]
  by_cases before : s ≤ t
  · simp [ramp,adjust,DSL.UInt.subExact,done,DSL.ThreePool.Math.sub,before,show s ≤ u by omega]
  · simp [ramp,done,DSL.ThreePool.Math.sub,before]

private theorem bounded (v e d : Nat) (lt : e < d) : v * e / d ≤ v := by
  have h := Nat.div_le_div_right (c:=d) (Nat.mul_le_mul_left v (by omega : e ≤ d))
  rwa [Nat.mul_div_cancel _ (by omega : d > 0)] at h

theorem rising (wb : b < modulus) (up : a < b) (lt : e < d) :
    Ops.run rise [b,e,d,a] = (do let v ← adjust a b e d; return [v]) := by
  change (do let x ← DSL.ThreePool.Math.mul (Plain.sub.word b a) e
             return [Plain.add.word a (x/d)]) = _
  rw [Plain.sub_word wb (by omega : a ≤ b)]
  simp only [adjust,up,↓reduceIte,mulDiv,bind_assoc,
    DSL.ThreePool.Math.div,Nat.ne_of_gt (by omega : d > 0),DSL.ThreePool.Math.mul]
  split
  · have h := bounded (b-a) e d lt
    have fit : a + (b-a)*e/d < modulus := by omega
    simp [DSL.ThreePool.Math.add,Plain.word,Nat.mod_eq_of_lt fit,show a + (b-a)*e/d < 2^256 from fit]
  · rfl

theorem falling (wa : a < modulus) (dn : ¬a < b) (lt : e < d) :
    Ops.run fall [b,e,d,a] = (do let v ← adjust a b e d; return [v]) := by
  change (do let x ← DSL.ThreePool.Math.mul (Plain.sub.word a b) e
             return [Plain.sub.word a (x/d)]) = _
  rw [Plain.sub_word wa (by omega)]
  simp only [adjust,dn,↓reduceIte,mulDiv,bind_assoc,
    DSL.ThreePool.Math.div,Nat.ne_of_gt (by omega : d > 0),DSL.ThreePool.Math.mul]
  split
  · have h := bounded (a-b) e d lt
    have le : (a-b)*e/d ≤ a := by omega
    simp [DSL.ThreePool.Math.sub,Plain.sub_word wa le,le]
  · rfl

theorem tick (wu : u < modulus) (time : t < u) (a b s : Nat) :
    Ops.run current [a,b,s,u,t] = (do
      let e ← DSL.ThreePool.Math.sub t s
      return [flag (a < b),b,e,u-s,a]) := by
  change (do let e ← DSL.ThreePool.Math.sub t s
             return [flag (a < b),b,e,Plain.sub.word u s,a]) = _
  by_cases h : s ≤ t
  · rw [Plain.sub_word wu (by omega)]
  · simp [DSL.ThreePool.Math.sub,h]

def done : List Op := [.swap 1,.swap 4,.pop,.pop,.pop,.pop]

def liveCheck (c : Bytes) (live up reject : Nat) : Bool :=
  let branch := Ops.stop reject (live+1) current
  label c live && Ops.check c reject (live+1) 5 current && fork c branch up &&
  finish c reject (skip branch up) 4 fall && label c up && finish c reject (up+1) 4 rise

def liveGas (up reject a b s u t : Nat) : Nat :=
  1 + (Ops.gas reject current [a,b,s,u,t] +
    ((DSL.ThreePool.Math.sub t s).map fun e =>
      let xs := [b,e,u-s,a]
      let out := adjust a b e (u-s)
      (pushFee up+10) + if a < b then 1 + finishGas reject rise xs out
                           else finishGas reject fall xs out).getD 0)

variable {c : Bytes} {i : Input} {m : Bytes} {tail : List Nat}
  {pc live up reject ret : Nat}

theorem runLive (ok : liveCheck c live up reject = true) (valid : reject ∈ jumpdests c)
    (target : ret ∈ jumpdests c) (room : tail.length + 25 ≤ 1024)
    (w : Words [a,b,s,u,t]) (time : t < u) :
    Returned c i m tail reject ret live [a,b,s,u,t] (liveGas up reject a b s u t)
      (do let e ← DSL.ThreePool.Math.sub t s;adjust a b e (u-s)) := by
  simp only [liveCheck,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨start,body⟩,branch⟩,down⟩,high⟩,higher⟩ := ok
  have p := Ops.path (tail:=ret::tail) (m:=m) (i:=i) valid (by simp;omega) w body
  simp only [words_cons] at w
  rw [tick w.2.2.2.1 time] at p
  rw [liveGas]
  refine Returned.before (dest:=live+1) (ys:=[a,b,s,u,t]) (paid:=1) ?_
    (label.path start (by simp;omega))
  refine Runs.after (stack:=fun e => [flag (a < b),b,e,u-s,a]) p ?_
  intro e exactTime word
  have lt : e < u-s := by
    simp only [DSL.ThreePool.Math.sub] at exactTime
    split at exactTime
    · injection exactTime;omega
    · contradiction
  have jump := forked (i:=i) (m:=m) (cond:=flag (a < b)) (xs:=b::e::(u-s)::a::ret::tail)
    branch (by simp;omega)
  by_cases increasing : a < b
  · simp only [flag,increasing,↓reduceIte,Nat.one_ne_zero] at jump ⊢
    refine Returned.before (ys:=[b,e,u-s,a]) ?_ jump
    refine Returned.before (ys:=[b,e,u-s,a]) ?_ (label.path high (by simp;omega))
    exact ended higher valid target room (words_cons.mp word).2 (rising w.2.1 increasing lt)
  · simp only [flag,increasing,↓reduceIte] at jump ⊢
    exact (ended down valid target room (words_cons.mp word).2 (falling w.1 increasing lt)).before jump

/-- A caller may branch on expiry before fetching the remaining arguments.
Every invocation must replay that check from its own bytecode. -/
abbrev active (_a _b _s u t : Nat) := t < u

theorem runActive (ok : liveCheck c live up reject = true ∧ reject ∈ jumpdests c)
    (target : ret ∈ jumpdests c) (room : tail.length + 25 ≤ 1024)
    (w : Words [a,b,s,u,t]) (time : active a b s u t) :
    Returned c i m tail reject ret live [a,b,s,u,t] (liveGas up reject a b s u t)
      (ramp a b s u t) := by
  rw [eq,ite_eq_right (Nat.not_le.mpr time)]
  exact runLive ok.1 ok.2 target room w time
end Ramp

open Ramp (enter done current liveGas liveCheck)

def checkRamp (c : Bytes) (pc live up reject : Nat) : Bool :=
  let branch := Ops.stop reject (pc+1) enter
  decide (reject ∈ jumpdests c) && label c pc && Ops.check c reject (pc+1) 5 enter &&
  fork c branch live && finish c reject (skip branch live) 5 done && liveCheck c live up reject

def gasRamp (live up reject a b s u t : Nat) : Nat :=
  1 + (9 + (pushFee live + 10)) +
    if u ≤ t then 25 else liveGas up reject a b s u t

theorem runRamp {c : Bytes} {i : Input} {m : Bytes} {tail : List Nat}
    {pc live up reject ret a b s u t : Nat}
    (ok : checkRamp c pc live up reject = true) (target : ret ∈ jumpdests c)
    (room : tail.length + 25 ≤ 1024) (w : Words [a,b,s,u,t]) :
    Returned c i m tail reject ret pc [a,b,s,u,t]
      (gasRamp live up reject a b s u t) (ramp a b s u t) := by
  simp only [checkRamp,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨valid,start⟩,ops⟩,branch⟩,past⟩,active⟩ := ok
  have p := Ops.path (tail:=ret::tail) (m:=m) (i:=i) valid (by simp;omega) w ops
  change Runs _ _ _ _ _ _ _ _ 9 (some [flag (u > t),a,b,s,u,t]) at p
  have path := (label.path start (by simp;omega)).trans
    (p.2.trans (forked (cond:=flag (u > t)) (xs:=a::b::s::u::t::ret::tail) branch (by simp;omega)))
  rw [gasRamp,Ramp.eq]
  by_cases time : u ≤ t
  · simp only [flag,show ¬u > t by omega,time,↓reduceIte] at path ⊢
    refine Returned.before (ys:=[a,b,s,u,t]) ?_ path
    exact ended (result:=some b) past valid target room w rfl
  · simp only [flag,show u > t by omega,time,↓reduceIte,Nat.one_ne_zero] at path ⊢
    exact (Ramp.runLive active valid target room w (by omega)).before path

end Hence.ThreePool.Math
