import FormalEVM.ThreePool.Math.Loop

/-! Byte obligations for the two relocatable three-coin solver entries.
    All stack arguments are arbitrary words, including zero and the largest
    representable integer. The output equations use the Nat DSL directly. -/
namespace FormalEVM.ThreePool.Math
open IR.Checked
open EVM IR.Region
open DSL.ThreePool.Math (Triple iterate getD solveY)

/-- The initialization proof is shared by the historical schedule and any
    validated replacement for its bounded iteration. -/
abbrev LoopTest := Bytes → Nat → Nat → List Op → Nat → Bool → Bool
abbrev LoopCost := Nat → Nat → Params → Nat → Nat → Nat

def ValidLoop (test : LoopTest) (bill : LoopCost) : Prop :=
  ∀ {c : Bytes} {i : Input} {m : Bytes} {tail : List Nat}
    {reject ret entry v k : Nat} {p : Params},
    reject ∈ jumpdests c → ret ∈ jumpdests c →
    tail.length + 25 ≤ 1024 →
    test c reject entry p.ops (2+p.words.length) p.isD = true →
    0 < k → k ≤ 255 → Words (p.input k v) →
    Returned c i m tail reject ret entry (p.input k v)
      (bill reject entry p k v) (iterate p.step k v)

theorem reference : ValidLoop loop loopGas := @loopPath

def checkY (c : Bytes) (pc reject : Nat) (test : LoopTest := loop) : Bool :=
  decide (pc ∈ jumpdests c ∧ reject ∈ jumpdests c) && sees c pc [.op 0x5b] &&
  Ops.check c reject (pc+1) 4 outSetup &&
  test c reject (Ops.stop reject (pc+1) outSetup) outOps 5 false

def gasY (pc reject x z amp d : Nat) (bill : LoopCost := loopGas) : Nat :=
  let entry := Ops.stop reject (pc+1) outSetup
  1 + (Ops.gas reject outSetup [x,z,amp,d] +
    ((prepareY x z amp d).map fun p => bill reject entry p 255 d).getD 0)

def initD (c : Bytes) (start reject : Nat) (test : LoopTest := loop) : Bool :=
  decide (start ∈ jumpdests c) && sees c start [.op 0x5b] &&
  Ops.check c reject (start+1) 5 invSetup &&
  test c reject (Ops.stop reject (start+1) invSetup) invOps 7 true

def checkD (c : Bytes) (pc start reject : Nat) (test : LoopTest := loop) : Bool :=
  let next := Ops.stop reject (pc+1) sumOps
  decide (pc ∈ jumpdests c ∧ reject ∈ jumpdests c) && sees c pc [.op 0x5b] &&
  Ops.check c reject (pc+1) 4 sumOps &&
  sees c next [.op 0x80,.lit (size start) start,.op 0x57] &&
  sees c (next+1+1+size start+1) (clean false) && initD c start reject test

def initGas (start reject s x y z amp : Nat) (bill : LoopCost := loopGas) : Nat :=
  let entry := Ops.stop reject (start+1) invSetup
  1 + (Ops.gas reject invSetup [s,x,y,z,amp] +
    ((prepareD s x y z amp).map fun p => bill reject entry p 255 s).getD 0)

def gasD (_pc start reject : Nat) (b : Triple) (amp : Nat) (bill : LoopCost := loopGas) : Nat :=
  1 + (Ops.gas reject sumOps [b.x,b.y,b.z,amp] +
    ((sum b).map fun s => 3 + (pushFee start + 10) +
      if s = 0 then cleanFee false else initGas start reject s b.x b.y b.z amp bill).getD 0)

private theorem y_mode {x z amp d : Nat} {p : Params}
    (h : prepareY x z amp d = some p) : p.isD = false := by
  simp only [prepareY,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := h
  rfl

private theorem d_mode {s x y z amp : Nat} {p : Params}
    (h : prepareD s x y z amp = some p) : p.isD = true := by
  simp only [prepareD,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := h
  rfl

variable {c : Bytes} {i : Input} {m : Bytes} {tail : List Nat}
  {reject ret pc start amp x z d : Nat} {b : Triple}

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

theorem runYWith {criterion : LoopTest} {bill : LoopCost} (validLoop : ValidLoop criterion bill)
    (ok : checkY c pc reject criterion = true) (target : ret ∈ jumpdests c)
    (room : tail.length + 25 ≤ 1024)
    (wx : x < modulus) (wz : z < modulus) (wa : amp < modulus) (wd : d < modulus) :
    Returned c i m tail reject ret pc [x,z,amp,d] (gasY pc reject x z amp d bill)
      (solveY x z amp d) := by
  simp only [checkY,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨_,valid⟩,enter⟩,ops⟩,body⟩ := ok
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at enter
  have run := Ops.path (i:=i) (m:=m) (tail:=ret::tail) (xs:=[x,z,amp,d]) valid
    (by simp; omega) (by simp [wx,wz,wa,wd]) ops
  rw [out_correct] at run
  rw [output,gasY]
  refine Returned.before (dest:=pc+1) (ys:=[x,z,amp,d]) (paid:=1) ?_
    (destination enter.1 (by simp; omega))
  refine Runs.after (stack:=fun p => p.input 255 d) run ?_
  intro p init w
  refine validLoop valid target room ?_ (by decide) (by decide) w
  have mode := y_mode init
  cases p <;> simp [Params.isD] at mode <;> exact body

private theorem initialized {s y : Nat} {criterion : LoopTest} {bill : LoopCost}
    (validLoop : ValidLoop criterion bill) (ok : initD c start reject criterion = true)
    (valid : reject ∈ jumpdests c) (target : ret ∈ jumpdests c)
    (room : tail.length + 25 ≤ 1024) (words : Words [s,x,y,z,amp]) :
    Returned c i m tail reject ret start [s,x,y,z,amp] (initGas start reject s x y z amp bill)
      (do let p ← prepareD s x y z amp; iterate p.step 255 s) := by
  simp only [initD,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,enter⟩,ops⟩,body⟩ := ok
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at enter
  have run := Ops.path (i:=i) (m:=m) (tail:=ret::tail) valid (by simp; omega) words ops
  rw [inv_correct] at run
  rw [initGas]
  refine Returned.before (dest:=start+1) (ys:=[s,x,y,z,amp]) (paid:=1) ?_
    (destination enter.1 (by simp; omega))
  refine Runs.after (stack:=fun p => p.input 255 s) run ?_
  intro p init w
  refine validLoop valid target room ?_ (by decide) (by decide) w
  have mode := d_mode init
  cases p <;> simp [Params.isD] at mode <;> exact body

theorem runDWith {criterion : LoopTest} {bill : LoopCost} (validLoop : ValidLoop criterion bill)
    (ok : checkD c pc start reject criterion = true) (target : ret ∈ jumpdests c)
    (room : tail.length + 25 ≤ 1024) (fit : b.Fits) (wa : amp < modulus) :
    Returned c i m tail reject ret pc [b.x,b.y,b.z,amp] (gasD pc start reject b amp bill)
      (getD b amp) := by
  simp only [checkD,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨_,valid⟩,enter⟩,ops⟩,branch⟩,done⟩,init⟩ := ok
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at enter branch
  obtain ⟨dup,⟨op,val⟩,j,_⟩ := branch
  have dest : start ∈ jumpdests c := by
    simp only [initD,Bool.and_eq_true,decide_eq_true_eq] at init
    exact init.1.1.1
  have w : Words [b.x,b.y,b.z,amp] := by
    simp only [words_cons,words_nil,and_true]
    exact ⟨fit.1,fit.2.1,fit.2.2,wa⟩
  have run := Ops.path (i:=i) (m:=m) (tail:=ret::tail) valid (by simp; omega) w ops
  rw [sum_correct] at run
  rw [invariant,gasD]
  refine Returned.before (dest:=pc+1) (ys:=[b.x,b.y,b.z,amp]) (paid:=1) ?_
    (destination enter.1 (by simp; omega))
  refine Runs.after (stack:=fun s => [s,b.x,b.y,b.z,amp]) run ?_
  intro s _ ws
  let next := Ops.stop reject (pc+1) sumOps
  let xs := s::b.x::b.y::b.z::amp::ret::tail
  have q : Path c i ⟨next,xs,m⟩ 3 ⟨next+1,s::xs,m⟩ := by
    refine Path.first (g:=3) ?_ (by simp [xs]; omega) (.refl _)
    simp only [step,next,dup]; rfl
  have path := q.trans (test (by simp [xs]; omega) op val j dest)
  by_cases empty : s = 0
  · rw [ite_eq_left empty] at path
    simp only [ite_eq_left empty]
    subst s
    exact ⟨by decide,path.trans (clean4 done target room 0 b.x b.y b.z amp)⟩
  · rw [ite_eq_right empty] at path
    simp only [ite_eq_right empty]
    exact (initialized validLoop init valid target room ws).before path

theorem runY (ok : checkY c pc reject = true) (target : ret ∈ jumpdests c)
    (room : tail.length + 25 ≤ 1024)
    (wx : x < modulus) (wz : z < modulus) (wa : amp < modulus) (wd : d < modulus) :
    Returned c i m tail reject ret pc [x,z,amp,d] (gasY pc reject x z amp d)
      (solveY x z amp d) :=
  runYWith reference ok target room wx wz wa wd

theorem runD (ok : checkD c pc start reject = true) (target : ret ∈ jumpdests c)
    (room : tail.length + 25 ≤ 1024) (fit : b.Fits) (wa : amp < modulus) :
    Returned c i m tail reject ret pc [b.x,b.y,b.z,amp] (gasD pc start reject b amp)
      (getD b amp) :=
  runDWith reference ok target room fit wa

end FormalEVM.ThreePool.Math
