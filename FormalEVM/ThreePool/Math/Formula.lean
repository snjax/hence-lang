import FormalEVM.DSL.ThreePool.Math
import FormalEVM.IR.Checked.Program

/-! These stack programs carry the five (respectively three) invariant
    parameters unchanged through Newton iterations. Each program is checked
    once for all inputs. Its execution cost may vary on a checked fault. -/
namespace FormalEVM.ThreePool.Math
open IR.Checked
open EVM IR.Region
open DSL.ThreePool.Math (dStep yStep iterate Triple getD solveY mulDiv)

inductive Params
  | inv (a b c u v : Nat)
  | out (b c d : Nat)

def Params.words : Params → List Nat
  | .inv a b c u v => [u,v,a,b,c]
  | .out b c d => [b,c,d]

def Params.step : Params → Nat → Option Nat
  | .inv a b c u v => dStep a b c u v
  | .out b c d => yStep b c d

def sumOps : List Op :=
  [.dup 2,.dup 2,.bin .add,.dup 4,.swap 1,.bin .add]

def invSetup : List Op :=
  [.swap 4,.push 3,.bin .mul,
   .dup 5,.dup 2,.bin .mul,
   .swap 1,.push 1,.swap 1,.bin .sub,
   .swap 2,.push 3,.bin .mul,
   .swap 3,.push 3,.bin .mul,
   .swap 4,.push 3,.bin .mul,
   .swap 5,.push 255,.swap 1]

def invOps : List Op :=
  [.dup 1,.dup 1,.bin .mul,.dup 6,.swap 1,.bin .div,
   .dup 2,.swap 1,.bin .mul,.dup 7,.swap 1,.bin .div,
   .dup 2,.swap 1,.bin .mul,.dup 8,.swap 1,.bin .div,
   .dup 1,.push 3,.bin .mul,.dup 5,.bin .add,
   .dup 3,.dup 7,.bin .mul,.dup 3,.push 4,.bin .mul,
   .swap 1,.bin .add,.swap 2,.pop,.dup 3,.swap 1,.bin .mul,.bin .div]

def outSetup : List Op :=
  [.swap 2,.push 3,.bin .mul,.dup 2,.dup 4,.bin .add,
   .swap 3,.push 3,.bin .mul,.dup 5,.dup 1,.bin .mul,.bin .div,
   .swap 2,.push 3,.bin .mul,.swap 1,.swap 2,.dup 5,.swap 1,.bin .mul,.bin .div,
   .dup 2,.push 3,.bin .mul,.dup 5,.dup 3,.bin .mul,.bin .div,
   .swap 1,.pop,.swap 1,.dup 4,.bin .div,.swap 1,.swap 2,.bin .add,.push 255,.dup 4]

def outOps : List Op :=
  [.dup 1,.dup 1,.bin .mul,.dup 5,.swap 1,.bin .add,
   .dup 2,.push 2,.bin .mul,.dup 5,.swap 1,.bin .add,
   .dup 7,.swap 1,.bin .sub,.swap 1,.bin .div]

def Params.ops : Params → List Op
  | .inv .. => invOps
  | .out .. => outOps

def Params.input (p : Params) (k v : Nat) := v :: k :: p.words

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

theorem Params.correct (p : Params) (k v : Nat) :
    Ops.run p.ops (p.input k v) =
      (do let w ← p.step v; return w :: p.input k v) := by
  cases p <;> simp only [step,dStep,yStep,mulDiv,bind_assoc] <;> rfl

def sum (b : Triple) := do DSL.ThreePool.Math.add (← DSL.ThreePool.Math.add b.x b.y) b.z

def prepareD (s x y z amp : Nat) : Option Params := do
  let ann ← DSL.ThreePool.Math.mul 3 amp
  let u ← DSL.ThreePool.Math.mul ann s
  let v ← DSL.ThreePool.Math.sub ann 1
  let a ← DSL.ThreePool.Math.mul 3 x
  let b ← DSL.ThreePool.Math.mul 3 y
  let c ← DSL.ThreePool.Math.mul 3 z
  return .inv a b c u v

def prepareY (x z amp d : Nat) : Option Params := do
  let ann ← DSL.ThreePool.Math.mul 3 amp
  let s ← DSL.ThreePool.Math.add x z
  let c ← mulDiv d d (← DSL.ThreePool.Math.mul 3 x)
  let c ← mulDiv c d (← DSL.ThreePool.Math.mul 3 z)
  let c ← mulDiv c d (← DSL.ThreePool.Math.mul 3 ann)
  let b ← DSL.ThreePool.Math.add s (← DSL.ThreePool.Math.div d ann)
  return .out b c d

theorem sum_correct (b : Triple) (amp : Nat) :
    Ops.run sumOps [b.x,b.y,b.z,amp] =
      (do let s ← sum b; return [s,b.x,b.y,b.z,amp]) := by
  simp only [sum,bind_assoc]; rfl

theorem inv_correct (s x y z amp : Nat) :
    Ops.run invSetup [s,x,y,z,amp] =
      (do let p ← prepareD s x y z amp; return p.input 255 s) := by
  simp only [prepareD,bind_assoc,pure_bind]; rfl

theorem out_correct (x z amp d : Nat) :
    Ops.run outSetup [x,z,amp,d] =
      (do let p ← prepareY x z amp d; return p.input 255 d) := by
  simp only [prepareY,mulDiv,bind_assoc,pure_bind]; rfl

theorem invariant (b : Triple) (amp : Nat) :
    getD b amp = (do
      let s ← sum b
      if s = 0 then return 0
      let p ← prepareD s b.x b.y b.z amp
      iterate p.step 255 s) := by
  simp only [getD,sum,prepareD,bind_assoc,pure_bind]; rfl

theorem output (x z amp d : Nat) :
    solveY x z amp d = (do
      let p ← prepareY x z amp d
      iterate p.step 255 d) := by
  simp only [solveY,prepareY,bind_assoc,pure_bind]; rfl

end FormalEVM.ThreePool.Math
