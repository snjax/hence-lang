import Hence.IR.Auto.ChainReplay
import Hence.ThreePool.Math.Pricing

namespace Hence.ThreePool.Math.Quote
open EVM IR IR.Auto IR.Auto.FrameProof IR.Checked DSL.ThreePool.Math
theorem coinGet (i : Nat) (hi : i < 3) (x y z : Nat) :
    (Triple.mk x y z).get i = if i = 0 then x else if flag (i = 1) = 0 then z else y := by
  obtain rfl|rfl|rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  all_goals rfl

theorem otherCoin {i j : Nat} (h : valid i j) :
    (3 + modulus - (i+j)%modulus)%modulus = 3-i-j := by
  have := indices h
  rw [Nat.mod_eq_of_lt (a := i+j) (by unfold modulus;omega)]
  unfold modulus
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem rawRate (i : Nat) :
    rate i = if i = 0 then 10^18 else
      (by_elab return Lean.toExpr (pairedScale * precision)) := by
  unfold rate unit
  split <;> rfl

theorem rawDiv (i x : Nat) :
    div x (rate i) = some (x / rate i) := by
  unfold DSL.Checked.div
  rw [rawRate]
  split <;> rfl

theorem rawUnit (i x : Nat) :
    div x (unit i) = some (x / unit i) := by
  unfold DSL.Checked.div unit
  split <;> rfl

theorem selectFlag {p : Prop} [Decidable p] {x y : Nat} :
    (if flag p = 0 then x else y) = (if p then y else x) := by
  by_cases h : p <;> simp [h,flag]


def quoteArgs (u : Bool) : List Nat → Option Nat
  | [x,y,z,a,fee,i,j,dx] => getDy ⟨x,y,z⟩ a fee i j dx u
  | _ => none

def domain : List Nat → Prop
  | [_,_,_,_,_,i,j,_] => valid i j
  | _ => False

def package {c : Bytes} {pc reject : Nat} {tr : Chain} (u : Bool)
    (target : reject ∈ jumpdests c) (ok : tr.check c reject pc = true)
    (formula : ∀ x y z a fee i j dx, valid i j →
      tr.eval (getDy ⟨x,y,z⟩ a fee i j dx u) [x,y,z,a,fee,i,j,dx] 40) : Kernel :=
  tr.kernel c pc reject 8 40 (quoteArgs u) domain target ok (by
    intro args len _ h
    rcases args with _|⟨x,_|⟨y,_|⟨z,_|⟨a,_|⟨fee,_|⟨i,_|⟨j,_|⟨dx,_|⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      try (simp at len; done)
    exact formula x y z a fee i j dx h)

theorem otherBound {i j : Nat} (h : valid i j) : 3-i-j < 3 := by unfold valid at h; omega

macro "match_amount" h:ident "using" "[" divisor:ident "," rateLaw:ident "]" : tactic => `(tactic|
  as_aux_lemma =>
    rw [factored $h]
    have hj := $h.2.1
    have hi := $h.1
    have hk := otherBound $h
    simp (config := {implicitDefEqProofs := false})
      [delta,scaled,afterD,first,second,difference,pay,scale,norm,mulDiv,charge,precision,
       feeDenominator,swapOutput,outputRule,DSL.Checked.Adjustment.apply,DSL.Checked.Bin.eval,Option.bind_assoc,otherCoin $h,coinGet _ hi,coinGet _ hj,coinGet _ hk,
       ↓selectFlag,rawRate,DSL.Checked.div,↓$divisor:ident,$rateLaw:ident])

macro "match_price" h:ident "using" "[" divisor:ident "," rateLaw:ident "]" : tactic => `(tactic|
  (rw [price]
   match_amount $h using [$divisor:ident,$rateLaw:ident]))

end Hence.ThreePool.Math.Quote
