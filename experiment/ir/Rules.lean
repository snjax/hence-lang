import ir.Bindings

namespace IR.V1
open AMM AMM.V1
open Dispatch (flag M)
open UniswapV1.Field
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000

abbrev K := Nat → Result

def compute (op : Op) (x y : Nat) (k : K) : Result :=
  match op.calc x y with
  | none => .revert
  | some n => k n

theorem multiply (x y : Nat) (k : K) :
    checkedMul x y k = compute .times x y k := by
  by_cases zero : x = 0
  · subst x
    simp [checkedMul,mul,nonzero,flag,reject,branch,compute,Op.calc,show 0 < M by decide]
  have pos := Nat.pos_of_ne_zero zero
  by_cases fit : x*y < M
  · simp [checkedMul,badMul,mul,Nat.mod_eq_of_lt fit,flag,reject,branch,compute,Op.calc,fit,
      Nat.mul_div_cancel_left y pos]
  · have ne : (x*y%M)/x ≠ y := by
      intro eq
      have le := Nat.div_mul_le_self (x*y%M) x
      rw [eq,Nat.mul_comm y x] at le
      exact fit (Nat.lt_of_le_of_lt le (Nat.mod_lt _ (by decide)))
    simp [checkedMul,badMul,nonzero,mul,flag,zero,ne,reject,branch,compute,Op.calc,fit]

theorem increase (x y : Nat) (k : K) (hx : x < M) (hy : y < M) :
    checkedAdd x y k = compute .plus x y k := by
  change Newton.plus x y k = _
  rw [Newton.checkedPlus _ _ _ hx hy]
  unfold compute Op.calc
  split <;> rfl

theorem subtract (x y : Nat) (hx : x < M) (hy : y ≤ x) : sub x y = x-y := by
  unfold sub
  rw [show M+x-y=M+(x-y) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

-- Lifting a price to an effect. The continuation can write storage, issue a
-- call or reject on slippage. The proof never needs to unfold it.
def price (out : Bool) (a x y : Nat) (k : K) :=
  if fitsPrice out a x y then k (computed out a x y) else .revert

def PriceRule (out : Bool) (a x y supply : Nat) (k : K) (r : Result) :=
  if fitsPrice out a x y then
    ∃ q, relationAt out a x y supply q ∧ r = k q ∧
      ∃! t, Protocol.Equations (UniswapV1.swap (if out then q else a)
        (if out then a else q)) (market x y supply) t
  else r = .revert

theorem priceRule (out : Bool) (a x y supply : Nat) (k : K) :
    PriceRule out a x y supply k (price out a x y k) := by
  unfold PriceRule price
  split
  next h =>
    have rel := matchesPrice (out := out) supply h
    refine ⟨_,rel,rfl,?_⟩
    have le : (if out then a else computed out a x y) ≤ (market x y supply) output := by
      cases out
      · exact rel.2.1
      · exact rel.2.2.1
    exact ⟨_,(state _ _ _ _).mpr ⟨le,rfl⟩,fun _ ht => ((state _ _ _ _).mp ht).2⟩
  · rfl

theorem priceInZero (x y : Nat) (k : K) :
    priceIn 0 x y k = price false 0 x y k := by
  have m : 0 < M := by decide
  have mulZero := multiply x 1000 (fun _ => k 0)
  by_cases hx : x = 0
  · simp [priceIn,price,fitsPrice,fitsIn,reject,branch,flag,hx]
  by_cases hy : y = 0
  · simp [priceIn,price,fitsPrice,fitsIn,reject,branch,flag,hy]
  have g : (badMul x 1000 &&& nonzero x) = (1 &&& badMul x 1000) := by
    simp [nonzero,flag,hx,Nat.and_comm]
  unfold checkedMul at mulZero
  rw [g] at mulZero
  simp [priceIn,price,fitsPrice,fitsIn,reject,branch,flag,hx,hy,mul,add,nonzero,
    Nat.pos_of_ne_zero hx,Nat.pos_of_ne_zero hy,computed,Uni.exactIn,Uni.inBody,Uni.amountWithFee,
    Uni.math,compute,Op.calc] at mulZero ⊢
  rw [mulZero]
  simp only [show Nat.div 0 (x*Uni.base) = 0 from Nat.zero_div _,m,and_true]
  by_cases fit : x*1000 < M <;> simp [fit]

theorem priceOutZero (x y : Nat) (k : K) (hy : y < M) :
    priceOut 0 x y k = price true 0 x y k := by
  have m : 1 < M := by decide
  by_cases hx : x = 0
  · simp [priceOut,price,fitsPrice,fitsOut,reject,branch,flag,hx]
  by_cases zero : y = 0
  · simp [priceOut,price,fitsPrice,fitsOut,reject,branch,flag,zero]
  have mulZero := multiply y 997 (fun _ => k 1)
  have g : (badMul y 997 &&& nonzero y) = (1 &&& badMul y 997) := by
    simp [nonzero,flag,zero,Nat.and_comm]
  unfold checkedMul at mulZero
  rw [g] at mulZero
  have nz : badMul x 0 = 0 := by simp [badMul,flag,mul]
  simp [priceOut,price,fitsPrice,fitsOut,reject,branch,flag,hx,zero,nz,mul,add,nonzero,
    Nat.pos_of_ne_zero hx,Nat.pos_of_ne_zero zero,computed,Uni.exactOut,Uni.outBody,
    Uni.math,compute,Op.calc,subtract y 0 hy (by omega),m,Nat.mod_eq_of_lt m,
    show 0 < M by decide] at mulZero ⊢
  rw [mulZero]
  simp only [show Nat.div 0 (y*Uni.net) = 0 from Nat.zero_div _]
  by_cases fit : y*997 < M <;> simp [fit]

theorem input (x y a : Nat) (k : K) :
    priceIn a x y k = price false a x y k := by
  cases a with
  | zero => exact priceInZero _ _ _
  | succ a => exact totalInput _ _ _ _ (Nat.succ_pos a)

theorem output (x y a : Nat) (k : K) (hy : y < M) :
    priceOut a x y k = price true a x y k := by
  cases a with
  | zero => exact priceOutZero _ _ _ hy
  | succ a => exact totalOutput _ _ _ _ (Nat.succ_pos a) hy
end IR.V1
