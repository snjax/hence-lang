import full.Return
namespace Proof.Return
open AMM AMM.Newton Curve3Pool
open Dispatch (flag M)
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000

theorem math (s : Store) (y v f : Nat) (j : Coin)
    (le : v+1 ≤ y) (size : y < Proof.Guard.cap) (fee : f ≤ Curve.feeBase) :
    (minus y v fun left => minus left 1 fun gross =>
      times gross (10^18) fun scaled =>
      divide scaled (10^18 * unit j) fun units =>
      times f units fun numerator =>
      divide numerator (10^10) fun charge =>
      minus units charge fun q => Result.ok s [q] []) =
    .ok s [_root_.Curve.quote (y-v-1) f (unit j)] [] := by
  let g := y-v-1
  have less : y < M := lt_trans size (by decide)
  have pos : 0 < unit j := by unfold unit; split <;> decide
  have bound : g < Proof.Guard.cap := by unfold g; omega
  have a1 := Nat.mul_le_mul_right (10^18) bound.le
  have a2 : g * 10^18 < M := lt_of_le_of_lt a1 (by decide)
  have qle := Nat.div_le_self g (unit j)
  have b1 := Nat.mul_le_mul fee (qle.trans bound.le)
  have b2 : f*(g/unit j) < M := lt_of_le_of_lt b1 (by decide)
  have d : g*10^18/(10^18 * unit j) = g/unit j := by
    rw [Nat.mul_comm (10^18), Nat.mul_div_mul_right _ _ (by decide)]
  have fl : ¬ g/unit j < f*(g/unit j)/10^10 :=
    Nat.not_lt.mpr (Curve.fee_le _ f fee)
  rw [checkedMinus _ _ _ less,ite_eq_right (by omega),checkedMinus _ _ _ (by omega),
      ite_eq_right (by omega),checkedTimes,ite_eq_left a2,checkedDiv,ite_eq_right (by positivity),d,
      checkedTimes,ite_eq_left b2,checkedDiv,ite_eq_right (by decide),checkedMinus _ _ _ (by omega),
      ite_eq_right fl]
  rfl

theorem reload (j : Coin) (b m : Store) (v : Nat) :
    let t := put (restored b m v) 672 (restored b m v 992)
    t (416+32*j.val) = b (416+32*j.val) ∧ t 672 = v ∧
    t (320+32*j.val) = b (320+32*j.val) := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl⟩

theorem finish (e : Frame) (s b m : Store) (tail : List Nat) (j : Coin)
    (dest : m 512 = 7694) (index : e.d.load 36 = j.val) (rate : b (320+32*j.val) = 10^18 * unit j)
    (le : m 1152 + 1 ≤ b (416+32*j.val)) (size : b (416+32*j.val) < Proof.Guard.cap)
    (fee : s 2 ≤ Curve.feeBase) :
    epilogue e m s (saved b tail) =
      .ok s [_root_.Curve.quote (b (416+32*j.val) - m 1152 - 1) (s 2) (unit j)] [] := by
  have valid : flag (j.val < 3) = 1 := by simp [flag,j.isLt]
  have go (r : Result) : AMM.check 1 r = r := by rfl
  obtain ⟨balance,y,scale⟩ := reload j b (put m 0 (m 1152)) (m 1152)
  rw [resume,dest,restore,firstIndex,index,valid,go,amount,balance,y]
  simp only [index,valid,go,result,scale,rate]
  exact math s _ _ _ _ le size fee
end Proof.Return
