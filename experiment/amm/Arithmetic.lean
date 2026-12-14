import amm.Newton
namespace AMM.Newton
open Dispatch (flag M)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem checkedTimes (x y : Nat) (k : Nat → Result) :
    times x y k = if x*y < M then k (x*y) else .revert := by
  by_cases zero : x = 0
  · subst x
    simp [times, reject, branch, flag, mul, show 0 < M by decide]
  have pos := Nat.pos_of_ne_zero zero
  by_cases ok : x*y < M
  · simp [times,reject,branch,flag,mul,zero,ok,Nat.mod_eq_of_lt ok,Nat.mul_div_cancel_left y pos]
  · have ne : (x*y%M)/x ≠ y := by
      intro eq
      have le := Nat.div_mul_le_self (x*y%M) x
      rw [eq,Nat.mul_comm y x] at le
      exact ok (Nat.lt_of_le_of_lt le (Nat.mod_lt _ (by decide)))
    simp [times,reject,branch,flag,mul,zero,ok,ne]

theorem checkedPlus (x y : Nat) (k : Nat → Result) (hx : x < M) (hy : y < M) :
    plus x y k = if x+y < M then k (x+y) else .revert := by
  by_cases ok : x+y < M
  · simp [plus,reject,branch,flag,add,ok,Nat.mod_eq_of_lt ok]
  · have eq : (x+y)%M = x+y-M := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    have : x > x+y-M := by omega
    simp [plus,reject,branch,flag,add,ok,eq,this]

theorem checkedMinus (x y : Nat) (k : Nat → Result) (hx : x < M) :
    minus x y k = if x < y then .revert else k (x-y) := by
  by_cases ok : x < y
  · simp [minus,reject,branch,flag,ok]
  · have eq : sub x y = x-y := by
      unfold sub
      rw [show M+x-y=M+(x-y) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
    simp [minus,reject,branch,flag,ok,eq]

theorem checkedDiv (x y : Nat) (k : Nat → Result) :
    divide x y k = if y = 0 then .revert else k (x/y) := by
  by_cases ok : y = 0 <;> simp [divide,reject,branch,flag,ok]

def nextD (a x y z d : Nat) :=
  let p := d*d/(3*x)*d/(3*y)*d/(3*z)
  (a*(x+y+z) + 3*p)*d/((a-1)*d+4*p)
def nextY (a x z d y : Nat) :=
  let c := d*d/(3*x)*d/(3*z)*d/(3*a)
  (y*y+c)/(2*y+(x+z+d/a)-d)

theorem solveD (a x y z : Nat) :
    Curve.solveD a x y z = Curve.iterate (nextD a x y z) 255 (x+y+z) := rfl
theorem solveY (a x z d : Nat) :
    Curve.solveY a x z d = Curve.iterate (nextY a x z d) 255 d := rfl

theorem dCorrect (e : Frame) (m : Store) (a x y z : Nat)
    (hm : ∀ i, m i < M) (h1 : m 704 = 3*x) (h2 : m 736 = 3*y) (h3 : m 768 = 3*z)
    (h4 : m 640 = a*(x+y+z)) (h5 : m 672 = a-1) :
    let d := m 576
    let p := d*d/(3*x)*d/(3*y)*d/(3*z)
    slice e 1912 m = .revert ∨
    slice e 1912 m = .ok (put (put (put m 832 p) 544 d) 576 (nextD a x y z d)) [255,800] [] ∧
      p < M ∧ nextD a x y z d < M := by
  dsimp only
  rw [bytesD,dStep]
  -- Expose only the next check, so failed branches never unfold later products.
  repeat' first
    | exact Or.inl rfl
    | (rw [checkedTimes]; split)
    | (rw [checkedDiv]; split)
    | (rw [checkedPlus _ _ _ (by first | assumption | apply hm) (by assumption)]; split)
  right
  simp only [nextD,← h1,← h2,← h3,← h4,← h5]
  simp only [Nat.mul_comm 3]
  constructor
  · trivial
  · constructor <;> exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by assumption)

theorem yCorrect (e : Frame) (m : Store) (a x z d : Nat)
    (hm : ∀ i, m i < M) (h1 : m 928 = d*d/(3*x)*d/(3*z)*d/(3*a))
    (h2 : m 1088 = x+z+d/a) (h3 : m 640 = d) :
    slice e 6980 m = .revert ∨
    slice e 6980 m = .ok (put (put m 1120 (m 1152)) 1152 (nextY a x z d (m 1152))) [255,1184] [] ∧
      nextY a x z d (m 1152) < M := by
  rw [bytesY]
  unfold yStep
  rw [checkedTimes]
  split
  · rw [checkedPlus _ _ _ (by assumption) (hm 928)]
    split
    · rw [checkedTimes]
      split
      · rw [checkedPlus _ _ _ (by assumption) (hm 1088)]
        split
        · rw [checkedMinus _ _ _ (by assumption)]
          split
          · exact Or.inl rfl
          · rw [checkedDiv]
            split
            · exact Or.inl rfl
            · right
              simp only [nextY,← h1,← h2]
              rw [h3]
              exact ⟨rfl,Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by assumption)⟩
        · exact Or.inl rfl
      · exact Or.inl rfl
    · exact Or.inl rfl
  · exact Or.inl rfl
#print axioms dCorrect
#print axioms yCorrect
end AMM.Newton
