import full.Guard

namespace Proof.Guard
open AMM Proof.Curve
open Dispatch (M flag)
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

abbrev cap := 2^108
abbrev amp := 2^24

theorem termExact (a x y z d : Nat) (ha : a < amp) (hx : x < cap)
    (hy : y < 2*cap) (hz : z < cap) (hd : d < cap) :
    term a x y z d = product a x y z d ∧ product a x y z d < (M-1)^2 := by
  have sum : x+y+z < 4*cap := by omega
  have prod : a*(x+y+z) ≤ amp*(4*cap) := Nat.mul_le_mul ha.le sum.le
  have ad : a*d ≤ amp*cap := Nat.mul_le_mul ha.le hd.le
  have xz : x*z ≤ cap*cap := Nat.mul_le_mul hx.le hz.le
  have lin : linear a x y z d ≤ amp*(4*cap)+cap := by unfold linear; omega
  have yt := Nat.mul_le_mul lin hy.le
  have final := Nat.mul_le_mul_left 27 yt
  have whole := Nat.mul_le_mul xz final
  have bound : 27*(linear a x y z d*y) < M :=
    lt_of_le_of_lt final (by decide)
  constructor
  · unfold term add mul
    rw [Nat.mod_eq_of_lt (show x*z < M by unfold M cap amp at *; omega),
        Nat.mod_eq_of_lt (show y+x < M by unfold M cap amp at *; omega),Nat.add_comm y x,
        Nat.mod_eq_of_lt (show z+(x+y) < M by unfold M cap amp at *; omega),Nat.add_comm z (x+y),
        Nat.mod_eq_of_lt (show a*(x+y+z) < M by unfold M cap amp at *; omega),
        Nat.mod_eq_of_lt (show d+a*(x+y+z) < M by unfold M cap amp at *; omega),Nat.add_comm d,
        Nat.mod_eq_of_lt (show a*d < M by unfold M cap amp at *; omega),saturates _ _ (by unfold M cap amp at *; omega)]
    change x*z * (27*((linear a x y z d*y)%M)%M) = _
    rw [Nat.mod_eq_of_lt (show linear a x y z d*y < M by omega),Nat.mod_eq_of_lt bound]
    unfold product
    ring
  · unfold product
    rw [show 27*y*linear a x y z d = 27*(linear a x y z d*y) by ring]
    exact lt_of_le_of_lt whole (by decide)

theorem ends (a x y z d : Nat) (b : Bool) (ha : a < amp) (hx : x < cap)
    (hy : y < cap) (hz : z < cap) (hd : d < cap) :
    let v := if b then y+radius y else y-radius y
    value x y z a d b = product a x v z d ∧ product a x v z d < (M-1)^2 := by
  have r : radius y < cap := by unfold radius cap at *; omega
  have eq : radiusW y = radius y := Nat.mod_eq_of_lt (show radius y < M from r.trans (by decide))
  unfold value
  rw [eq,saturates _ _ (hy.trans (by decide : cap < M))]
  have ub : y + radius y < 2*cap := by omega
  rw [show add y (radius y) = y + radius y from Nat.mod_eq_of_lt (ub.trans (by decide : 2*cap < M))]
  apply termExact _ _ _ _ _ ha hx _ hz hd
  split <;> omega

theorem cmpExact (b : Bool) (p q : Nat) (hp : p < (M-1)^2) (hq : q < (M-1)^2) :
    cmp b p q = 0 ↔ if b then q ≤ p else p ≤ q := by
  have small (u v : Nat) (hu : u < (M-1)^2) (hv : v < (M-1)^2) :
      add (mul (flag (u%M < v%M)) (flag (Wide.high v = Wide.high u)))
        (flag (Wide.high u < Wide.high v)) = flag (u < v) := by
    rw [← Wide.lessExact u v hu hv]
    unfold add mul Wide.less
    rw [show flag (Wide.high v = Wide.high u) = flag (Wide.high u = Wide.high v) by simp [flag,eq_comm]]
    have prod : flag (u%M < v%M) * flag (Wide.high u = Wide.high v) < M := by
      unfold flag
      split_ifs <;> decide
    rw [Nat.mod_eq_of_lt prod,Nat.mul_comm,Nat.add_comm]
    rw [show flag (Wide.high u < Wide.high v) + _ = flag (u < v) from Wide.lessExact u v hu hv]
    exact Nat.mod_eq_of_lt (by unfold flag; split <;> decide)
  cases b
  · simp only [cmp,Bool.false_eq_true,↓reduceIte]
    rw [show flag (Wide.high q = Wide.high p) = flag (Wide.high p = Wide.high q) by simp [flag,eq_comm],
      small _ _ hq hp]
    simp [flag]
  · simp only [cmp,↓reduceIte]
    rw [small _ _ hp hq]
    simp [flag]

end Proof.Guard
