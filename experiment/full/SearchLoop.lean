import full.SearchVM

namespace Proof.Search.VM
open AMM
open Dispatch (M flag)
open Guard (term cap amp cmp)
open Proof.Curve (product)
set_option maxHeartbeats 4500000
set_option maxRecDepth 40000

def ok (p : Bool) (a x t z u : Nat) :=
  if p then decide (product a x u z t < t^4) else decide (u^4 ≤ product a x t z u)
structure Fits (a x t z : Nat) : Prop where
  ann : a < amp
  xlt : x < cap
  tlt : t < cap
  zlt : z < cap

theorem exactComparison (a x y z d : Nat) (f : Fits a x y z) (hd : d < cap) :
    cmp true (term a x y z d) (mul d d * mul d d) = 0 ↔ d^4 ≤ product a x y z d := by
  have sq : mul d d * mul d d = d^4 := by
    unfold mul
    rw [Nat.mod_eq_of_lt ((Nat.mul_le_mul hd.le hd.le).trans_lt (by decide : cap*cap < M))]
    ring
  have pow := (Nat.pow_le_pow_left hd.le 4).trans_lt (by decide : cap^4 < (M-1)^2)
  have ht := f.tlt
  obtain ⟨eq,h⟩ := Guard.termExact a x y z d f.ann f.xlt (by omega) f.zlt hd
  rw [sq,eq,Guard.cmpExact _ _ _ h pow]
  simp

theorem condition (p : Bool) (a x t z u : Nat) (f : Fits a x t z) (hu : u < cap) :
    (if p then test p a x t z u else flag (test p a x t z u = 0)) = 0 ↔
      ok p a x t z u = false := by
  cases p
  · simp [flag,ok,test,exactComparison a x t z u f hu]
  · simp [ok,test,exactComparison a x u z t ⟨f.ann,f.xlt,hu,f.zlt⟩ f.tlt]

def lo (f : Nat → Bool) (l h : Nat) := if f ((l+h)/2) then (l+h)/2 else l
def hi (f : Nat → Bool) (l h : Nat) := if f ((l+h)/2) then h else (l+h)/2
theorem advance (f : Nat → Bool) (i l h : Nat) :
    lower f (i+1) l h = lower f i (lo f l h) (hi f l h) := by
  rw [lower]
  unfold lo hi
  split <;> rfl

def fuel (p : Bool) (n : Nat) : Nat → Nat
  | 0 => n
  | i+1 => fuel p n i + overhead p + 88

variable (e : Frame) (m s : Store) (p : Bool) (n a x t z l h : Nat)

theorem round (i : Nat) (f : Fits a x t z) (lh : l < h) (hc : h ≤ cap) :
    head e m s p (fuel p n (i+1)) a x t z l h =
      next e m s p (fuel p n i) a x t z (lo (ok p a x t z) l h) (hi (ok p a x t z) l h) := by
  have md : middle l h = (l+h)/2 := by
    unfold middle add
    rw [Nat.mod_eq_of_lt (by unfold M cap at *; omega),Nat.add_comm h l,Nat.shiftRight_eq_div_pow]
  rw [fuel,compute,choose,md]
  unfold branch lo hi
  simp only [condition p a x t z ((l+h)/2) f (by omega)]
  cases ok p a x t z ((l+h)/2) <;> rfl

theorem iterations (i : Nat) (f : Fits a x t z) (lh : l < h) (hc : h ≤ cap)
    (small : i < 108) (cnt : m 0 = i+1) (base : ok p a x t z l = true) :
    ∃ (b : Nat) (m' : Store), m' 32 = m 32 ∧
    head e m s p (fuel p n (i+1)) a x t z l h =
      run e n (done p) [lower (ok p a x t z) (i+1) l h,b,a,x,t,z] m' s [] := by
  induction i generalizing l h m with
  | zero =>
    rw [round e m s p n a x t z l h 0 f lh hc,advance]
    refine ⟨hi (ok p a x t z) l h,put m 0 0,rfl,?_⟩
    unfold next
    rw [cnt]
    rfl
  | succ i ih =>
    rw [round e m s p n a x t z l h (i+1) f lh hc,advance]
    have count : sub (m 0) 1 = i+1 := by unfold sub M; omega
    unfold next
    rw [count]
    have strict : lo (ok p a x t z) l h < hi (ok p a x t z) l h := by
      unfold lo hi
      by_cases eq : (l+h)/2 = l
      · simp [eq,base,lh]
      · split <;> omega
    exact ih (put m 0 (i+1)) _ _ strict (by unfold hi; split <;> omega) (by omega) rfl
      (by unfold lo; split <;> assumption)
end Proof.Search.VM
