import Surface
import generated.Reserves

namespace Curve.Grid
open Curve.Sample

-- Signs checked on integers without subtracting natural numbers.
def left (x y z d : Nat) := (ann*(x+y+z)+d)*(27*x*y*z)
def right (x y z d : Nat) := ann*d*(27*x*y*z)+d^4
def bracket (x y z d : Nat) : Bool :=
  decide (1 ≤ y ∧ left x (y-1) z d ≤ right x (y-1) z d ∧
    right x (y+1) z d ≤ left x (y+1) z d)

theorem sound (x y z d : Nat) (h : bracket x y z d) :
    matchesSurface ann x y z d ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ := by
  unfold bracket at h
  have h := of_decide_eq_true h
  unfold left right at h
  obtain ⟨hy,hl,hr⟩ := h
  have a : residual ann x z d (↑(y-1 : Nat)) ≤ 0 := by
    unfold residual
    apply sub_nonpos.mpr
    exact_mod_cast hl
  have b : 0 ≤ residual ann x z d (↑(y+1 : Nat)) := by
    unfold residual
    apply sub_nonneg.mpr
    exact_mod_cast hr
  have le : ((y-1 : Nat) : ℝ) ≤ ((y+1 : Nat) : ℝ) := by exact_mod_cast (show y-1 ≤ y+1 by omega)
  obtain ⟨w, lo, hi, eq⟩ := witness _ _ _ _ _ _ le a b
  refine ⟨x, w, z, eq, ?_, ?_, ?_⟩
  · simp [Tolerance.accepts]
  · rw [Nat.cast_sub hy, Nat.cast_one] at lo
    rw [Nat.cast_add, Nat.cast_one] at hi
    simp [Tolerance.accepts, abs_le]
    constructor <;> linarith
  · simp [Tolerance.accepts]

def amounts : List Nat := [1,7,999,1000,123457,750000]
abbrev Point := Nat × Nat × Nat × Nat

def pairs (p : Nat × Nat × Nat) : List (Point × Point) := Id.run do
  let (u,v,w) := p
  let d := solveD ann u v w
  -- Enumerate (input, output) in the same order as curve/bench.py. Preserve
  -- coin order in solveY even when the input is the higher-index reserve.
  let routes := [(u,w,true), (u,v,true), (v,w,true),
                 (u,v,false), (v,w,false), (u,w,false)]
  return routes.flatMap fun (l,r,first) => amounts.map fun size =>
    let deposit := size * 10^18
    let x := if first then l + deposit else l
    let z := if first then r else r + deposit
    ((u,v,w,d),(x,solveY ann x z d,z,d))

def grid := pools.flatMap pairs
def testPoint (p : Point) := bracket p.1 p.2.1 p.2.2.1 p.2.2.2
def fits (p : Point) := matchesSurface ann p.1 p.2.1 p.2.2.1 p.2.2.2 ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
theorem checked : grid.length = 72 ∧
    grid.all (fun (p,q) => testPoint p && testPoint q && p.2.2.2 == q.2.2.2) = true := by
  decide +kernel

theorem same_surface (p q : Point) (h : (p,q) ∈ grid) :
    fits p ∧ fits q ∧ p.2.2.2 = q.2.2.2 := by
  have entry := List.all_eq_true.mp checked.2 (p,q) h
  simp only [Bool.and_eq_true, beq_iff_eq] at entry
  exact ⟨sound _ _ _ _ entry.1.1, sound _ _ _ _ entry.1.2, entry.2⟩
#print axioms checked
#print axioms same_surface
end Curve.Grid
