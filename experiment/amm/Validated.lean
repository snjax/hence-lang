import amm.Iteration
import amm.CurveExchange

namespace AMM.Newton
open Dispatch (M)
open Curve3Pool (normalized Order)
set_option maxRecDepth 28000
set_option maxHeartbeats 4000000

def validD (a x y z : Nat) : Bool :=
  decide (x+y+z < M ∧ a*(x+y+z) < M ∧ a-1 < M ∧ 3*x < M ∧ 3*y < M ∧ 3*z < M) &&
  fits (nextD a x y z) (guardD a x y z) 255 (x+y+z)

def validY (a x z d : Nat) : Bool :=
  decide (d < M ∧ d*d/(3*x)*d/(3*z)*d/(3*a) < M ∧ x+z+d/a < M) &&
  fits (nextY a x z d) (guardY a x z d) 255 d

theorem successD (e : Frame) (a x y z : Nat) (ok : validD a x y z) :
    ∃ t, loop layoutD e 255 (memD a x y z (x+y+z)) = .ok t [Curve.solveD a x y z] [] := by
  simp only [validD,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨u,v,w,i,j,k⟩,fitsOk⟩ := ok
  have hw : WordMemory (memD a x y z (x+y+z)) := by
    intro n
    unfold memD
    split <;> first | assumption | decide
  have r := computeD e a x y z _ hw ⟨rfl,rfl,rfl,rfl,rfl⟩ rfl rfl
  exact r.resolve_left (fun h => Bool.noConfusion (h.2.symm.trans fitsOk))

theorem successY (e : Frame) (a x z d : Nat) (ok : validY a x z d) :
    ∃ t, loop layoutY e 255 (memY a x z d d) = .ok t [Curve.solveY a x z d] [] := by
  simp only [validY,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨u,v,w⟩,fitsOk⟩ := ok
  have hw : WordMemory (memY a x z d d) := by
    intro n
    unfold memY
    split <;> first | assumption | decide
  have r := computeY e a x z d _ hw ⟨rfl,rfl,rfl⟩ rfl rfl
  exact r.resolve_left (fun h => Bool.noConfusion (h.2.symm.trans fitsOk))

def initialD (o : Order) := memD o.ann (normalized o.pool 0) (normalized o.pool 1)
    (normalized o.pool 2) (normalized o.pool 0+normalized o.pool 1+normalized o.pool 2)

def check (o : Order) :=
  validD o.ann (normalized o.pool 0) (normalized o.pool 1) (normalized o.pool 2) &&
  validY o.ann o.x o.z o.d

theorem fitsGrid : Curve3Pool.Grid.orders.all check = true := by decide +kernel

theorem priced (e : Frame) {o : Order} (h : o ∈ Curve3Pool.Grid.orders) (f a : Nat)
    (hf : f ≤ Curve.feeBase) (ha : a ≤ Curve.feeBase) :
    (∃ t, loop layoutD e 255 (initialD o) = .ok t [o.d] []) ∧
    (∃ t, loop layoutY e 255 (memY o.ann o.x o.z o.d o.d) = .ok t [o.y] []) ∧
    o.correct ⟨1,0⟩ f a := by
  obtain ⟨d,y⟩ := (Bool.and_eq_true ..).mp (List.all_eq_true.mp fitsGrid o h)
  exact ⟨successD e _ _ _ _ d,successY e _ _ _ _ y,Curve3Pool.Grid.verify h f a hf ha⟩

#print axioms successD
#print axioms successY
#print axioms fitsGrid
#print axioms priced
end AMM.Newton
