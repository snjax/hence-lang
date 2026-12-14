import full.Program
namespace Proof.Curve
open Curve3Pool AMM
open Curve3Pool.Field
set_option maxHeartbeats 4500000
set_option maxRecDepth 50000

-- The guard reads the coins in swap order. Newton uses the original
-- array order. Only the polynomial, not the integer iterations, is symmetric.
theorem commute {a x y z d : Nat} (p : point a x y z d) : point a z y x d := by
  obtain ⟨r,h,f,ok⟩ := p
  refine ⟨r,h,?_,ok⟩
  rw [← f]
  unfold Curve.residual
  ring

def pack (o : Order) (d v : Nat) : Guard.Input :=
  ⟨o.ann,d,v,normalized o.pool o.i + o.received * unit o.i,
    normalized o.pool ⟨(3-o.i.val-o.j.val)%3, Nat.mod_lt _ (by decide)⟩,
    o.initial, normalized o.pool o.i⟩

-- The memory contract at the exit of get_y. No restriction on unrelated slots.
structure FrameAt (m : Store) (o : Order) (d v : Nat) : Prop where
  input : m 320 = o.i.val
  output : m 352 = o.j.val
  amount : m 384 = normalized o.pool o.i + o.received * unit o.i
  zero : m 416 = normalized o.pool 0
  one : m 448 = normalized o.pool 1
  two : m 480 = normalized o.pool 2
  invariantD : m 640 = d
  amplification : m 992 = o.ann
  virtual : m 1152 = v

theorem extract {o : Order} {m : Store} {d v : Nat} (ne : o.i ≠ o.j) (h : FrameAt m o d v) :
    Guard.read m = pack o d v := by
  rcases o with ⟨p,i,j,n,a⟩
  obtain ⟨hi,hj,hx,r0,r1,r2,hd,ha,hv⟩ := h
  dsimp only at hi hj hx ne ha
  unfold Guard.read
  rw [hi,hj,hx,hd,ha,hv]
  fin_cases i <;> fin_cases j <;> first | exact False.elim (ne rfl) |
    (simp only [pack,Order.initial]; congr 1)

def priced (o : Order) (d v : Nat) :=
  point o.ann (normalized o.pool o.first) o.initial (normalized o.pool o.last) d ∧
  point o.ann o.x v o.z d

theorem orient {o : Order} {d v : Nat} (ne : o.i ≠ o.j)
    (pre : point o.ann (pack o d v).x o.initial (pack o d v).z d)
    (post : point o.ann (pack o d v).w v (pack o d v).z d) : priced o d v := by
  rcases o with ⟨p,i,j,n,a⟩
  dsimp only at ne
  fin_cases i <;> fin_cases j <;> try exact False.elim (ne rfl)
  all_goals simp [priced,Order.first,Order.last,Order.x,Order.z,Order.reserveIn,pack,
      Fin.reduceFinMk] at pre post ⊢
  · exact ⟨pre,post⟩
  · exact ⟨pre,post⟩
  · exact ⟨pre,post⟩
  · exact ⟨commute pre,commute post⟩
  · exact ⟨commute pre,commute post⟩
  · exact ⟨commute pre,commute post⟩

-- Any candidate implementation may supply d,v. This obligation uses
-- neither an iteration trace nor a premise about the error of the result.
theorem anySolver {o : Order} {m : Store} {d v : Nat} (s : List Nat)
    (ne : o.i ≠ o.j) (frame : FrameAt m o d v) :
    (Guard.run m s = .ok s ∧ priced o d v ∧ 0 < d) ∨
    (Guard.run m s = .revert ∧ Guard.valid (pack o d v) = false) := by
  have h := Guard.verified m s
  dsimp only at h
  rw [extract ne frame] at h
  rcases h with ⟨eq,b,p,q⟩ | bad
  · exact .inl ⟨eq,orient ne p q,(of_decide_eq_true b).2.2.2.2.2.2.2⟩
  · exact .inr bad

def guardOK (o : Order) := Guard.valid (pack o o.d o.y)
def admit (o : Order) (fee adminFee : Nat) :=
  decide (o.i ≠ o.j ∧ o.y+1 ≤ o.initial ∧ fee ≤ Curve.feeBase ∧ adminFee ≤ Curve.feeBase) &&
  Newton.check o && guardOK o

theorem settledTrade (o : Order) (fee adminFee : Nat) (go : admit o fee adminFee) :
    conforms o ∧ o.correct ⟨4,1⟩ fee adminFee := by
  simp only [admit,guardOK,Bool.and_eq_true,decide_eq_true_eq,Guard.valid] at go
  obtain ⟨⟨⟨ne,le,hf,ha⟩,_⟩,⟨b,p⟩,q⟩ := go
  have hd := (of_decide_eq_true b).2.2.2.2.2.2.2
  have h := orient (d := o.d) (v := o.y) ne (certified hd p) (certified hd q)
  exact ⟨h,o.ofTrade ne ⟨dsl h.1,dsl h.2,le⟩ hf ha⟩

theorem loops (o : Order) (fee adminFee : Nat) (go : admit o fee adminFee)
    (e : Frame) (s : List Nat) (m : Store) (frame : FrameAt m o o.d o.y) :
    (∃ t, Newton.loop Newton.layoutD e 255 (Newton.initialD o) = .ok t [o.d] []) ∧
    (∃ t, Newton.loop Newton.layoutY e 255 (Newton.memY o.ann o.x o.z o.d o.d) = .ok t [o.y] []) ∧
    Guard.run m s = .ok s ∧ conforms o ∧ o.correct ⟨4,1⟩ fee adminFee := by
  have good := settledTrade o fee adminFee go
  simp only [admit,Newton.check,Bool.and_eq_true] at go
  obtain ⟨⟨_,d,y⟩,guard⟩ := go
  refine ⟨Newton.successD e _ _ _ _ d,Newton.successY e _ _ _ _ y,?_,good⟩
  unfold guardOK at guard
  rw [Guard.allWords,extract good.2.1 frame,ite_eq_left guard]

theorem allPairs : Grid.orders.all (fun o => admit o 4000000 5000000000) = true := by
  decide +kernel
end Proof.Curve
