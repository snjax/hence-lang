import FormalEVM.DSL.Examples.StableTotal
import FormalEVM.DSL.Guards

namespace FormalEVM.DSL.Examples.Stable
open StableMath
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {p : Route} {s : State} {sender amount minimum d v : Nat} {static : Bool}

/-- Completeness of the pre-call guards with respect to the algebraic price. -/
theorem permitted (wire : amount < 2^256) (bound : p.y s < 2^256)
    (h : (Terms.method p).passes {args := [amount,minimum],sender,read := s,static} = true) :
    sender ≠ 257 ∧ ∃ d v, Priced p s amount minimum d v := by
  obtain ⟨d,hd⟩ := d_exists (p.x s) (p.y s) (p.z s)
  simp [Terms.method,Terms.check,Terms.guard,Terms.dx,Terms.r,Terms.w,Terms.u,Terms.gross,
    Terms.charge,Terms.cut,Terms.paid,Method.passes,Method.tests,List.takeWhile,Rule.isTest,Rule.test,
    Expr.eval,Terms.eval_d,Terms.eval_v p hd,hd,read_x,read_y,read_z,
    Nat.ne_of_gt (unit_pos p.output)] at h
  obtain ⟨ha,hm,other,nx,ny,nz,rest⟩ := h
  have hx := Nat.pos_of_ne_zero nx
  have hy := Nat.pos_of_ne_zero ny
  have hz := Nat.pos_of_ne_zero nz
  have dp := d_pos hx hy hz hd
  have hu : 0 < p.u s amount := Nat.add_pos_left hx _
  obtain ⟨v,hv⟩ := y_exists hu hz dp
  simp [hv] at rest
  obtain ⟨gain,rest⟩ := rest
  have upper := fee_bound (p.y s - v)
  unfold fee at upper
  simp [Nat.le_of_lt gain,upper] at rest
  exact ⟨other,d,v,hx,hy,hz,solveD_iff.mp hd,(solveY_iff hu hz dp).mp hv,
    Nat.pos_of_ne_zero ha,Nat.pos_of_ne_zero hm,gain,rest,wire,
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_le_self ..)
      (Nat.le_trans (Nat.sub_le ..) (Nat.sub_le ..))) bound⟩

theorem passed (q : Priced p s amount minimum d v) (other : sender ≠ 257) :
    (Terms.method p).passes {args := [amount,minimum],sender,read := s,static} = true := by
  have enough := q.enough
  have upper := fee_bound (p.y s - v)
  simp [payout,fee] at enough upper
  simp [Terms.method,Terms.check,Terms.guard,Terms.dx,Terms.r,Terms.w,Terms.u,Terms.gross,
    Terms.charge,Terms.cut,Terms.paid,Method.passes,Method.tests,List.takeWhile,Rule.isTest,Rule.test,
    Expr.eval,Terms.eval_d,Terms.eval_v p q.hd,q.hd,q.hv,read_x,read_y,read_z,
    q.positive,q.limit,q.hx,q.hy,q.hz,q.gain,Nat.le_of_lt q.gain,other,upper,
    Nat.ne_of_gt (unit_pos p.output),enough]

end FormalEVM.DSL.Examples.Stable
