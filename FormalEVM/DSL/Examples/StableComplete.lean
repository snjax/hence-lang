import FormalEVM.DSL.Examples.StableExecution
import FormalEVM.DSL.Examples.StableLedger
import FormalEVM.DSL.Required

namespace FormalEVM.DSL.Examples.Stable
open StableMath

variable {p : Route} {s next : State} {sender amount minimum d v n : Nat}
  {rs : List Reply} {result : Plan} {static : Bool} {effects : List Effect}

theorem Priced.realizes (q : Priced p s amount minimum d v) (pre : Stable.invariant s) :
    (plan p sender amount (p.y s - v)).realizes Stable s next ↔
      next = post p s amount (p.y s - v) := by
  simp only [plan,Plan.realizes]
  constructor
  · exact fun h => funext fun key => Equations.agree h.1 q.equations (by simp)
  · rintro rfl; exact ⟨q.equations,q.preserves pre⟩

theorem Priced.admits_iff {out : Outcome} (q : Priced p s amount minimum d v)
    (pre : Stable.invariant s) (user : sender < 2^160) (other : sender ≠ 257) :
    Stable.admits p.name (request s sender amount minimum) replies out next ↔
    out = (plan p sender amount (p.y s - v)).toOutcome ∧ next = post p s amount (p.y s - v) := by
  have addr : Ty.address.fits sender = true := by simp [Ty.fits,user]
  unfold Contract.admits
  rw [Terms.lookup]
  simp only [Stable.checked,execute q user other,Option.some.injEq]
  simp [q.realizes pre,request,addr,pre]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem swap_required
    (exec : (Terms.method p).execute {args := [amount,minimum],sender,read := s,static} rs = some result)
    (returned : result.result = .success n) (user : sender < 2^160) :
    sender ≠ 257 ∧ rs = replies ∧ static = false ∧ ∃ d v, Priced p s amount minimum d v := by
  have h := Method.required exec returned
  simp [Terms.method,Terms.check,Terms.guard,Terms.pull,Terms.push,Required,Signature.accepts,Ty.fits,
    Terms.r,Terms.gross,Terms.paid,Terms.charge,Expr.eval,read_x,read_y,read_z,wireArgs,Expr.output,user]
    at h
  obtain ⟨⟨wire,_⟩,amountNe,minNe,other,nx,ny,nz,gain,rest⟩ := h
  have hx := Nat.pos_of_ne_zero nx
  have hy := Nat.pos_of_ne_zero ny
  have hz := Nat.pos_of_ne_zero nz
  obtain ⟨d,hd⟩ := d_exists (p.x s) (p.y s) (p.z s)
  have dp := d_pos hx hy hz hd
  have hu : 0 < p.u s amount := Nat.add_pos_left hx _
  obtain ⟨v,hv⟩ := y_exists hu hz dp
  simp [Terms.eval_v p hd,hv] at gain
  have upper := fee_bound (p.y s - v)
  unfold fee at upper
  simp [Terms.eval_v p hd,hv,wire,Nat.le_of_lt gain,upper,Nat.ne_of_gt (unit_pos p.output)] at rest
  obtain ⟨enough,_,_,_,rfl,rfl,check,_,_,rfl,rfl,mutable,rfl⟩ := rest
  split at check
  · exact ⟨other,rfl,mutable,d,v,hx,hy,hz,solveD_iff.mp hd,(solveY_iff hu hz dp).mp hv,
      Nat.pos_of_ne_zero amountNe,Nat.pos_of_ne_zero minNe,gain,enough,wire,by assumption⟩
  · contradiction

/-- Exact characterization for arbitrary Nat inputs, both static modes
    and all sequences of external responses. The polynomial tests recover
    uniquely determined prices from an arbitrary successful execution. -/
theorem swap_success_iff (p : Route) :
    Stable.admits p.name {args := [amount,minimum],sender,read := s,static} rs
        {result := .success n,trace := effects} next ↔
    Stable.invariant s ∧ sender < 2^160 ∧ sender ≠ 257 ∧ rs = replies ∧ static = false ∧
    ∃ d v, Priced p s amount minimum d v ∧
      n = payout (p.y s - v) (unit p.output) ∧
      effects = (plan p sender amount (p.y s - v)).trace ∧ next = post p s amount (p.y s - v) := by
  constructor
  · intro admitted
    have pre := admitted.2.2.1
    have user : sender < 2^160 := by simpa [Ty.fits] using admitted.2.1
    have step := admitted.2.2.2
    rw [Terms.lookup] at step
    obtain ⟨actual,exec,out,_⟩ := step
    have returned : actual.result = .success n := congrArg Outcome.result out.symm
    obtain ⟨other,rfl,rfl,d,v,q⟩ := swap_required exec returned user
    obtain ⟨result,state⟩ := (q.admits_iff pre user other).mp admitted
    exact ⟨pre,user,other,rfl,rfl,d,v,q,congrArg Outcome.result result |> Result.success.inj,
      congrArg Outcome.trace result,state⟩
  · rintro ⟨pre,user,other,rfl,rfl,d,v,q,rfl,rfl,rfl⟩
    exact (q.admits_iff pre user other).mpr ⟨rfl,rfl⟩

end FormalEVM.DSL.Examples.Stable
