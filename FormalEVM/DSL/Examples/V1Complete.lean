import FormalEVM.DSL.Examples.V1Seed
import FormalEVM.DSL.Required

namespace FormalEVM.DSL.Examples.V1

private theorem pull_def (h) : TokenABI.select "transferFrom" .bool h = pull := rfl
private theorem push_def (h) : TokenABI.select "transfer" .bool h = push := rfl

variable {s next : State} {sender dx dy minimum maximum n : Nat}
  {rs : List Reply} {p : Plan} {static : Bool} {effects : List Effect}

set_option maxHeartbeats 2000000 in
theorem swap_required (d : Direction)
    (exec : d.swapMethod.execute {args := [dx,minimum],sender,read := s,static} rs = some p)
    (returned : p.result = .success n) (user : sender < 2^160) :
    let x := s d.input
    let y := s d.output
    dx < 2^256 ∧ minimum < 2^256 ∧ 0 < x ∧ 0 < minimum ∧
    minimum ≤ exactIn x y dx ∧ sender ≠ 256 ∧ exactIn x y dx < 2^256 ∧
    rs = replies ∧ static = false := by
  have h := Method.required exec returned
  cases d <;> simp [Direction.swapMethod,Direction.swap,Contract.method,V1,guardCalls,Required,
    Signature.accepts,Ty.fits,Expr.eval,pull_def,push_def,wireArgs,Expr.output,user,pull,push,
    Direction.input,Direction.output,replies,exactIn] at h ⊢
  all_goals
    obtain ⟨⟨wire,limit⟩,hx,positive,rest⟩ := h
    have nz := Nat.ne_of_gt (Nat.mul_pos (by decide : 0 < 1000) (Nat.pos_of_ne_zero hx))
    simp [wire,nz] at rest
    obtain ⟨enough,other,_,_,_,rfl,rfl,check,_,_,rfl,rfl,mutable,rfl⟩ := rest
    split at check
    · exact ⟨wire,limit,Nat.pos_of_ne_zero hx,Nat.pos_of_ne_zero positive,enough,other,
        by assumption,rfl,mutable⟩
    · contradiction

set_option maxHeartbeats 2000000 in
theorem buy_required (d : Direction)
    (exec : d.buyMethod.execute {args := [dy,maximum],sender,read := s,static} rs = some p)
    (returned : p.result = .success n) (user : sender < 2^160) :
    let x := s d.input
    let y := s d.output
    dy < 2^256 ∧ maximum < 2^256 ∧ 0 < x ∧ 0 < dy ∧ dy < y ∧
    exactOut x y dy ≤ maximum ∧ sender ≠ 256 ∧ rs = replies ∧ static = false := by
  have h := Method.required exec returned
  cases d <;> simp [Direction.buyMethod,Direction.buy,Contract.method,V1,guardCalls,Required,
    Signature.accepts,Ty.fits,Expr.eval,pull_def,push_def,wireArgs,Expr.output,user,pull,push,
    Direction.input,Direction.output,replies,exactOut] at h ⊢
  all_goals
    obtain ⟨⟨wire,limit⟩,hx,positive,hy,rest⟩ := h
    have nz := Nat.ne_of_gt (Nat.mul_pos (by decide : 0 < v1NetPermille) (Nat.sub_pos_of_lt hy))
    simp [wire,nz,Nat.le_of_lt hy] at rest
    obtain ⟨enough,other,_,_,_,_,rfl,rfl,_,_,rfl,rfl,mutable,rfl⟩ := rest
    exact ⟨wire,limit,Nat.pos_of_ne_zero hx,Nat.pos_of_ne_zero positive,hy,enough,other,rfl,mutable⟩


private theorem positive_output {x y : Nat} (positive : 0 < minimum)
    (enough : minimum ≤ exactIn x y dx) : 0 < y := by
  cases y with
  | zero => simp [exactIn] at enough; omega
  | succ => omega

/-- Both directions, arbitrary Nat arguments, entry state, sender, static flag
    and external responses. A successful call has exactly the price, trace
    and state specified here. Conversely every listed success is admitted. -/
theorem swap_success_iff (d : Direction) :
    let x := s d.input
    let y := s d.output
    let quote := exactIn x y dx
    V1.admits d.swap {args := [dx,minimum],sender,read := s,static} rs
        {result := .success n,trace := effects} next ↔
    V1.invariant s ∧ sender < 2^160 ∧ dx < 2^256 ∧ minimum < 2^256 ∧
    0 < x ∧ 0 < minimum ∧ minimum ≤ quote ∧ sender ≠ 256 ∧ quote < 2^256 ∧
    rs = replies ∧ static = false ∧ n = quote ∧
    effects = (settledPlan d sender dx quote quote).trace ∧ next = d.update s dx quote := by
  dsimp only
  constructor
  · intro accepted
    have pre := accepted.2.2.1
    have user : sender < 2^160 := by simpa [Ty.fits] using accepted.2.1
    have step := accepted.2.2.2
    rw [d.swap_lookup] at step
    obtain ⟨plan,exec,out,_⟩ := step
    have returned : plan.result = .success n := congrArg Outcome.result out.symm
    obtain ⟨wire,limit,hx,positive,enough,other,fit,rfl,rfl⟩ :=
      swap_required d exec returned user
    have hy := positive_output positive enough
    obtain ⟨result,state⟩ := (swap_iff d pre user other wire limit positive hx hy fit enough).mp accepted
    exact ⟨pre,user,wire,limit,hx,positive,enough,other,fit,rfl,rfl,
      congrArg Outcome.result result |> Result.success.inj,congrArg Outcome.trace result,state⟩
  · rintro ⟨pre,user,wire,limit,hx,positive,enough,other,fit,rfl,rfl,rfl,rfl,rfl⟩
    exact (swap_iff d pre user other wire limit positive hx (positive_output positive enough)
      fit enough).mpr ⟨rfl,rfl⟩

theorem buy_success_iff (d : Direction) :
    let x := s d.input
    let y := s d.output
    let quote := exactOut x y dy
    V1.admits d.buy {args := [dy,maximum],sender,read := s,static} rs
        {result := .success n,trace := effects} next ↔
    V1.invariant s ∧ sender < 2^160 ∧ dy < 2^256 ∧ maximum < 2^256 ∧
    0 < x ∧ 0 < dy ∧ dy < y ∧ quote ≤ maximum ∧ sender ≠ 256 ∧
    rs = replies ∧ static = false ∧ n = quote ∧
    effects = (settledPlan d sender quote dy quote).trace ∧ next = d.update s quote dy := by
  dsimp only
  constructor
  · intro accepted
    have pre := accepted.2.2.1
    have user : sender < 2^160 := by simpa [Ty.fits] using accepted.2.1
    have step := accepted.2.2.2
    rw [d.buy_lookup] at step
    obtain ⟨plan,exec,out,_⟩ := step
    have returned : plan.result = .success n := congrArg Outcome.result out.symm
    obtain ⟨wire,limit,hx,positive,hy,enough,other,rfl,rfl⟩ :=
      buy_required d exec returned user
    obtain ⟨result,state⟩ := (buy_iff d pre user other wire limit positive hx hy enough).mp accepted
    exact ⟨pre,user,wire,limit,hx,positive,hy,enough,other,rfl,rfl,
      congrArg Outcome.result result |> Result.success.inj,congrArg Outcome.trace result,state⟩
  · rintro ⟨pre,user,wire,limit,hx,positive,hy,enough,other,rfl,rfl,rfl,rfl,rfl⟩
    exact (buy_iff d pre user other wire limit positive hx hy enough).mpr ⟨rfl,rfl⟩

end FormalEVM.DSL.Examples.V1
