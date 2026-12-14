import FormalEVM.DSL.Examples.LiquiditySuccess

namespace FormalEVM.DSL.Examples.Liquidity

open V1 (Direction replies exactIn)

variable {s t : State} {lp n : Nat} {p : Plan} {rs : List Reply} {static : Bool}
  {name : String} {args : List Nat} {out : Outcome}

private theorem pair {m : Method} {c : Context} (sig : m.inputs.length = 2)
    (exec : m.execute c rs = some p) (returned : p.result = .success n) :
    ∃ a b, c.args = [a,b] := by
  have accepted := (Method.required exec returned).1
  simp only [Signature.accepts,Bool.and_eq_true,beq_iff_eq,sig] at accepted
  have arity := accepted.1.symm
  generalize c.args = xs at *
  match xs with
  | [a,b] => exact ⟨a,b,rfl⟩
  | [] | [_] | _::_::_::_ => simp at arity

private theorem triple {m : Method} {c : Context} (sig : m.inputs.length = 3)
    (exec : m.execute c rs = some p) (returned : p.result = .success n) :
    ∃ a b d, c.args = [a,b,d] := by
  have accepted := (Method.required exec returned).1
  simp only [Signature.accepts,Bool.and_eq_true,beq_iff_eq,sig] at accepted
  have arity := accepted.1.symm
  generalize c.args = xs at *
  match xs with
  | [a,b,d] => exact ⟨a,b,d,rfl⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at arity

private inductive Class : String → Method → Prop
  | seed : Class "seed" seedMethod
  | provide : Class "provide" provideMethod
  | remove : Class "remove" removeMethod
  | transfer : Class "transfer" transferMethod
  | swap (d : Direction) : Class d.swap d.swapMethod
  | buy (d : Direction) : Class d.buy d.buyMethod
  | view {name : String} {m : Method} : m.body = [] → Class name m

private theorem classify {m : Method} (found : Liquidity.method name = some m) : Class name m := by
  have member := List.mem_of_find?_eq_some found
  have names : Liquidity.methods.map (·.name) =
      ["seed","provide","remove","transfer","reservesA","reservesB","totalShares",
       "balanceOf","swapA","swapB","buyB","buyA"] := rfl
  have cases : name ∈ Liquidity.methods.map (·.name) :=
    List.mem_map.mpr ⟨m,member,by simpa using List.find?_some found⟩
  rw [names] at cases
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases found
  · exact .seed
  · exact .provide
  · exact .remove
  · exact .transfer
  · exact .view rfl
  · exact .view rfl
  · exact .view rfl
  · exact .view rfl
  · exact .swap .aToB
  · exact .swap .bToA
  · exact .buy .aToB
  · exact .buy .bToA

/-- Invert every successful decoded execution, including arbitrary lists
    of replies, unknown names, wrong arities and static entry frames. -/
theorem Success.of_attempt (pre : Valid s) (user : lp < 2^160)
    (attempt : Liquidity.attempt name {args,sender := lp,read := s,static} rs = some p)
    (returned : p.result = .success n) :
    ∃ t, Success s lp name args static rs p t := by
  cases found : Liquidity.method name with
  | none =>
    cases rs <;> simp [Contract.attempt,found] at attempt
    cases attempt
    contradiction
  | some m =>
    simp only [Contract.attempt,found] at attempt
    cases classify found with
    | seed =>
      obtain ⟨a,b,h⟩ := pair (by rfl) attempt returned
      change args = [a,b] at h
      subst args
      obtain ⟨wa,wb,vacant,pa,pb,valid,other,rfl,rfl⟩ := seed_required user attempt returned
      have sent := execute_seed user valid other wa wb pa pb vacant
      cases Option.some.inj (sent.symm.trans attempt)
      exact ⟨_,.seed wa wb vacant pa pb valid other⟩
    | provide =>
      obtain ⟨m,a,b,h⟩ := triple (by rfl) attempt returned
      change args = [m,a,b] at h
      subst args
      obtain ⟨wire,wa,wb,active,pos,cap,valid,other,ha,hb,rfl,rfl⟩ :=
        provide_required user attempt returned
      have sent := execute_provide user valid other wire wa wb active pos cap ha hb
      cases Option.some.inj (sent.symm.trans attempt)
      exact ⟨_,.provide wire wa wb active pos cap valid other ha hb⟩
    | remove =>
      obtain ⟨m,a,b,h⟩ := triple (by rfl) attempt returned
      change args = [m,a,b] at h
      subst args
      obtain ⟨wire,wa,wb,pos,fits,valid,other,ha,hb,nonzero,fa,fb,rfl,rfl⟩ :=
        remove_required pre user attempt returned
      have sent := execute_remove pre user valid other wire wa wb pos fits ha hb nonzero fa fb
      cases Option.some.inj (sent.symm.trans attempt)
      exact ⟨_,.remove wire wa wb pos fits valid other ha hb nonzero fa fb⟩
    | transfer =>
      obtain ⟨dst,m,h⟩ := pair (by rfl) attempt returned
      change args = [dst,m] at h
      subst args
      obtain ⟨target,wire,valid,nonzero,other,fit,rfl,rfl⟩ := transfer_required attempt returned
      have sent := execute_transfer user valid target nonzero other wire fit
      cases Option.some.inj (sent.symm.trans attempt)
      exact ⟨_,.transfer target wire valid nonzero other fit⟩
    | swap d =>
      obtain ⟨dx,minimum,h⟩ := pair (by cases d <;> rfl) attempt returned
      change args = [dx,minimum] at h
      subst args
      obtain ⟨wire,limit,hx,pos,enough,other,fit,rfl,rfl⟩ := V1.swap_required d attempt returned user
      have hy : 0 < s d.output := by
        by_cases hz : s d.output = 0
        · simp [exactIn,hz] at enough; omega
        · omega
      have sent := V1.execute_in d user other wire limit pos hx hy fit enough
      cases Option.some.inj (sent.symm.trans attempt)
      exact ⟨_,.swap d wire limit hx hy pos enough other fit⟩
    | buy d =>
      obtain ⟨dy,maximum,h⟩ := pair (by cases d <;> rfl) attempt returned
      change args = [dy,maximum] at h
      subst args
      obtain ⟨wire,limit,hx,pos,hy,enough,other,rfl,rfl⟩ := V1.buy_required d attempt returned user
      have sent := V1.execute_out d user other wire limit pos hx hy enough
      cases Option.some.inj (sent.symm.trans attempt)
      exact ⟨_,.buy d wire limit hx pos hy enough other⟩
    | view body =>
      obtain ⟨accepted,noReplies⟩ := Method.required attempt returned
      simp [body,Required] at noReplies
      subst rs
      rw [Method.execute_pure body accepted] at attempt
      cases attempt
      cases val : m.outputValue {args,sender := lp,read := s,static} with
      | none => simp [val,Outcome.ofValue] at returned
      | some v =>
        simp [Outcome.ofValue]
        exact ⟨_,.read found body accepted val⟩

/-- Necessary and sufficient economic conditions for every successful
    operation, without assuming that the user supplied plausible replies. -/
theorem success_iff (pre : Valid s) (user : lp < 2^160) :
    (Liquidity.admits name {args,sender := lp,read := s,static} rs out t ∧
      ∃ n, out.result = .success n) ↔
    ∃ p, Success s lp name args static rs p t ∧ out = p.toOutcome := by
  have address : Ty.address.fits lp = true := by simp [Ty.fits,user]
  rw [Contract.admits_iff_attempt Liquidity.checked address pre.invariant]
  constructor
  · rintro ⟨⟨plan,attempt,rfl,realizes⟩,n,returned⟩
    obtain ⟨after,step⟩ := Success.of_attempt pre user attempt returned
    rw [((step.solved pre).2 t).mp realizes]
    exact ⟨_,step,rfl⟩
  · rintro ⟨plan,step,rfl⟩
    exact ⟨⟨plan,step.attempt pre user,rfl,((step.solved pre).2 t).mpr rfl⟩,step.returns⟩

/-- Every complete reply witness has exactly one outcome and successor.
    An incomplete or surplus witness is rejected. Failure restores state. -/
theorem total (pre : Valid s) (user : lp < 2^160)
    (name : String) (args : List Nat) (static : Bool) (rs : List Reply) :
    let c : Context := {args,sender := lp,read := s,static}
    match Liquidity.attempt name c rs with
    | none => ∀ out t, ¬Liquidity.admits name c rs out t
    | some plan => ∃ after, Valid after ∧ ∀ out t,
        Liquidity.admits name c rs out t ↔ out = plan.toOutcome ∧ t = after := by
  dsimp only
  have wire : Ty.address.fits lp = true := by simp [Ty.fits,user]
  cases attempt : Liquidity.attempt name {args,sender := lp,read := s,static} rs with
  | none =>
    intro out t admitted
    obtain ⟨_,exec,_⟩ := (Contract.admits_iff_attempt Liquidity.checked wire pre.invariant).mp admitted
    rw [attempt] at exec
    contradiction
  | some plan =>
    cases result : plan.result with
    | failure why =>
      refine ⟨s,pre,fun out t => ?_⟩
      rw [Contract.admits_iff_attempt Liquidity.checked wire pre.invariant]
      simp [attempt,Plan.realizes,result,eq_comm]
    | success value =>
      obtain ⟨after,step⟩ := Success.of_attempt pre user attempt result
      obtain ⟨post,unique⟩ := step.solved pre
      refine ⟨after,post,fun out t => ?_⟩
      rw [Contract.admits_iff_attempt Liquidity.checked wire pre.invariant]
      simp [attempt,unique]

theorem step_properties (pre : Valid s)
    (step : Liquidity.admits name {args,sender := lp,read := s,static} rs out t) :
    Valid t ∧ NoDilution s t := by
  cases result : out.result with
  | failure why =>
    rw [(Contract.rollback step result).1]
    exact ⟨pre,NoDilution.refl _⟩
  | success n =>
    have user : lp < 2^160 := by simpa [Ty.fits] using step.2.1
    obtain ⟨_,h,_⟩ := (success_iff pre user).mp ⟨step,n,result⟩
    exact ⟨(h.solved pre).1,h.noDilution pre⟩

end FormalEVM.DSL.Examples.Liquidity
