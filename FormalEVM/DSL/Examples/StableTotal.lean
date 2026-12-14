import FormalEVM.DSL.Attempt
import FormalEVM.DSL.Examples.StableSeed

namespace FormalEVM.DSL.Examples.Stable
open StableMath

def Valid (s : State) : Prop :=
  Stable.invariant s ∧ (s = empty ∨ 0 < s (.scalar "shares"))

/-- Every achievable level of the invariant is retained. The single
    provider and all issued shares stay fixed after initialization. -/
structure Progress (s t : State) : Prop where
  levels : ∀ k, Level s k → Level t k
  shares : 0 < s (.scalar "shares") → t (.scalar "shares") = s (.scalar "shares")
  provider : 0 < s (.scalar "shares") → t (.scalar "provider") = s (.scalar "provider")

def Solved (s : State) (result : Plan) : Prop :=
  ∃ t, Valid t ∧ Progress s t ∧ ∀ next, result.realizes Stable s next ↔ next = t

variable {s t u : State} {result : Plan} {sender n : Nat}
  {rs : List Reply} {static : Bool} {args : List Nat} {name : String}

theorem Valid.initial : Valid empty := ⟨valid_empty,Or.inl rfl⟩

theorem Progress.refl (s : State) : Progress s s :=
  ⟨fun _ h => h,fun _ => rfl,fun _ => rfl⟩

theorem Progress.trans (a : Progress s t) (b : Progress t u) : Progress s u := by
  refine ⟨fun k h => b.levels k (a.levels k h),fun pos => ?_,fun pos => ?_⟩
  · rw [b.shares (by rwa [a.shares pos]),a.shares pos]
  · rw [b.provider (by rwa [a.shares pos]),a.provider pos]

theorem Progress.seed (lp lots : Nat) : Progress empty (seeded lp lots) := by
  refine ⟨?_,by simp [empty],by simp [empty]⟩
  intro k before
  simp [Level,Above,lhs,rhs,weight,fourth,empty,Nat.mul_eq_zero] at before
  subst k
  simp [Level,Above,rhs,fourth]

theorem Solved.unchanged (pre : Valid s) (noWrites : result.updates = []) : Solved s result := by
  refine ⟨s,pre,Progress.refl _,fun next => ?_⟩
  unfold Plan.realizes
  cases result.result <;> simp [noWrites,Equations.nil_iff,eq_comm]
  rintro rfl
  exact pre.1

theorem Solved.swap (p : Route) (pre : Valid s) (user : sender < 2^160)
    (exec : (Terms.method p).execute {args,sender,read := s,static} rs = some result)
    (returned : result.result = .success n) : Solved s result := by
  have accepted := (Method.required exec returned).1
  have arity : args.length = 2 := (beq_iff_eq.mp (Bool.and_eq_true_iff.mp accepted).1).symm
  obtain ⟨amount,minimum,rfl⟩ : ∃ a b, args = [a,b] := by
    match args with
    | [a,b] => exact ⟨a,b,rfl⟩
    | [] | [_] | _::_::_::_ => simp at arity
  obtain ⟨other,rfl,rfl,d,v,q⟩ := swap_required exec returned user
  cases Option.some.inj ((execute q user other).symm.trans exec)
  refine ⟨_,⟨q.preserves pre.1,Or.inr ?_⟩,
    ⟨fun _ h => q.level h,fun _ => scalar_post ..,fun _ => scalar_post ..⟩,
    fun _ => q.realizes pre.1⟩
  rw [scalar_post]
  rcases pre.2 with rfl | active
  · have hx := q.hx
    simp [Route.x,empty] at hx
  · exact active

theorem Solved.seed (pre : Valid s) (user : sender < 2^160)
    (exec : seedMethod.execute {args,sender,read := s,static} rs = some result)
    (returned : result.result = .success n) : Solved s result := by
  have accepted := (Method.required exec returned).1
  have arity : args.length = 1 := (beq_iff_eq.mp (Bool.and_eq_true_iff.mp accepted).1).symm
  obtain ⟨lots,rfl⟩ : ∃ a, args = [a] := by
    match args with
    | [a] => exact ⟨a,rfl⟩
    | [] | _::_::_ => simp at arity
  obtain ⟨noShares,other,positive,fit,rfl,rfl⟩ := seed_required exec returned user
  have init : s = empty := pre.2.resolve_right (by omega)
  subst s
  cases Option.some.inj ((execute_seed user other positive fit).symm.trans exec)
  refine ⟨seeded sender lots,⟨seeded_valid user lots,Or.inr ?_⟩,
    Progress.seed _ _,fun _ => seed_realizes user⟩
  simp [seeded,reserve,positive]

private theorem classify {m : Method} (found : Stable.method name = some m) :
    m.body = [] ∨ m = seedMethod ∨ ∃ p, m = Terms.method p := by
  have member := List.mem_of_find?_eq_some found
  have names : Stable.methods.map (·.name) = ["reserves","adminFees","totalShares","seed",
      "swapAB","swapAC","swapBA","swapBC","swapCA","swapCB"] := rfl
  have cases : name ∈ Stable.methods.map (·.name) :=
    List.mem_map.mpr ⟨m,member,by simpa using List.find?_some found⟩
  rw [names] at cases
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · cases found; exact .inl rfl
  · cases found; exact .inl rfl
  · cases found; exact .inl rfl
  · exact .inr (.inl (Option.some.inj (found.symm.trans seed_lookup)))
  · exact .inr (.inr ⟨.ab,Option.some.inj (found.symm.trans (Terms.lookup .ab))⟩)
  · exact .inr (.inr ⟨.ac,Option.some.inj (found.symm.trans (Terms.lookup .ac))⟩)
  · exact .inr (.inr ⟨.ba,Option.some.inj (found.symm.trans (Terms.lookup .ba))⟩)
  · exact .inr (.inr ⟨.bc,Option.some.inj (found.symm.trans (Terms.lookup .bc))⟩)
  · exact .inr (.inr ⟨.ca,Option.some.inj (found.symm.trans (Terms.lookup .ca))⟩)
  · exact .inr (.inr ⟨.cb,Option.some.inj (found.symm.trans (Terms.lookup .cb))⟩)

theorem solve (pre : Valid s) (user : sender < 2^160)
    (attempt : Stable.attempt name {args,sender,read := s,static} rs = some result) :
    Solved s result := by
  cases tag : result.result with
  | failure why =>
    exact ⟨s,pre,Progress.refl _,fun _ => by simp [Plan.realizes,tag,eq_comm]⟩
  | success n =>
    cases found : Stable.method name with
    | none =>
      cases rs <;> simp [Contract.attempt,found] at attempt
      cases attempt
      contradiction
    | some m =>
      simp only [Contract.attempt,found] at attempt
      rcases classify found with body|rfl|⟨p,rfl⟩
      · obtain ⟨accepted,noCalls⟩ := Method.required attempt tag
        simp [body,Required] at noCalls
        subst rs
        rw [Method.execute_pure body accepted] at attempt
        cases attempt
        exact Solved.unchanged pre rfl
      · exact Solved.seed pre user attempt tag
      · exact Solved.swap p pre user attempt tag

/-- For arbitrary decoded requests the reply witness must be exact. Every
    completed call, whether reverted or successful, determines a unique valid
    next state. No implicit choice of a different root or rounding is left. -/
theorem total (pre : Valid s) (user : sender < 2^160)
    (name : String) (args : List Nat) (static : Bool) (rs : List Reply) :
    let c : Context := {args,sender,read := s,static}
    match Stable.attempt name c rs with
    | none => ∀ out next, ¬Stable.admits name c rs out next
    | some attempt => ∃ after, Valid after ∧ Progress s after ∧ ∀ out next,
        Stable.admits name c rs out next ↔ out = attempt.toOutcome ∧ next = after := by
  dsimp only
  have wire : Ty.address.fits sender = true := by simp [Ty.fits,user]
  cases attempt : Stable.attempt name {args,sender,read := s,static} rs with
  | none =>
    intro out next admitted
    obtain ⟨_,exec,_⟩ := (Contract.admits_iff_attempt Stable.checked wire pre.1).mp admitted
    rw [attempt] at exec
    contradiction
  | some plan =>
    obtain ⟨after,post,progress,exactPlan⟩ := solve pre user attempt
    refine ⟨after,post,progress,fun out next => ?_⟩
    rw [Contract.admits_iff_attempt Stable.checked wire pre.1]
    simp [attempt,exactPlan]

theorem step (pre : Valid s) {out : Outcome} {locked : Bool}
    (h : Stable.enter locked name {args,sender,read := s,static} rs out t) :
    Valid t ∧ Progress s t := by
  cases locked with
  | true =>
    rw [Contract.enter_locked (by rfl)] at h
    rw [h.2.2]
    exact ⟨pre, Progress.refl _⟩
  | false =>
    rw [Contract.enter_free] at h
    have user : sender < 2^160 := by simpa [Ty.fits] using h.2.1
    have resolved := total pre user name args static rs
    dsimp only at resolved
    split at resolved
    · exact False.elim (resolved out t h)
    · obtain ⟨after,post,progress,unique⟩ := resolved
      rw [((unique out t).mp h).2]
      exact ⟨post,progress⟩

/-- Finite histories include every method, invalid requests, repeated
    initialization attempts, static calls and entries during a guarded call. -/
inductive History : State → State → Prop
  | start (s : State) : History s s
  | call {s t u : State} {name : String} {args : List Nat} {sender : Nat} {static locked : Bool}
      {rs : List Reply} {out : Outcome} :
      History s t →
      Stable.enter locked name {args,sender,read := t,static} rs out u → History s u

theorem History.progress (history : History s t) (pre : Valid s) : Valid t ∧ Progress s t := by
  induction history with
  | start => exact ⟨pre,Progress.refl _⟩
  | call _ h ih =>
    obtain ⟨post,move⟩ := step ih.1 h
    exact ⟨post,ih.2.trans move⟩

theorem History.from_deployment {creator : Nat} {out : Outcome}
    (deployed : Stable.initializes creator [] out s) (history : History s t) : Valid t := by
  rw [Contract.default_zero (by rfl) deployed] at history
  exact (history.progress Valid.initial).1

end FormalEVM.DSL.Examples.Stable
