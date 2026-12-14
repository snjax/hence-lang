import FormalEVM.DSL.Attempt
import FormalEVM.DSL.Examples.V1Complete

namespace FormalEVM.DSL.Examples.V1

/-- Before any liquidity is issued the only reachable state is zero. -/
def Valid (s : State) : Prop :=
  V1.invariant s ∧ (s = empty ∨ 0 < s (.scalar "shares"))

/-- An overapproximation for induction. Changes are tied to both the accepted
    plan (including child addresses and replies) and its exact state update. -/
inductive Movement : State → Plan → State → Prop
  | unchanged {s : State} {p : Plan} :
      (p.trace = [] ∨ ∃ why, p.result = .failure why) → Movement s p s
  | seed {lp a b : Nat} : lp < 2^160 → lp ≠ 256 → a < 2^256 → b < 2^256 → 0 < a → 0 < b →
      Movement empty (seedPlan lp a b) (seeded lp a b)
  | trade {s : State} {sender dx dy result : Nat} (d : Direction) :
      sender < 2^160 → sender ≠ 256 → dx < 2^256 → dy < 2^256 →
      0 < s d.input → dy < s d.output → Fair (s d.input) (s d.output) dx dy →
      Movement s (settledPlan d sender dx dy result) (d.update s dx dy)

def Solved (s : State) (p : Plan) : Prop :=
  ∃ after, Valid after ∧ Movement s p after ∧ ∀ next, p.realizes V1 s next ↔ next = after

variable {s : State} {p : Plan} {sender n : Nat}
  {rs : List Reply} {static : Bool} {args : List Nat} {name : String}

theorem Valid.initial : Valid empty := ⟨valid_empty,Or.inl rfl⟩

theorem Solved.unchanged (pre : Valid s) (noWrites : p.updates = [])
    (noEffects : p.trace = []) : Solved s p := by
  refine ⟨s,pre,.unchanged (.inl noEffects),fun next => ?_⟩
  unfold Plan.realizes
  cases p.result <;> simp [noWrites,Equations.nil_iff,eq_comm]
  rintro rfl
  exact pre.1

theorem Solved.settled {dx dy result : Nat} (d : Direction) (pre : Valid s)
    (user : sender < 2^160) (other : sender ≠ 256)
    (wire : dx < 2^256) (fit : dy < 2^256) (hx : 0 < s d.input)
    (fair : Fair (s d.input) (s d.output) dx dy) (bound : dy < s d.output) :
    Solved s (settledPlan d sender dx dy result) := by
  have fits := Nat.le_of_lt bound
  refine ⟨d.update s dx dy,⟨d.preserves pre.1 fair fits,Or.inr ?_⟩,
    .trade d user other wire fit hx bound fair, fun _ => settled_iff pre.1 fair fits⟩
  rcases pre.2 with rfl | active
  · simp [empty] at hx
  · cases d <;> simp [Direction.update,Direction.input,Direction.output,credit,replace,active]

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

theorem Solved.swap (d : Direction) (pre : Valid s) (user : sender < 2^160)
    (exec : d.swapMethod.execute {args,sender,read := s,static} rs = some p)
    (returned : p.result = .success n) : Solved s p := by
  obtain ⟨dx,minimum,h⟩ := pair (by cases d <;> rfl) exec returned
  change args = [dx,minimum] at h
  subst args
  obtain ⟨wire,limit,hx,positive,enough,other,fit,rfl,rfl⟩ := swap_required d exec returned user
  have hy : 0 < s d.output := by
    by_cases hz : s d.output = 0
    · simp [exactIn,hz] at enough; omega
    · omega
  have settled := execute_in d user other wire limit positive hx hy fit enough
  cases Option.some.inj (settled.symm.trans exec)
  exact Solved.settled d pre user other wire fit hx (input_fair hx _ dx) (input_bound hx hy dx)

theorem Solved.buy (d : Direction) (pre : Valid s) (user : sender < 2^160)
    (exec : d.buyMethod.execute {args,sender,read := s,static} rs = some p)
    (returned : p.result = .success n) : Solved s p := by
  obtain ⟨dy,maximum,h⟩ := pair (by cases d <;> rfl) exec returned
  change args = [dy,maximum] at h
  subst args
  obtain ⟨wire,limit,hx,positive,hy,enough,other,rfl,rfl⟩ := buy_required d exec returned user
  have settled := execute_out d user other wire limit positive hx hy enough
  cases Option.some.inj (settled.symm.trans exec)
  exact Solved.settled d pre user other (Nat.lt_of_le_of_lt enough limit) wire hx
    (output_fair hy _) hy

private theorem pull_def (h) : TokenABI.select "transferFrom" .bool h = pull := rfl

theorem Solved.seed (pre : Valid s) (user : sender < 2^160)
    (exec : seedMethod.execute {args,sender,read := s,static} rs = some p)
    (returned : p.result = .success n) : Solved s p := by
  obtain ⟨a,b,h⟩ := pair (by rfl) exec returned
  change args = [a,b] at h
  subst args
  have checks := Method.required exec returned
  simp [seedMethod,Contract.method,V1,guardCalls,Required,Signature.accepts,Ty.fits,Expr.eval,pull_def,
    wireArgs,Expr.output,user,pull] at checks
  obtain ⟨⟨ha,hb⟩,noShares,pa,pb,other,rest⟩ := checks
  simp [ha,hb] at rest
  obtain ⟨_,_,_,rfl,rfl,_,_,rfl,rfl,rfl,rfl⟩ := rest
  have init : s = empty := pre.2.resolve_right (by omega)
  subst s
  have seededExec := execute_seed user other ha hb (Nat.pos_of_ne_zero pa) (Nat.pos_of_ne_zero pb)
  cases Option.some.inj (seededExec.symm.trans exec)
  refine ⟨seeded sender a b,⟨seeded_valid _ _ _, Or.inr ?_⟩,
    .seed user other ha hb (Nat.pos_of_ne_zero pa) (Nat.pos_of_ne_zero pb),fun next => ?_⟩
  · simpa [seeded,replace] using Nat.pos_of_ne_zero pa
  · constructor
    · intro realizes
      change Equations _ _ _ ∧ _ at realizes
      exact funext fun k => realizes.1.agree (seed_equations sender a b) (by simp [seedPlan])
    · rintro rfl
      exact ⟨seed_equations _ _ _,seeded_valid _ _ _⟩

private theorem classify {m : Method} (found : V1.method name = some m) :
    m.body = [] ∨ m = seedMethod ∨ m = Direction.aToB.swapMethod ∨
    m = Direction.bToA.swapMethod ∨ m = Direction.aToB.buyMethod ∨ m = Direction.bToA.buyMethod := by
  have member := List.mem_of_find?_eq_some found
  have names : V1.methods.map (·.name) = ["seed","reservesA","reservesB","totalShares",
      "balanceOf","swapA","swapB","buyB","buyA"] := rfl
  have cases : name ∈ V1.methods.map (·.name) :=
    List.mem_map.mpr ⟨m,member,by simpa using List.find?_some found⟩
  rw [names] at cases
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases found
  · exact .inr (.inl rfl)
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl rfl)))
  · exact .inr (.inr (.inr (.inr (.inl rfl))))
  · exact .inr (.inr (.inr (.inr (.inr rfl))))

theorem solve (pre : Valid s) (user : sender < 2^160)
    (attempt : V1.attempt name {args,sender,read := s,static} rs = some p) :
    Solved s p := by
  cases result : p.result with
  | failure why =>
    exact ⟨s,pre,.unchanged (.inr ⟨why,result⟩),fun _ => by simp [Plan.realizes,result,eq_comm]⟩
  | success n =>
    cases found : V1.method name with
    | none =>
      cases rs <;> simp [Contract.attempt,found] at attempt
      cases attempt
      contradiction
    | some m =>
      simp only [Contract.attempt,found] at attempt
      rcases classify found with body|rfl|rfl|rfl|rfl|rfl
      · obtain ⟨accepted,empty⟩ := Method.required attempt result
        simp [body,Required] at empty
        subst rs
        rw [Method.execute_pure body accepted] at attempt
        cases attempt
        exact Solved.unchanged pre rfl (by unfold Outcome.ofValue; split <;> rfl)
      · exact Solved.seed pre user attempt result
      · exact Solved.swap .aToB pre user attempt result
      · exact Solved.swap .bToA pre user attempt result
      · exact Solved.buy .aToB pre user attempt result
      · exact Solved.buy .bToA pre user attempt result

/-- For any request and any finite list of replies, the only possible reason for
    an empty relation is an incomplete or surplus reply witness. In particular
    contradictory equations, unsatisfied postconditions and unconstrained
    next states are ruled out for every completed interaction. -/
theorem total (pre : Valid s) (user : sender < 2^160)
    (name : String) (args : List Nat) (static : Bool) (rs : List Reply) :
    let c : Context := {args,sender,read := s,static}
    match V1.attempt name c rs with
    | none => ∀ out next, ¬V1.admits name c rs out next
    | some plan => ∃ after, Valid after ∧ ∀ out next,
        V1.admits name c rs out next ↔ out = plan.toOutcome ∧ next = after := by
  dsimp only
  have wire : Ty.address.fits sender = true := by simp [Ty.fits,user]
  cases attempt : V1.attempt name {args,sender,read := s,static} rs with
  | none =>
    intro out next admitted
    obtain ⟨_,exec,_⟩ := (Contract.admits_iff_attempt V1.checked wire pre.1).mp admitted
    rw [attempt] at exec
    contradiction
  | some plan =>
    obtain ⟨after,post,_,exactPlan⟩ := solve pre user attempt
    refine ⟨after,post,fun out next => ?_⟩
    rw [Contract.admits_iff_attempt V1.checked wire pre.1]
    simp [attempt,exactPlan]

theorem movement {out : Outcome} {next : State} (pre : Valid s)
    (step : V1.admits name {args,sender,read := s,static} rs out next) :
    ∃ plan, out = plan.toOutcome ∧ Movement s plan next := by
  obtain ⟨plan,attempt,rfl,post⟩ :=
    (Contract.admits_iff_attempt step.1 step.2.1 step.2.2.1).mp step
  have user : sender < 2^160 := by simpa [Ty.fits] using step.2.1
  obtain ⟨after,_,move,unique⟩ := solve pre user attempt
  exact ⟨plan,rfl,by rw [(unique next).mp post]; exact move⟩

inductive Reachable : State → Prop
  | create {creator : Nat} {out : Outcome} {s : State} :
      V1.initializes creator [] out s → Reachable s
  | call {s : State} {name : String} {args : List Nat} {sender : Nat} {static : Bool}
      {rs : List Reply} {out : Outcome} {next : State} :
      Reachable s →
      V1.admits name {args,sender,read := s,static} rs out next → Reachable next

theorem Reachable.valid (h : Reachable s) : Valid s := by
  induction h with
  | create init =>
    rw [Contract.default_zero (by rfl) init]
    exact Valid.initial
  | @call s name args sender static rs out next _ step ih =>
    have user : sender < 2^160 := by simpa [Ty.fits] using step.2.1
    have resolved := total ih user name args static rs
    dsimp only at resolved
    split at resolved
    · exact False.elim (resolved out next step)
    · obtain ⟨after,post,unique⟩ := resolved
      rw [((unique out next).mp step).2]
      exact post

end FormalEVM.DSL.Examples.V1
