import Hence.Core.Spec.Meaning

/-!
A successful call as a relation. `Meaning` computes a flow step by step. For a
theorem about a protocol one wants to know what is true if a call succeeds:
which conditions held, what was asked and answered, and how the new state
follows from the old one. `Method.Does` says this by recursion over the text of
a method, and `method_does` proves that it says neither more nor less than the
flow. Nothing here depends on a contract.
-/
namespace Hence.Core.Spec

/-- One answered call to another contract. `left` is the state that others could see and change
    meanwhile, if some method was open, and `state` the one they left behind. -/
structure Act where
  request : Request
  reply : Reply
  left : Option State := none
  state : State := .empty

/-- The flow makes exactly these calls and succeeds with this outcome. -/
def Flow.Goes : Flow → List Act → Outcome → Prop
  | .done r, [], o => r = o
  | .call q w k, x :: xs, o => (x.request = q ∧ x.left = w.map (·.state)) ∧ (k x.state x.reply).Goes xs o
  | _, _, _ => False

/-- What follows a step, or the end of a block. -/
abbrev Rest := Frame → List Act → Prop

/-- The answer that a request got. -/
def Answered (q : Request) (left : Option State) (xs : List Act) (next : Reply → State → List Act → Prop) : Prop :=
  ∃ x ys, xs = x :: ys ∧ (x.request = q ∧ x.left = left) ∧ next x.reply x.state ys

/-- The methods that others can call while this step waits for them. -/
def Step.during : Step → List String
  | .call _ _ _ _ _ during _ | .send _ _ _ during _ => during
  | _ => []

/-- The step succeeds and `next` holds after it. -/
def Step.Does (p : Spec) (first : Bool) (c : Ctx) (f : Frame) (xs : List Act) (next : Rest) : Step → Prop
  | .bind e => ∃ v, f.eval c e = some v ∧ next (f.bind [v]) xs
  | .choose k test => ∃ n, k.Picks (fun n => test.True f.state c (f.env ++ [n])) n ∧ next (f.bind [n]) xs
  | .require test _ => (∃ v, f.eval c test = some v ∧ v ≠ 0) ∧ next f xs
  | .write table keys change => ∃ ks, f.evalAll c keys = some ks ∧ ∃ d, change.eval f c = some d ∧
      next {f with updates := f.updates ++ [⟨table,ks,d⟩]} xs
  | .emit event es => ∃ vs, f.evalAll c es = some vs ∧ ∃ d, p.events.find? (·.name == event) = some d ∧
      accepts (d.inputs.map Prod.fst) vs = true ∧ next {f with logs := f.logs ++ [⟨event,vs⟩]} xs
  | .call target sig es value trust during _ => ∃ a, f.eval c target = some a ∧ ∃ vs, f.evalAll c es = some vs ∧
      ∃ v, f.eval c value = some v ∧ (accepts sig.inputs vs = true ∧ v < 2^256) ∧
      ((during = [] ∧ Answered (.call a v sig vs trust) none xs fun r _ ys => ∃ rs, r = .returned rs ∧
          accepts sig.outputs rs = true ∧ next (f.bind rs) ys) ∨
       (during ≠ [] ∧ ∃ t, commit p first f.state f.updates = .ok t ∧
          Answered (.call a v sig vs trust) (some t) xs fun r s ys => ∃ rs, r = .returned rs ∧
            accepts sig.outputs rs = true ∧ next ({f with state := s, updates := []}.bind rs) ys))
  | .send target value gas during _ => ∃ a, f.eval c target = some a ∧ ∃ v, f.eval c value = some v ∧ v < 2^256 ∧
      ((during = [] ∧ Answered (.send a v gas) none xs fun r _ ys => (∃ rs, r = .returned rs) ∧ next f ys) ∨
       (during ≠ [] ∧ ∃ t, commit p first f.state f.updates = .ok t ∧
          Answered (.send a v gas) (some t) xs fun r s ys => (∃ rs, r = .returned rs) ∧ next {f with state := s, updates := []} ys))
  | .create name inputs es value _ => ∃ vs, f.evalAll c es = some vs ∧ ∃ v, f.eval c value = some v ∧
      (accepts inputs vs = true ∧ v < 2^256) ∧
      Answered (.create name inputs vs v) none xs fun r _ ys => ∃ a, r = .returned [a] ∧ (a ≠ 0 ∧ a < 2^160) ∧
        next (f.bind [a]) ys

def Body.Does (p : Spec) (first : Bool) (c : Ctx) : Body → Frame → List Act → (List Nat → Rest) → Rest → Prop
  | .stop, f, xs, _, next => next f xs
  | .ret es, f, xs, back, _ => ∃ vs, f.evalAll c es = some vs ∧ back vs f xs
  | .step _ _ s rest, f, xs, back, next => s.Does p first c f xs fun g ys => rest.Does p first c g ys back next
  | .branch _ test yes no rest, f, xs, back, next =>
    let join : Rest := fun g ys => rest.Does p first c {g with env := f.env} ys back next
    ∃ v, f.eval c test = some v ∧ (v ≠ 0 ∧ yes.Does p first c f xs back join ∨ v = 0 ∧ no.Does p first c f xs back join)
  | .inline _ _ _ args body rest, f, xs, back, next =>
    let after : List Nat → Rest := fun vs g ys => rest.Does p first c {g with env := f.env ++ vs} ys back next
    ∃ vs, f.evalAll c args = some vs ∧ body.Does p first c {f with env := vs} xs after (after [])

/-- The end of a method: the results fit, no answer is left over, and the updates are committed. -/
def Finish (p : Spec) (first : Bool) (outputs : List Slot) (o : Outcome) (vs : List Nat) : Rest := fun f xs =>
  accepts outputs vs = true ∧ xs = [] ∧ commit p first f.state f.updates = .ok o.state ∧ vs = o.values ∧ f.logs = o.logs

/-- The call succeeds with these answers and this outcome. -/
def Method.Does (p : Spec) (first : Bool) (m : Method) (s : State) (c : Ctx) (args : List Nat) (xs : List Act)
    (o : Outcome) : Prop :=
  accepts m.inputs args = true ∧ (c.value = 0 ∨ m.payable = true) ∧
    m.body.Does p first c {state := s, env := args} xs (Finish p first m.outputs o) (Finish p first m.outputs o [])

/-! ### The relation and the flow agree -/

variable {p : Spec} {first : Bool} {c : Ctx} {o : Outcome}

theorem goes_fail {why : Failure} {xs : List Act} : (Flow.fail why).Goes xs o ↔ False := by cases xs <;> exact Iff.rfl
theorem goes_stuck {xs : List Act} : Flow.stuck.Goes xs o ↔ False := by cases xs <;> exact Iff.rfl

theorem goes_call {q : Request} {w : Option Window} {k : State → Reply → Flow} {xs : List Act} :
    (Flow.call q w k).Goes xs o ↔ Answered q (w.map (·.state)) xs fun r s ys => (k s r).Goes ys o := by
  constructor
  · cases xs with
    | nil => exact False.elim
    | cons x xs => exact fun h => ⟨x,xs,rfl,h.1,h.2⟩
  · rintro ⟨x,ys,rfl,h,g⟩; exact ⟨h,g⟩

theorem Answered.congr {q : Request} {left : Option State} {xs : List Act} {a b : Reply → State → List Act → Prop}
    (h : ∀ r s ys, a r s ys ↔ b r s ys) : Answered q left xs a ↔ Answered q left xs b := by
  simp only [Answered,h]

theorem step_does {step : Step} {f : Frame} {xs : List Act} {next : Frame → Flow} :
    (step.run p first c f next).Goes xs o ↔ step.Does p first c f xs fun g ys => (next g).Goes ys o := by
  cases step with
  | bind e =>
    unfold Step.run Step.Does; dsimp only
    split <;> simp_all [goes_fail]
  | choose k test =>
    unfold Step.run Step.Does; dsimp only
    split
    · next h =>
      constructor
      · exact fun g => ⟨_,h.choose_spec,g⟩
      · rintro ⟨n,hn,g⟩; rwa [h.choose_spec.unique hn]
    · next h =>
      refine ⟨fun g => ?_,fun ⟨n,hn,_⟩ => (h ⟨n,hn⟩).elim⟩
      split at g
      · exact (goes_stuck.mp g).elim
      · exact (goes_fail.mp g).elim
  | require test why =>
    unfold Step.run Step.Does; dsimp only
    split <;> simp_all [goes_fail]
  | write table keys change =>
    unfold Step.run Step.Does; dsimp only
    split
    · simp_all
    · next no =>
      refine ⟨fun g => (goes_fail.mp g).elim,?_⟩
      rintro ⟨ks,a,d,b,_⟩; exact (no _ _ a b).elim
  | emit event es =>
    unfold Step.run Step.Does; dsimp only
    split
    · next a b =>
      split <;> simp_all [goes_fail]
    · next no =>
      refine ⟨fun g => (goes_fail.mp g).elim,?_⟩
      rintro ⟨ks,a,d,b,_⟩; exact (no _ _ a b).elim
  | call target sig es value trust during why =>
    have answer (g : Frame) (r : Reply) (ys : List Act) : (match r with
          | .returned rs => if accepts sig.outputs rs then next (g.bind rs) else .fail (why.eval p f c [])
          | .failed said => .fail (why.eval p f c said) : Flow).Goes ys o ↔
        ∃ rs, r = .returned rs ∧ accepts sig.outputs rs = true ∧ (next (g.bind rs)).Goes ys o := by
      cases r with
      | failed => simp [goes_fail]
      | returned rs => dsimp only; split <;> simp_all [goes_fail]
    unfold Step.run Step.Does; dsimp only
    split
    · next a b d =>
      simp only [a,b,d,Option.some.injEq,exists_eq_left']
      split
      · next no => exact ⟨fun g => (goes_fail.mp g).elim,fun h => (no h.1).elim⟩
      · next fits =>
        have fits := Classical.not_not.mp fits
        split
        · next e =>
          rw [goes_call]
          simp only [fits,e,true_and,and_self,ne_eq,not_true_eq_false,false_and,or_false]
          exact Answered.congr fun r _ ys => answer f r ys
        · next e =>
          simp only [fits,e,true_and,and_self,ne_eq,not_false_eq_true,false_and,false_or]
          split
          · next h =>
            rw [goes_call]
            simp only [h,Commit.ok.injEq,exists_eq_left']
            exact Answered.congr fun r s ys => answer {f with state := s, updates := []} r ys
          · next h => simp [h,goes_fail]
          · next h => simp [h,goes_stuck]
    · next no =>
      refine ⟨fun g => (goes_fail.mp g).elim,?_⟩
      rintro ⟨a,ha,vs,hvs,v,hv,_⟩; exact (no _ _ _ ha hvs hv).elim
  | send target value gas during why =>
    have answer (g : Frame) (r : Reply) (ys : List Act) : (match r with
          | .returned _ => next g
          | .failed said => .fail (why.eval p f c said) : Flow).Goes ys o ↔ (∃ rs, r = .returned rs) ∧ (next g).Goes ys o := by
      cases r <;> simp [goes_fail]
    unfold Step.run Step.Does; dsimp only
    split
    · next a b =>
      simp only [a,b,Option.some.injEq,exists_eq_left']
      split
      · next no => exact ⟨fun g => (goes_fail.mp g).elim,fun h => (Nat.not_lt.mpr no h.1).elim⟩
      · next fits =>
        split
        · next e =>
          rw [goes_call]
          simp only [Nat.not_le.mp fits,e,true_and,ne_eq,not_true_eq_false,false_and,or_false]
          exact Answered.congr fun r _ ys => answer f r ys
        · next e =>
          simp only [Nat.not_le.mp fits,e,true_and,ne_eq,not_false_eq_true,false_and,false_or]
          split
          · next h =>
            rw [goes_call]
            simp only [h,Commit.ok.injEq,exists_eq_left']
            exact Answered.congr fun r s ys => answer {f with state := s, updates := []} r ys
          · next h => simp [h,goes_fail]
          · next h => simp [h,goes_stuck]
    · next no =>
      refine ⟨fun g => (goes_fail.mp g).elim,?_⟩
      rintro ⟨a,ha,v,hv,_⟩; exact (no _ _ ha hv).elim
  | create name inputs es value why =>
    unfold Step.run Step.Does; dsimp only
    split
    · next a b =>
      simp only [a,b,Option.some.injEq,exists_eq_left']
      split
      · next no => exact ⟨fun g => (goes_fail.mp g).elim,fun h => (no h.1).elim⟩
      · next fits =>
        rw [goes_call]
        simp only [Classical.not_not.mp fits,true_and,and_self]
        refine Answered.congr fun r _ ys => ?_
        split
        · split
          · next small => simp [small]
          · next no => simp [goes_fail,-not_and]; exact fun x => (no x.1).elim
        · next no =>
          refine ⟨fun g => (goes_fail.mp g).elim,?_⟩
          rintro ⟨a,rfl,_⟩; exact (no a rfl).elim
    · next no =>
      refine ⟨fun g => (goes_fail.mp g).elim,?_⟩
      rintro ⟨a,ha,v,hv,_⟩; exact (no _ _ ha hv).elim

theorem Step.Does.congr {step : Step} {f : Frame} {xs : List Act} {a b : Rest} (h : ∀ g ys, a g ys ↔ b g ys) :
    step.Does p first c f xs a ↔ step.Does p first c f xs b := by
  have : a = b := funext fun g => funext fun ys => propext (h g ys)
  rw [this]

theorem body_does {body : Body} {f : Frame} {xs : List Act} {back : List Nat → Frame → Flow} {next : Frame → Flow} :
    (body.run p first c f back next).Goes xs o ↔
      body.Does p first c f xs (fun vs g ys => (back vs g).Goes ys o) fun g ys => (next g).Goes ys o := by
  induction body generalizing f xs back next with
  | stop => exact Iff.rfl
  | ret es =>
    unfold Body.run Body.Does
    split <;> simp_all [goes_fail]
  | step line names s rest ih =>
    unfold Body.run Body.Does
    exact step_does.trans (Step.Does.congr fun g ys => ih)
  | branch line test yes no rest iy inn ir =>
    unfold Body.run Body.Does; dsimp only
    split
    · next e => simp [e,goes_fail]
    · next e => simp [e,inn,ir]
    · next v no e =>
      have no : v ≠ 0 := no
      simp [e,no,iy,ir]
  | inline line name names args body rest ib ir =>
    unfold Body.run Body.Does; dsimp only
    split
    · next e => simp [e,goes_fail]
    · next e => simp [e,ib,ir]

theorem finish_does {outputs : List Slot} {vs : List Nat} {f : Frame} {xs : List Act} :
    (finish p first outputs vs f).Goes xs o ↔ Finish p first outputs o vs f xs := by
  unfold finish Finish
  split
  · next no => simp [goes_fail,no]
  · next fits =>
    have fits := Classical.not_not.mp fits
    split
    · next t e =>
      obtain ⟨u,ws,ls⟩ := o
      cases xs <;> simp [Flow.Goes,fits,e]
    · next e => simp [goes_fail,e]
    · next e => simp [goes_stuck,e]

/-- A successful call, computed by the flow or described by the relation, is the same thing. -/
theorem method_does {m : Method} {s : State} {args : List Nat} {xs : List Act} :
    (m.flow p first s c args).Goes xs o ↔ m.Does p first s c args xs o := by
  unfold Method.flow Method.Does
  split
  · next no => simp [goes_fail,no]
  · next fits =>
    split
    · next pays =>
      refine ⟨fun g => (goes_fail.mp g).elim,fun h => ?_⟩
      rcases h.2.1 with z | z
      · exact (pays.1 z).elim
      · simp [z] at pays
    · next pays =>
      have pays : c.value = 0 ∨ m.payable = true := by
        by_cases z : c.value = 0
        · exact .inl z
        · exact .inr (by simpa [z] using pays)
      simp only [Classical.not_not.mp fits,pays,true_and]
      rw [body_does]
      simp only [finish_does]

/-- The same for the exchanges in the statement of a certificate. -/
theorem Flow.Goes.after : ∀ {f : Flow} {xs : List Act}, f.Goes xs o →
    f.after (xs.map fun x => ⟨x.request,x.reply,x.state⟩) = some (.done o)
  | .done _, [], h => congrArg (fun r => some (Flow.done r)) h
  | .call q w k, x :: xs, ⟨⟨a,_⟩,h⟩ => by
    simp only [List.map_cons,Flow.after,a,ite_true]
    exact h.after
  | .done _, _ :: _, h | .fail _, _, h | .stuck, _, h => by cases h <;> contradiction
  | .call .., [], h => h.elim

end Hence.Core.Spec
