import Hence.Core.Refute.Command

/-!
A search for calls that break an invariant of the source. A life consists of calls that keep the invariants, so no theorem
about lives can see such a call: without this search a false invariant hides the mistake that breaks it.

The calls are played on the same source without its invariants. What Lean checks is `Unkept`: a life of the source as it is,
and one more call of the source without its invariants, after which one of them does not hold.
-/
namespace Hence.Core.Refute
open Lean Meta Elab Spec

/- ## The source without its invariants -/

/-- Some value is written as `?`, so the invariants determine it. -/
def solves : Body → Bool
  | .stop | .ret _ => false
  | .step _ _ s rest => (match s with | .write _ _ (.solve _) => true | _ => false) || solves rest
  | .branch _ _ x y rest => solves x || solves y || solves rest
  | .inline _ _ _ _ x rest => solves x || solves rest

/-- The tables in which some value is written as `?`. -/
def unknownIn : Body → List String
  | .stop | .ret _ => []
  | .step _ _ s rest => (match s with | .write t _ (.solve _) => [t] | _ => []) ++ unknownIn rest
  | .branch _ _ x y rest => unknownIn x ++ unknownIn y ++ unknownIn rest
  | .inline _ _ _ _ x rest => unknownIn x ++ unknownIn rest

/-- An equation that reads one of these tables, so it can say what the value is, see `Rule.pinned`. -/
def equates (ts : List String) : Rule → Bool
  | .holds (.op .eq x y) | .every _ (.op .eq x y) => ts.any fun t => !x.avoids t || !y.avoids t
  | _ => false

/-- Without the invariants. Sums stay if some value is written as `?`, which has no value without them. An equation stays only if the
constructor needs it: without a creation nothing is found at all, and a rule that stays cannot be found broken. -/
def loose (p : Core.Spec) : Core.Spec :=
  let open_ := (p.creation :: p.receive.toList ++ p.methods).any fun m => solves m.body
  {p with invariants := if open_ then p.invariants.filter fun i => i.rule matches .sum .. || equates (unknownIn p.creation.body) i.rule else []}

/-- The method writes some value as `?`. If no value fits the invariants, such a call fails, and that is no mistake of the source. -/
def solving (p : Core.Spec) : Input → Bool
  | .method name _ => p.methods.any fun m => m.canonical == name && solves m.body
  | _ => p.receive.any fun m => solves m.body

/-- This invariant can fail for a call that is reachable. Neither the call nor one that came in while it was waiting is of a kind that
fails instead. -/
inductive Unkept (p : Core.Spec) (i : Invariant) : Prop
  | birth {me : Nat} {c : Ctx} {args : List Nat} {r : Outcome} (plain : solves p.creation.body = false) (born : Born (loose p) me c args r)
      (no : ¬ i.rule.Holds r.state)
  | call (h : Life p) (c : Call) (plain : c.all.any (solving p ·.input) = false) (fits : c.Fits (loose p) h.me h.state)
      (no : ¬ i.rule.Holds c.result.state ∨ ¬ i.rule.Keeps h.state c.result.state)

/- ## The check -/

/-- A failed evaluation gives no evidence against the rule. A concrete total
    can be rejected only when the sum was independently certified. -/
def disagrees (l : Store) (outer ts : List Ty) (part total : Spec.Expr) : Bool :=
  (shapes l.marks outer).any fun row =>
    let os := row.map (·.getD (l.marks.foldl max 0 + 1))
    decide (keysFit outer os) && (Projection.measure l ts part (os.map some)).any fun n =>
      total.eval l.state nobody os != some n

theorem disagrees_sound {l : Store} {outer ts : List Ty} {part total : Spec.Expr}
    (e : disagrees l outer ts part total = true) : ¬ (Rule.sum outer ts part total).Holds l.state := by
  intro valid
  simp only [disagrees,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true,bne_iff_ne] at e
  obtain ⟨_,_,fit,n,measured,wrong⟩ := e
  obtain ⟨g,m,ht,he,ha⟩ := valid _ fit
  obtain ⟨f,hf,hadd⟩ := Projection.measured (Projection.concrete _) (List.length_map some) measured
  have agree : Adds ts f m := ha.congr fun k hk => Option.some.inj ((hf k hk).symm.trans (he k hk))
  exact wrong (ht.trans (congrArg some (agree.unique hadd)))

/-- The rule does not hold in this state. -/
def fails (l : Store) : Rule → Bool
  | .holds e => !decide (e.True l.state nobody [])
  | .every tys e =>
    let other := l.marks.foldl max 0 + 1
    (shapes l.marks tys).any fun env =>
      let ks := env.map (·.getD other)
      decide (keysFit tys ks) && !decide (e.True l.state nobody ks)
  | r@(.sum outer ts body rhs) =>
    match r.whole? with
    | some (t,types,all) => all.eval l.state nobody [] != some (l.total t types)
    | none => disagrees l outer ts body rhs
  | .grows .. => false

/-- The fraction has decreased, or is not defined. -/
def falls (l l' : Store) (r : Rule) : Bool := !r.kept l l'

theorem fails_sound {l : Store} : ∀ {r : Rule}, fails l r = true → ¬ r.Holds l.state
  | .holds e, h, no => by simp only [fails,Bool.not_eq_true',decide_eq_false_iff_not] at h; exact h no
  | .every tys e, h, no => by
    simp only [fails,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not] at h
    obtain ⟨env,_,fit,bad⟩ := h
    exact bad (no _ fit)
  | .sum .., h, holds => by
    rw [fails] at h
    split at h
    · next t tys total is =>
      rw [Rule.whole?_eq is] at holds
      obtain ⟨n,e,sum⟩ := Rule.whole_holds.mp holds
      exact (bne_iff_ne.mp h) (e.trans (congrArg some (sum.adds.unique (l.total_sound t tys).adds)))
    · exact disagrees_sound h holds
  | .grows .., h, _ => by cases h

theorem falls_sound {l l' : Store} {r : Rule} (h : falls l l' r = true) : ¬ r.Keeps l.state l'.state := by
  cases r <;> try (simp [falls,Rule.kept] at h; done)
  rintro ⟨n,d,n',d',e₁,e₂,e₃,e₄,le⟩
  simp [falls,Rule.kept,e₁,e₂,e₃,e₄] at h
  omega

/-- All calls but the last one are a life of the source, and the last one breaks this invariant. -/
def Story.unkept (p : Core.Spec) (i : Invariant) (t : Story) : Bool :=
  match t.entries.getLast? with
  | none => !solves p.creation.body && t.creator.Real && accepts p.creation.inputs t.args && t.birth.replays (loose p) && fails t.first i.rule
  | some e =>
    let before := {t with entries := t.entries.dropLast}
    let l := Story.last t.first before.entries
    !e.call.all.any (solving p ·.input) && before.good p && e.good (loose p) t.creator.self l && (fails e.after i.rule || falls l e.after i.rule)

theorem Story.unkept_sound {p : Core.Spec} {i : Invariant} {t : Story} (h : t.unkept p i = true) : Unkept p i := by
  unfold Story.unkept at h
  split at h
  · simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨plain,real⟩,typed⟩,runs⟩,no⟩ := h
    have runs : (loose p).create t.creator t.args = _ := follows_nil (replays_sound runs)
    exact .birth (me := t.creator.self) (r := ⟨t.first.state,t.values,t.logs⟩) plain
      ⟨real,rfl,typed,by rw [runs]; exact rfl⟩ (fails_sound no)
  · next e _ =>
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
    exact .call (Story.life _ h.1.1.2) e.call h.1.1.1 (Entry.fits h.1.2) (h.2.imp fails_sound falls_sound)

/- ## The search -/

/-- How far a condition is from failing: it fails where this is positive. -/
def margin (s : Spec.State) (env : List Nat) : Spec.Expr → Int
  | .op .le a b => sides a b fun a b => a - b
  | .op .lt a b => sides a b fun a b => a - b + 1
  | .op .eq a b => sides a b fun a b => if a = b then -1 else (a - b).natAbs
  | .ite c x (.lit 0) => max (margin s env c) (margin s env x)
  | .ite c (.lit 1) y => min (margin s env c) (margin s env y)
  | .ite c x y => if c.eval s nobody env = some 0 then margin s env y else margin s env x
  | e => if e.eval s nobody env = some 1 then -1 else 1
where sides (a b : Spec.Expr) (f : Int → Int → Int) : Int := match a.eval s nobody env, b.eval s nobody env with
  | some a, some b => f a b
  | _, _ => 1

/-- How far the change from `l` to `l'` breaks the rule. The check decides whether it does, and the size only guides the search. -/
def ruleGap (before : Option Store) (l : Store) (r : Rule) : Int :=
  let size : Int := match r, before with
    | .holds e, _ => margin l.state [] e
    | .grows num den, some b => match num.eval b.state nobody [], den.eval b.state nobody [], num.eval l.state nobody [], den.eval l.state nobody [] with
      | some n, some d, some n', some d' => if n = n' && d = d' then ruledOut else (n * d' : Nat) - (n' * d : Nat)
      | _, _, _, _ => 1
    | _, _ => -1
  if fails l r || before.any fun b => falls b l r then max 1 size else min 0 size

/-- The states after the creation and after each call. -/
def Story.states (t : Story) : List (Option Store × Store) :=
  (none,t.first) :: ((t.first :: t.entries.map (·.after)).zip (t.entries.map (·.after))).map fun (a,b) => (some a,b)

/-- Before each of these states a call that would have failed in place of breaking an invariant. -/
def Story.solved (p : Core.Spec) (t : Story) : List Bool := solves p.creation.body :: t.entries.map (·.call.all.any (solving p ·.input))

def Story.unkeptBy (p : Core.Spec) (t : Story) : Int :=
  if (t.states.zip (t.solved p)).any fun ((a,b),x) => x && p.invariants.any fun i => ruleGap a b i.rule > 0 then ruledOut else
  (t.states.flatMap fun (a,b) => p.invariants.map fun i => ruleGap a b i.rule).foldl max ruledOut

/-- The calls up to the first one that breaks an invariant, and the first invariant that it breaks. -/
def Story.upToBreak (p : Core.Spec) (t : Story) : Option (Story × Invariant) :=
  t.states.zipIdx.findSome? fun ((a,b),k) =>
    (p.invariants.find? fun i => ruleGap a b i.rule > 0).map fun i => ({t with entries := t.entries.take k},i)

/-- Searches calls that break an invariant of the contract. With them it adds the theorem `name : Unkept …`. -/
unsafe def unkeptUnsafe (name : Name) (spec : Lean.Expr) : MetaM Verdict := do
  let p ← evalExpr Core.Spec (.const ``Core.Spec []) spec
  let a : Asked := {spec, life := mkApp (.const ``Life []) spec, body := .const ``True []}
  if p.invariants.isEmpty then return .cannot m!"{p.name} has no invariants"
  let candidate := loose p
  let (found,effort) ← match ← a.search [candidate] (·.toStory.unkeptBy p) (·.toStory.good candidate) with
    | .ok x => pure x
    | .error why => return .cannot why
  let some (_,x,_) := found | return .nothing {effort with requiredRules := (candidate.invariants.map (·.line)).eraseDups}
  let some (t,i) := x.story.upToBreak p | return .cannot "the search and the check disagree about an invariant. This is an error of Hence"
  let story := name ++ `story
  addAndCompile <| .defnDecl {name := story, levelParams := [], type := .const ``Story [], value := t.quote, hints := .regular 0, safety := .safe}
  let good ← mkEq (← mkAppM ``Story.unkept #[spec,toExpr i,.const story []]) (.const ``Bool.true [])
  let g ← mkFreshExprSyntheticOpaqueMVar good
  let rest ← Term.TermElabM.run' <| Tactic.run g.mvarId! <| Tactic.evalTactic (← `(tactic| native_decide))
  unless rest.isEmpty do throwError "the calls could not be checked"
  let good ← mkAuxTheorem good (← instantiateMVars g)
  let type ← mkAppM ``Unkept #[spec,toExpr i]
  addDecl <| .thmDecl {name := name, levelParams := [], type := type, value := ← mkAppOptM ``Story.unkept_sound #[spec,toExpr i,mkConst story,good]}
  let ns := t.names p []
  let when_ := if t.entries.isEmpty then "after the creation" else s!"after call {t.entries.length}"
  let claim := s!"the invariant in line {i.line}"
  let plain := match i.rule with
    | .grows .. => s!"{claim} says that a value never decreases, and call {t.entries.length} decreases it"
    | _ => s!"{claim} does not hold {when_}"
  let payments := x.payments.filter (·.1 < t.entries.length)
  let report := (Data.story t).report [(p.name,p)] ns [] 0 payments
  return .refuted name {report with claim, plain := some plain, rule := some i.line} effort


@[implemented_by unkeptUnsafe]
opaque unkept (name : Name) (spec : Lean.Expr) : MetaM Verdict

/-- `check_invariants name : Pool.spec` searches calls that break an invariant of the source. -/
elab "check_invariants " name:ident " : " t:term : command => Command.liftTermElabM <| withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) do
  let e ← Term.elabTermEnsuringType t (Lean.Expr.const ``Core.Spec [])
  Term.synthesizeSyntheticMVarsNoPostponing
  match ← unkept ((← getCurrNamespace) ++ name.getId) (← instantiateMVars e) with
  | .refuted _ x e => logErrorAt name m!"an invariant does not hold: {x.needs}\n{x.text}\n  found after {e.text}"
  | .nothing n => logInfoAt name m!"no call that breaks an invariant was found among {n.text}. That is not a proof that the invariants hold.{n.scope}"
  | .cannot why => logErrorAt name why

end Hence.Core.Refute
