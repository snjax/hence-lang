import FormalEVM.DSL.TokenSource.Model
import FormalEVM.DSL.Pure

namespace FormalEVM.DSL.TokenSource

/-- A token may be renamed. Its supply and denomination are part of the
    version contract even though decimals alone would not affect storage. -/
structure Compatible (a b : Parameters) : Prop where
  supply : a.supply = b.supply
  units : a.places = b.places
  source : (model a).valid = true
  target : (model b).valid = true

namespace Compatible

variable {a b : Parameters} (h : Compatible a b)
include h

theorem symm : Compatible b a := ⟨h.supply.symm,h.units.symm,h.target,h.source⟩

theorem invariant (s : State) : (model a).invariant s ↔ (model b).invariant s := by
  unfold Contract.invariant
  change _ ∧ (∀ i ∈ [Invariant.sum "balance" (.lit a.supply)], i.holdsAt s) ↔
    _ ∧ (∀ i ∈ [Invariant.sum "balance" (.lit b.supply)], i.holdsAt s)
  rw [h.supply]

theorem plan (p : Plan) (s t : State) :
    p.realizes (model a) s t ↔ p.realizes (model b) s t := by
  unfold Plan.realizes
  cases p.result with
  | failure => rfl
  | success => exact and_congr_right' (h.invariant t)

theorem initial (sender : Nat) (replies : List Reply) (out : Outcome) (s : State) :
    (model a).initializes sender replies out s ↔ (model b).initializes sender replies out s := by
  have same : (model a).initializer = (model b).initializer := by
    cases a
    cases b
    obtain ⟨rfl,_,_,_⟩ := h
    rfl
  simp only [Contract.initializes, h.source, h.target, same, h.plan]

theorem lookup (name : String) (hn : name ≠ "name") (hs : name ≠ "symbol") :
    (model a).method name = (model b).method name := by
  cases a
  cases b
  have eq := h.supply
  have units := h.units
  dsimp only at eq units
  subst_vars
  have noName : ("name" == name) = false := by simp [Ne.symm hn]
  have noSymbol : ("symbol" == name) = false := by simp [Ne.symm hs]
  simp only [Contract.method,List.find?_cons,noName,noSymbol]

/-- Including all return values, failure variants, event traces and updates. -/
theorem common {name : String} (hn : name ≠ "name") (hs : name ≠ "symbol")
    (ctx : Context) (replies : List Reply) (out : Outcome) (s : State) :
    (model a).admits name ctx replies out s ↔ (model b).admits name ctx replies out s := by
  simp only [Contract.admits,h.source,h.target,h.invariant,h.lookup name hn hs]
  cases (model b).method name <;> simp only [h.plan]

omit h in
private theorem readonly {c : Contract} {name : String} {m : Method} {ctx : Context}
    {out : Outcome} {next : State} (lookup : c.method name = some m) (body : m.body = [])
    (step : c.admits name ctx [] out next) : next = ctx.read := by
  cases ok : m.toSignature.accepts ctx.args with
  | true =>
    exact ((Contract.admits_pure_iff step.1 lookup body ok step.2.1 step.2.2.1).mp step).2
  | false =>
    have act := step.2.2.2
    simp [lookup,Method.execute,ok,Plan.realizes] at act
    exact act.2.symm

theorem advance {name : String} {ctx : Context} {out : Outcome} {next : State}
    (step : (model a).admits name ctx [] out next) :
    next = ctx.read ∨ (model b).admits name ctx [] out next := by
  by_cases hn : name = "name"
  · subst name
    left
    exact readonly (m := ⟨⟨"name",[],.string,.view⟩,[],.text a.label⟩) rfl rfl step
  by_cases hs : name = "symbol"
  · subst name
    left
    exact readonly (m := ⟨⟨"symbol",[],.string,.view⟩,[],.text a.ticker⟩) rfl rfl step
  exact .inr ((h.common hn hs ctx [] out next).mp step)

end Compatible
end FormalEVM.DSL.TokenSource
