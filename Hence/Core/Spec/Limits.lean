import Hence.Core.Spec.Prove

/-! Limits of the tables of a specification, computed and proved without any bytecode. -/
namespace Hence.Core
open Lean Meta Elab Command

theorem Spec.Limited.nil {p : Spec} : p.Limited [] := .inl rfl
theorem Spec.Limited.of {p : Spec} {ls : List Spec.Limit} (free : p.assumes = [])
    (each : ∀ l ∈ ls, ∃ x : Spec.Tally, p.Counts x ∧ x.limit = some l) : p.Limited ls := .inr ⟨free,each⟩

namespace Prove
open Spec hiding Expr

deriving instance ToExpr for Limit

/-- `core_limits ls for p` defines `ls : List Spec.Limit` and proves `ls.proved : p.Limited ls`. What
    counts entries is found in the specification. A limit without a proof is left out. -/
elab "core_limits " name:ident " for " spec:ident : command =>
  liftTermElabM <| withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) do
    let full := (← getCurrNamespace) ++ name.getId
    let pE := .const (← realizeGlobalConstNoOverloadWithInfo spec) []
    let p ← unsafe evalExpr Core.Spec (.const ``Core.Spec []) pE
    let mut found : List (Tally × Limit × Expr) := []
    for (x,i) in p.tallies.zipIdx do
      let some l := x.limit | continue
      if found.any (·.2.1.table == l.table) then continue
      let start ← IO.monoMsNow
      let saved ← getEnv
      match ← count (full ++ .mkSimple s!"tally{i}") p pE x with
      | .ok proof =>
        found := found ++ [(x,l,proof)]
        trace[Hence.core] "{l.table} counts entries of {x.table}, {(← IO.monoMsNow) - start} ms"
      | .error os =>
        setEnv saved
        trace[Hence.core] "{l.table} may exceed the entries of {x.table}, {(← IO.monoMsNow) - start} ms{indentD (toMessageData (os.toList.map fun o => s!"{o.entry}: {o.text}"))}"
    let ls ← define full (toTypeExpr (List Limit)) (toExpr (found.map (·.2.1)))
    let type ← mkAppM ``Core.Spec.Limited #[pE,ls]
    if found.isEmpty then
      discard <| add (full ++ `proved) type (mkApp (.const ``Spec.Limited.nil []) pE)
      return
    let free ← mkEq (← mkAppM ``Core.Spec.assumes #[pE]) (← whnf (← mkAppM ``Core.Spec.assumes #[pE]))
    let goal ← mkFreshExprSyntheticOpaqueMVar type
    let [a,b] ← goal.mvarId!.applyConst ``Spec.Limited.of | throwError "Limited"
    a.assign (← mkEqRefl free.appArg!)
    let mut g := b
    for (x,_,proof) in found do
      let [one,rest] ← g.applyConst ``all_cons | throwError "limits"
      one.assign (← one.withContext do
        let .app ex q ← whnfR (← instantiateMVars (← one.getType)) | throwError "limits"
        let same := (q.beta #[toExpr x]).appArg!
        mkAppOptM ``Exists.intro #[none,q,toExpr x,← mkAppM ``And.intro #[proof,← mkEqRefl same.appArg!]])
      g := rest
    for _ in ← g.applyConst ``all_nil do throwError "limits"
    discard <| add (full ++ `proved) type goal

end Prove
end Hence.Core
