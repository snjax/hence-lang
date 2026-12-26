import Hence.Core.Spec.Prove
import Hence.Core.Theory.Clear

/-!
Do the methods of a contract keep its invariants? A specification gives no result to a call that would break one, so a theorem
about its histories is silent about that call. Such a theorem counts only once this is shown. It follows from the source alone,
and the provers of the engine show it, one entry at a time. No bytecode takes part.
-/
namespace Hence.Core.Theory
open Lean Meta Elab Command

/-- `Pool` for `Pool.spec`. -/
private def root (e : Lean.Expr) : Name := (e.getAppFn.constName?.map (·.getPrefix)).getD `_kept

syntax share := atomic(num " of ") num

/-- `hence_keeps Pool.spec` tries the constructor and every method, `hence_keeps 2 of 8 Pool.spec` the second share of them.
    Each entry gives one line: `kept`, or the invariants that stay open, by their lines.
    `entries` says how many there are, so that nobody takes a part for the whole. What is kept becomes a theorem `Pool.kept_3`. -/
elab "hence_keeps " part:(share)? s:term : command =>
  liftTermElabM <| withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) do
    let e ← instantiateMVars (← Term.elabTermEnsuringType s (some (mkConst ``Core.Spec)))
    let p ← unsafe Meta.evalExpr Core.Spec (mkConst ``Core.Spec) e
    let (mine,all) ← match part with
      | some x => match x with
        | `(share| $a of $b) => pure (a.getNat,b.getNat)
        | _ => throwUnsupportedSyntax
      | none => pure (1,1)
    unless 0 < mine && mine ≤ all do throwErrorAt s "there is no share {mine} of {all}"
    for (entry,i) in (Spec.allEntries p).map (·.1) |>.zipIdx do
      unless i % all == mine - 1 do continue
      let start ← IO.monoMsNow
      -- The largest methods of a real pool need more than the usual effort, and here nobody waits for a single one.
      let row ← try match ← withOptions (fun o => Prove.hence.property.effort.set o (max 6000000 (Prove.hence.property.effort.get o))) <| Prove.keeps (`_kept ++ .mkSimple s!"{← ppExpr e} {i}") p i with
          | some (_,.ok h) =>
            discard <| Prove.add (root e ++ .mkSimple s!"kept_{i}") (← mkAppM ``Spec.KeptAt #[e,toExpr i]) h
            let (_,native,solved) ← Tactic.Trust.shared h.getUsedConstants.toList (again := true)
            pure (("kept",Json.bool true) :: Tactic.Trust.json native solved)
          | some (_,.error os) => pure [("kept",Json.bool false),("open",.arr (os.map Prove.Open.json))]
          | none => pure [("why",Json.str "no such entry")]
        catch x => pure [("why",Json.str (← x.toMessageData.toString))]
      logInfoAt s m!"hence-kept {(Json.mkObj ([("contract",Json.str (toString (← ppExpr e))),("entry",Json.str entry),("entries",toJson (Spec.allEntries p).length),
        ("invariants",.arr (p.invariants.map (toJson ·.line)).toArray),("milliseconds",toJson ((← IO.monoMsNow)-start))] ++ row)).compress}"

/-- `hence_sure Pool.spec` joins the theorems of `hence_keeps`, from this file or from the files that it imports, to `Pool.sure`: no
    call that the requires allow is left out of the histories. Otherwise it says which entries miss a proof, and where the source has a
    place that these theorems do not speak about. -/
elab "hence_sure " s:term : command =>
  liftTermElabM <| withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) do
    let e ← instantiateMVars (← Term.elabTermEnsuringType s (some (mkConst ``Core.Spec)))
    let p ← unsafe Meta.evalExpr Core.Spec (mkConst ``Core.Spec) e
    let entries := (Spec.allEntries p).map (·.1)
    let env ← getEnv
    let kept := fun (i : Nat) => root e ++ .mkSimple s!"kept_{i}"
    let missing := entries.zipIdx.filter fun (_,i) => !env.contains (kept i)
    let row ← if !missing.isEmpty || !Spec.clear p || !Spec.even p then
        pure [("sure",Json.bool false),("missing",toJson (missing.map (·.1))),
          ("unclear",.arr ((Spec.unclear p).map fun (x,why) => .mkObj [("entry",.str x),("why",.str why)]).toArray),("even",.bool (Spec.even p))]
      else try
        let P ← withLocalDeclD `i (mkConst ``Nat) fun i => do mkLambdaFVars #[i] (← mkAppM ``Spec.KeptAt #[e,i])
        let mut all ← mkAppOptM ``Spec.kept_none #[P]
        for (_,i) in entries.zipIdx do
          all ← mkAppOptM ``Spec.kept_more #[P,toExpr i,all,mkConst (kept i)]
        let test ← mkAppM ``and #[← mkAppM ``Spec.clear #[e],← mkAppM ``Spec.even #[e]]
        let h ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) (← mkEq test (mkConst ``Bool.true))
        let proof := mkApp2 (mkConst ``Spec.sure_at) e h
        let .forallE _ t _ _ ← whnf (← inferType proof) | throwError "sure_at"
        let proof := mkApp proof (← mkExpectedTypeHint all t)
        let name := root e ++ `sure
        addDecl <| .thmDecl {name, levelParams := [], type := ← mkAppM ``Spec.Sure #[e], value := ← instantiateMVars proof}
        pure [("sure",Json.bool true),("theorem",Json.str (toString name))]
      catch x => pure [("sure",Json.bool false),("why",Json.str (← x.toMessageData.toString))]
    logInfoAt s m!"hence-sure {(Json.mkObj (("contract",Json.str (toString (← ppExpr e))) :: row)).compress}"

end Hence.Core.Theory
