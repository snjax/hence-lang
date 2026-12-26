import Hence.Core.Spec.Prove

/-!
Do the methods of a contract keep its invariants? A specification gives no result to a call that would break one, so a theorem
about its histories is silent about that call. Such a theorem counts only once this is shown. It follows from the source alone,
and the provers of the engine show it, one entry at a time. No bytecode takes part.
-/
namespace Hence.Core.Theory
open Lean Meta Elab Command

syntax share := atomic(num " of ") num

/-- `hence_keeps Pool.spec` tries the constructor and every method, `hence_keeps 2 of 8 Pool.spec` the second share of them.
    Each entry gives one line: `kept`, or the invariants that stay open, by their lines.
    `entries` says how many there are, so that nobody takes a part for the whole. -/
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
    for (entry,i) in (Prove.entries p).map (·.1) |>.zipIdx do
      unless i % all == mine - 1 do continue
      let start ← IO.monoMsNow
      let row ← try match ← Prove.keeps (`_kept ++ .mkSimple s!"{← ppExpr e} {i}") p i with
          | some (_,.ok h) =>
            let (_,native,solved) ← Tactic.Trust.shared h.getUsedConstants.toList (again := true)
            pure (("kept",Json.bool true) :: Tactic.Trust.json native solved)
          | some (_,.error os) => pure [("kept",Json.bool false),("open",.arr (os.map Prove.Open.json))]
          | none => pure [("why",Json.str "no such entry")]
        catch x => pure [("why",Json.str (← x.toMessageData.toString))]
      logInfoAt s m!"hence-kept {(Json.mkObj ([("contract",Json.str (toString (← ppExpr e))),("entry",Json.str entry),("entries",toJson (Prove.entries p).length),
        ("invariants",.arr (p.invariants.map (toJson ·.line)).toArray),("milliseconds",toJson ((← IO.monoMsNow)-start))] ++ row)).compress}"

end Hence.Core.Theory
