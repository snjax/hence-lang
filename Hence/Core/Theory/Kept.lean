import Hence.Core.Spec.Prove
import Hence.Core.Theory.Settle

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
    -- The theorem is about `s` and its proof about the value of `s`. If `s` is a text that is still to be parsed, the kernel runs the
    -- parser to compare them. That took more than 8 GB for a small pool.
    unless ((← unfoldDefinition? e).getD e).isAppOf ``Core.Spec.mk do
      throwErrorAt s "this specification is not written out. Take the one that `hence_import` makes, as in `Pool.spec`"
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
      let row ← if Spec.still p i then do
          -- Most methods of a contract only read. The kernel looks at the text of the method, and no invariant is opened.
          let test ← mkEq (← mkAppM ``Spec.still #[e,toExpr i]) (mkConst ``Bool.true)
          let h ← mkAppM ``Spec.kept_still #[← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) test]
          discard <| Prove.add (root e ++ .mkSimple s!"kept_{i}") (← mkAppM ``Spec.KeptAt #[e,toExpr i]) h
          pure (("kept",Json.bool true) :: Tactic.Trust.json [] [])
        else try match ← withOptions (fun o => Prove.hence.property.effort.set o (max 6000000 (Prove.hence.property.effort.get o))) <| Prove.keeps (`_kept ++ .mkSimple s!"{← ppExpr e} {i}") p i with
          | some (_,.ok h) =>
            discard <| Prove.add (root e ++ .mkSimple s!"kept_{i}") (← mkAppM ``Spec.KeptAt #[e,toExpr i]) h
            let (_,native,solved) ← Tactic.Trust.shared h.getUsedConstants.toList (again := true)
            pure (("kept",Json.bool true) :: Tactic.Trust.json native solved)
          | some (_,.error os) => pure [("kept",Json.bool false),("open",.arr (os.map Prove.Open.json))]
          | none => pure [("why",Json.str "no such entry")]
        catch x => pure [("why",Json.str (← x.toMessageData.toString))]
      logInfoAt s m!"hence-kept {(Json.mkObj ([("contract",Json.str (toString (← ppExpr e))),("entry",Json.str entry),("entries",toJson (Spec.allEntries p).length),
        ("invariants",.arr (p.invariants.map (toJson ·.line)).toArray),("milliseconds",toJson ((← IO.monoMsNow)-start))] ++ row)).compress}"

/-- What the histories of a source do not show: other code after an upgrade, with the method that allows it, and a beginning with what the
    version before has stored. -/
def versionOf (name source : String) : Json := match Spec.versionNamed name source with
  | .error _ => .null
  | .ok v => .mkObj [("replaced",(v.upgradeable.map fun x => Json.mkObj [("method",x.method),("line",x.line)]).getD .null),
      ("from",toJson (v.upgrade.map (·.old.name)))]

/-- `hence_sure Pool.spec` joins the theorems of `hence_keeps`, from this file or from the files that it imports, to `Pool.sure`: no
    call that the requires allow is left out of the histories. Otherwise it says which entries miss a proof, and where the source has a
    place that these theorems do not speak about. Where two updates may meet in one entry of a table, it tries to show from the requires
    that they do not. For that the source has to come from `hence_import`. -/
elab "hence_sure " s:term : command => do
  let (e,p) ← liftTermElabM do
    let e ← instantiateMVars (← Term.elabTermEnsuringType s (some (mkConst ``Core.Spec)))
    return (e,← unsafe Meta.evalExpr Core.Spec (mkConst ``Core.Spec) e)
  let entries := (Spec.allEntries p).map (·.1)
  let kept := fun (i : Nat) => root e ++ .mkSimple s!"kept_{i}"
  let env ← getEnv
  let missing := entries.zipIdx.filter fun (_,i) => !env.contains (kept i)
  let open_ := [("missing",toJson (missing.map (·.1))),
    -- `free` marks an entry whose `?` can have any value as long as the invariants do not say more. Without them nothing against it counts.
    ("unclear",.arr ((Spec.unclear p).map fun (x,why) =>
      let m := (Spec.allEntries p).lookup x |>.map (·.2)
      .mkObj [("entry",.str x),("why",.str why),("line",toJson (m.bind (·.unclearAt))),("free",.bool (m.any (!·.body.known)))]).toArray),
    ("even",.bool (Spec.even p))]
  let name := root e ++ `sure
  let row ← if !missing.isEmpty || !Spec.known p || !Spec.even p then pure (("sure",Json.bool false) :: open_)
    else try
      if Spec.clear p then liftTermElabM <| withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) do
        let P ← withLocalDeclD `i (mkConst ``Nat) fun i => do mkLambdaFVars #[i] (← mkAppM ``Spec.KeptAt #[e,i])
        let mut all ← mkAppOptM ``Spec.kept_none #[P]
        for (_,i) in entries.zipIdx do
          all ← mkAppOptM ``Spec.kept_more #[P,toExpr i,all,mkConst (kept i)]
        let test ← mkAppM ``and #[← mkAppM ``Spec.clear #[e],← mkAppM ``Spec.even #[e]]
        let h ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) (← mkEq test (mkConst ``Bool.true))
        let proof := mkApp2 (mkConst ``Spec.sure_at) e h
        let .forallE _ t _ _ ← whnf (← inferType proof) | throwError "sure_at"
        let proof := mkApp proof (← mkExpectedTypeHint all t)
        addDecl <| .thmDecl {name, levelParams := [], type := ← mkAppM ``Spec.Sure #[e], value := ← instantiateMVars proof}
      else
        unless e.isConstOf (root e ++ `spec) do throwError "two updates may meet in one entry, and this source is not from hence_import"
        unless (← getEnv).contains (root e ++ `Duties) do
          let here ← get
          elabCommand (← `(command| hence_duties $(mkIdent (`_root_ ++ root e))))
          if (← get).messages.hasErrors && !here.messages.hasErrors then set here; throwError "the duties of this source cannot be written down"
        liftTermElabM <| withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) do
          discard <| Theory.sure name p e ((entries.zipIdx.map fun (_,i) => mkConst (kept i)).toArray) (root e)
      pure [("sure",Json.bool true),("theorem",Json.str (toString name))]
    catch x => pure ([("sure",Json.bool false),("why",Json.str (← x.toMessageData.toString))] ++ open_)
  logInfoAt s m!"hence-sure {(Json.mkObj (("contract",Json.str (← liftTermElabM do return toString (← ppExpr e))) :: row)).compress}"

end Hence.Core.Theory
