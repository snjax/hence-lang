import Hence.Core.Exec.Tactic

/-! Commands of a generated certificate. Everything computed here is only a
proposal: the resulting theorem mentions the approved source, the candidate
bytes and the layout, and nothing else has to be believed. -/
namespace Hence.Core.Verify
open Lean Meta Elab Command Term

initialize registerTraceClass `Hence.core

/-- Only paths whose label contains this text are tried. For debugging: a run
with a filter never ends in a certificate. -/
register_option hence.core.only : String := {defValue := "", descr := "restrict the paths"}

private unsafe def evalUnsafe (α : Type) (type value : Expr) : MetaM α := evalExpr α type value

@[implemented_by evalUnsafe]
private opaque evalAs (α : Type) (type value : Expr) : MetaM α

private def define (name : Name) (type value : Expr) : MetaM Expr := do
  addAndCompile (.defnDecl {
    name, levelParams := [], type, value, hints := .abbrev, safety := .safe})
  enableRealizationsForConst name
  return .const name []

def parses (source : String) (p : Core.Spec) : Bool :=
  match Spec.parse source with
  | .ok q => decide (q = p)
  | .error _ => false

theorem parses_ok {source : String} {p : Core.Spec} (h : parses source p = true) :
    Spec.parse source = .ok p := by
  unfold parses at h
  split at h
  · next e => rw [e,of_decide_eq_true h]
  · cases h

/-- `core_spec p := source` parses an approved source and states that it did. -/
elab "core_spec " name:ident " := " source:ident : command => do
  let full := (← getCurrNamespace) ++ name.getId
  liftTermElabM do
    let src ← realizeGlobalConstNoOverloadWithInfo source
    let text ← evalAs String (.const ``String []) (.const src [])
    match Spec.parse text with
    | .error e => throwErrorAt source "the specification does not parse: {e}"
    | .ok p => discard <| define full (.const ``Core.Spec []) (toExpr p)
  let parsed := mkIdent (name.getId ++ `parsed)
  elabCommand (← `(theorem $parsed : Spec.parse $source = .ok $name :=
    Verify.parses_ok (by native_decide)))

private def prove (name : Name) (type : Expr) (tac : TSyntax `term) : TermElabM Unit := do
  let value ← withSynthesize <| elabTermEnsuringType tac type
  let value ← instantiateMVars value
  if value.hasSyntheticSorry || value.hasSorry then throwError "open"
  if value.hasExprMVar then throwError "the proof of {name} has holes"
  addDecl (.thmDecl {name, levelParams := [], type, value})

/-- Proves a statement by one run of the prover. -/
private def solve (name : Name) (type : Expr) (run : MVarId → Tactic.TacticM Unit) : TermElabM Unit := do
  let goal ← mkFreshExprSyntheticOpaqueMVar type
  let rest ← Tactic.run goal.mvarId! do run (← Tactic.getMainGoal); Tactic.setGoals []
  unless rest.isEmpty do throwError "open"
  let value ← instantiateMVars goal
  if value.hasSyntheticSorry || value.hasSorry then throwError "open"
  if value.hasExprMVar then throwError "the proof of {name} has holes"
  addDecl (.thmDecl {name, levelParams := [], type, value})

private def kindName : Exec.Kind → String
  | .returned => "success"
  | .reverted => "revert"
  | .fault => "exception"

/-- `core_runtime c for p` proves `c : p.Runtime`. Every path that stays open is
reported with its method, program counter and assumptions. -/
elab "core_runtime " name:ident " for " pkg:ident : command => do
  let root := (← getCurrNamespace) ++ name.getId
  let fuel := 1000000
  liftTermElabM do
    let pkgName ← realizeGlobalConstNoOverloadWithInfo pkg
    let pkgE := Expr.const pkgName []
    let P ← evalAs Package (.const ``Package []) pkgE
    let id := fun (n : Name) => mkIdent (`_root_ ++ n)
    let events := root ++ `events
    let errors := root ++ `errors
    let specE ← mkAppM ``Package.spec #[pkgE]
    for (n,proj,lit) in [(events,``Spec.events,toExpr P.spec.events),
        (errors,``Spec.errors,toExpr P.spec.errors),
        (root ++ `tables,``Spec.tables,toExpr P.spec.tables),
        (root ++ `invariants,``Spec.invariants,toExpr P.spec.invariants)] do
      let type ← mkEq (← mkAppM proj #[specE]) lit
      let value ← mkEqRefl lit
      addDecl (.thmDecl {name := n, levelParams := [], type, value})
      let some ext ← getSimpExtension? `core_flow | throwError "core_flow"
      addSimpTheorem ext n true false .local 1000
    let mut open_ := 0
    let mut parts : Array Expr := #[]
    let mut proofs : Array (Array Name) := #[]
    for (w,i) in (Exec.ways P.spec).zipIdx do
      let ((label,wayE,flow) : String × Expr × Name) ← match w with
        | .brief => pure ("calldata without a selector",.const ``Exec.Way.brief [],Name.anonymous)
        | .unknown => pure ("unknown selector",.const ``Exec.Way.unknown [],Name.anonymous)
        | .method m =>
          let mn := root ++ (`method).appendIndexAfter i
          let mE ← define mn (.const ``Spec.Method []) (toExpr m)
          let fn := root ++ (`flow).appendIndexAfter i
          let hashT := Expr.const ``EVM.Hash []
          withLocalDecl `inst .instImplicit hashT fun inst =>
          withLocalDeclD `σ (.const ``Exec.Val []) fun σ =>
          withLocalDeclD `s (.const ``Spec.State []) fun s => do
            let frame ← mkAppM ``Exec.Val.frame #[σ]
            let base ← mkAppM ``Exec.Val.base #[σ]
            let lhs := mkAppN (.const ``Spec.Method.flow []) #[specE,toExpr false,mE,s,
              ← mkAppM ``ctx #[base,frame],mkApp2 (.const ``Exec.called []) mE σ]
            let rhs ← mkFreshExprMVar (Expr.const ``Spec.Flow [])
            let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq lhs rhs)
            let mnI := id mn
            let (left,_) ← Elab.runTactic goal.mvarId!
              (← `(tactic| (core_normal $mnI:ident; try exact rfl)))
            unless left.isEmpty do throwError "{m.name}: the specification has no normal form"
            let xs := #[inst,σ,s]
            let normal ← instantiateMVars rhs
            let type ← instantiateMVars (← mkForallFVars xs (← mkEq lhs normal))
            let value ← instantiateMVars (← mkLambdaFVars xs goal)
            addDecl (.thmDecl {name := fn, levelParams := [], type, value})
          pure (m.canonical,mkApp (.const ``Exec.Way.method []) mE,fn)
      match Exec.exec (Exec.Code.ofBytes P.runtime) fuel (w.route P.spec).start with
      | .error e =>
        open_ := open_+1
        logErrorAt name m!"{label}: the code cannot be followed, {e}"
      | .ok leaves =>
        let mut entries : Array Expr := #[]
        let mut names : Array Name := #[]
        for (l,j) in leaves.zipIdx do
          let at_ := s!"{label}, {kindName l.kind} at pc {l.state.pc}"
          unless l.state.need ≤ w.claim P do
            open_ := open_+1
            logErrorAt name m!"{at_}: needs {l.state.need} gas, but {w.claim P} is claimed"
          match l.lower P with
          | .error e =>
            open_ := open_+1
            logErrorAt name m!"{at_}: {e}"
          | .ok low =>
            let tag := fun (s : String) => root ++ Name.mkSimple s!"{s}_{i}_{j}"
            let lE ← define (tag "leaf") (.const ``Exec.Leaf []) (toExpr l)
            let LE ← define (tag "tables") (.const ``Exec.Lowered []) (toExpr low)
            entries := entries.push (← mkAppM ``Prod.mk #[lE,LE])
            let type := mkAppN (.const ``Exec.Condition []) #[pkgE,wayE,lE,LE]
            names := names.push (tag "path")
            unless ((hence.core.only.get (← getOptions)).isEmpty ||
                (at_.splitOn (hence.core.only.get (← getOptions))).length > 1) do
              open_ := open_+1
              continue
            let t0 ← IO.monoMsNow
            try match w with
              | .method m =>
                let k : Verify.Known := {
                  package := pkgE, spec := P.spec, leaf := tag "leaf", low := tag "tables",
                  method := root ++ (`method).appendIndexAfter i, flow, kind := l.kind, inputs := m.inputs}
                solve (tag "path") type (path k)
              | _ => solve (tag "path") type (idle (tag "leaf"))
            catch e =>
              open_ := open_+1
              logErrorAt name m!"{at_}: open condition{indentD e.toMessageData}"
            trace[Hence.core] "{at_}: {(← IO.monoMsNow) - t0} ms"
        parts := parts.push (← mkListLit (← mkAppM ``Prod #[.const ``Exec.Leaf [],.const ``Exec.Lowered []]) entries.toList)
        proofs := proofs.push names
    if open_ > 0 then throwErrorAt name "{open_} open conditions"
    let partsE ← define (root ++ `parts) (← mkAppM ``List #[.const ``Exec.Part []])
      (← mkListLit (.const ``Exec.Part []) parts.toList)
    discard <| pure partsE
    let done ← `(fun _ h => nomatch h)
    let each ← proofs.mapM fun ns => ns.foldrM (init := done) fun n rest =>
      `(List.forall_mem_cons.mpr ⟨$(id n),$rest⟩)
    let all ← each.foldrM (init := done) fun p rest => `(List.forall_mem_cons.mpr ⟨$p,$rest⟩)
    let checked ← elabType (← `(Package.check $(id pkgName) $(quote fuel) $(id (root ++ `parts)) = true))
    prove (root ++ `checked) checked (← `(by native_decide))
    prove root (mkApp (.const ``Package.Runtime []) pkgE)
      (← `(Package.check_sound $(id (root ++ `checked)) $all))

end Hence.Core.Verify
