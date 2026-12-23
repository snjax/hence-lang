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

unsafe def evalUnsafe (α : Type) (type value : Expr) : MetaM α := evalExpr α type value

@[implemented_by evalUnsafe]
opaque evalAs (α : Type) (type value : Expr) : MetaM α

/-- Adds a declaration that the kernel has accepted. By default Lean checks
declarations later and turns a rejected theorem into an axiom of the same
statement, which would leave a certificate that proves nothing. -/
def admit (decl : Declaration) (compile := false) : MetaM Unit := do
  let env ← getEnv
  try
    withOptions (Elab.async.set · false) <| if compile then addAndCompile decl else addDecl decl
  catch e => setEnv env; throw e

def theorem_ (name : Name) (type value : Expr) : MetaM Unit := do
  let type ← instantiateMVars type
  let value ← instantiateMVars value
  if type.hasMVar || value.hasMVar then throwError "the proof of {name} has holes"
  if value.hasSyntheticSorry || value.hasSorry then throwError "open"
  admit (.thmDecl {name, levelParams := [], type, value})

def define (name : Name) (type value : Expr) : MetaM Expr := do
  admit (compile := true) (.defnDecl {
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

def prove (name : Name) (type : Expr) (tac : TSyntax `term) : TermElabM Unit := do
  let value ← withSynthesize <| elabTermEnsuringType tac type
  theorem_ name type value

/-- Assumptions of a certificate: the logic, and evaluations by compiled code
that are part of the same certificate. -/
def audit (root : Name) : MetaM Unit := do
  let some (.thmInfo _) := (← getEnv).checked.get.find? root | throwError "{root} is not a theorem"
  for a in ← collectAxioms root do
    if [``propext,``Classical.choice,``Quot.sound].contains a then continue
    -- names like `x._native.native_decide.ax_1`, whose statement was evaluated
    if a.components.contains `_native && a.components.contains `native_decide then continue
    throwError "{root} assumes {a}"

/-- Proves a statement by one run of the prover. -/
def solve (name : Name) (type : Expr) (run : MVarId → Tactic.TacticM Unit) : TermElabM Unit := do
  let goal ← mkFreshExprSyntheticOpaqueMVar type
  let rest ← Tactic.run goal.mvarId! do run (← Tactic.getMainGoal); Tactic.setGoals []
  unless rest.isEmpty do throwError "open"
  theorem_ name type goal

def kindName : Exec.Kind → String
  | .returned => "success"
  | .reverted => "revert"
  | .fault => "exception"

/-- Open obligations are printed as JSON, for scripts/core.py. -/
register_option hence.core.json : Bool := {defValue := false, descr := "report open obligations as JSON"}

/-- Stop at the first open obligation. -/
register_option hence.core.first : Bool := {defValue := false, descr := "stop at the first open obligation"}

/-- One obligation that stays open. -/
structure Open where
  /-- The method, or `none` before one was selected. -/
  method : Option String := none
  /-- How the path ends. -/
  path : String := ""
  /-- The program counter where it ends, counted in the initcode if `first`. -/
  pc : Option Nat := none
  first : Bool := false
  /-- One of the reasons in untrusted/core_suite.py. -/
  reason : String
  goal : MessageData := ""
  /-- For `gas`: what the path needs. -/
  needs : Option Nat := none

def Open.json (o : Open) : MetaM Json := do
  let opt {α} [ToJson α] : Option α → Json := fun | some a => toJson a | none => .null
  return .mkObj [("method",opt o.method),("path",o.path),("pc",opt o.pc),("first",o.first),
    ("reason",o.reason),("goal",(← o.goal.toString)),("needs",opt o.needs)]

def complain (at_ : Syntax) (o : Open) : MetaM Unit := do
  if hence.core.json.get (← getOptions) then
    logErrorAt at_ m!"core-open {(← o.json).compress}"
  else
    let who := (o.method.map (s!"{·}, ")).getD ""
    let pc := (o.pc.map (s!" at pc {·}")).getD ""
    logErrorAt at_ m!"{who}{o.path}{pc}: {o.goal}"
  if hence.core.first.get (← getOptions) then throwErrorAt at_ "stopped at an open obligation"

/-- What a leaf leaves behind that no specification can express. -/
def unusual (l : Exec.Leaf) : Option String :=
  if !l.state.twrites.isEmpty then some "the call changes no transient storage" else
  if !l.plain then some "the call reaches no other contract" else none

/-- Unfolds the declarations and the invariants of a package in the simplifier. -/
def prepare (at_ : Syntax) (pkg : Name) (P : Package) : MetaM Unit := do
  unless Abi.static P.spec do
    complain at_ {reason := "unsupported", goal := "every type is static and no two methods share a selector"}
    throwErrorAt at_ "the interface is not supported"
  unless P.sane do
    complain at_ {reason := "layout", goal := "the storage layout keeps all entries apart"}
    throwErrorAt at_ "the layout is not sound"
  if P.spec.receive.isSome then
    complain at_ {reason := "unsupported", goal := "the contract accepts no plain transfer of ether"}
    throwErrorAt at_ "plain transfers are not supported"
  let specE ← mkAppM ``Package.spec #[.const pkg []]
  for (n,proj,lit) in [(`events,``Spec.events,toExpr P.spec.events),
      (`errors,``Spec.errors,toExpr P.spec.errors),
      (`tables,``Spec.tables,toExpr P.spec.tables),
      (`invariants,``Spec.invariants,toExpr P.spec.invariants)] do
    let n := pkg ++ n
    if (← getEnv).contains n then continue
    theorem_ n (← mkEq (← mkAppM proj #[specE]) lit) (← mkEqRefl lit)
    let some ext ← getSimpExtension? `core_flow | throwError "core_flow"
    addSimpTheorem ext n true false .local 1000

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
    let specE ← mkAppM ``Package.spec #[pkgE]
    prepare name pkgName P
    let mut open_ := 0
    let ways := (Exec.ways P.spec).zipIdx
    let mut parts : Array Expr := .replicate ways.length default
    let mut proofs : Array (Array Name) := .replicate ways.length #[]
    -- methods first, so that a faulty method is named even if other inputs reach it
    let (others,methods) := ways.partition fun (_,i) => i < 2
    for (w,i) in methods ++ others do
      let ((who,wayE,flow) : Open × Expr × Name) ← match w with
        | .brief => pure ({path := "calldata without a selector", reason := ""},.const ``Exec.Way.brief [],Name.anonymous)
        | .unknown => pure ({path := "unknown selector", reason := ""},.const ``Exec.Way.unknown [],Name.anonymous)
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
            theorem_ fn type value
          pure ({method := m.canonical, reason := ""},mkApp (.const ``Exec.Way.method []) mE,fn)
      match Exec.exec (Exec.Code.ofBytes P.runtime) fuel (w.route P.spec).start with
      | .error e =>
        open_ := open_+1
        complain name {who with reason := "unsupported", goal := m!"the code cannot be followed, {e}"}
      | .ok leaves =>
        let mut entries : Array Expr := #[]
        let mut names : Array Name := #[]
        for (l,j) in leaves.zipIdx do
          let who := {who with
            path := (if who.path.isEmpty then "" else who.path ++ ", ") ++ kindName l.kind, pc := l.state.pc}
          let at_ := s!"{who.method.getD ""} {who.path} at pc {l.state.pc}"
          unless l.state.need ≤ w.claim P do
            open_ := open_+1
            complain name {who with
              reason := "gas", goal := m!"needs {l.state.need} gas, but {w.claim P} is claimed", needs := l.state.need}
          if let some goal := unusual l then
            open_ := open_+1
            complain name {who with reason := "condition", goal}
          match l.lower P with
          | .error e =>
            open_ := open_+1
            complain name {who with reason := "layout", goal := e}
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
              complain name {who with reason := "condition", goal := e.toMessageData}
            trace[Hence.core] "{at_}: {(← IO.monoMsNow) - t0} ms"
        parts := parts.set! i (← mkListLit (← mkAppM ``Prod #[.const ``Exec.Leaf [],.const ``Exec.Lowered []]) entries.toList)
        proofs := proofs.set! i names
    if open_ > 0 then throwErrorAt name "{open_} open conditions"
    let partsE ← define (root ++ `parts) (← mkAppM ``List #[.const ``Exec.Part []])
      (← mkListLit (.const ``Exec.Part []) parts.toList)
    let done ← `(fun _ h => nomatch h)
    let each ← proofs.mapM fun ns => ns.foldrM (init := done) fun n rest =>
      `(List.forall_mem_cons.mpr ⟨$(id n),$rest⟩)
    let all ← each.foldrM (init := done) fun p rest => `(List.forall_mem_cons.mpr ⟨$p,$rest⟩)
    let checked ← mkEq (← mkAppM ``Package.check #[pkgE,mkNatLit fuel,partsE]) (.const ``Bool.true [])
    prove (root ++ `checked) checked (← `(by native_decide))
    prove root (mkApp (.const ``Package.Runtime []) pkgE)
      (← `(Package.check_sound $(id (root ++ `checked)) $all))
    audit root

/-- `core_audit c` fails when `c` rests on anything that was not proved. -/
elab "core_audit " name:ident : command => liftTermElabM do
  audit (← realizeGlobalConstNoOverloadWithInfo name)

end Hence.Core.Verify
