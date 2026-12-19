import Lean.Elab.Tactic.ElabTerm

/-! Trusted arithmetic queries. This opt-in tactic adds an individually named
axiom per successful query. It never reconstructs an SMT proof in Lean. The
trust boundary includes this translator, the worker and the selected solver. -/
namespace Hence.Automation.Solver
open Lean Meta Elab Tactic

private abbrev Vars := ExprMap Nat
private abbrev Query := OptionT (StateT Vars MetaM)

/-- Unknown Nat subterms are independent nonnegative symbols. Identical terms
share a symbol. No constraints on opaque operations are assumed. -/
private def atom (e : Expr) : Query String := do
  let vars ← get
  if let some i := vars.get? e then return s!"v{i}"
  set (vars.insert e vars.size)
  return s!"v{vars.size}"

private def canonical (e : Expr) : Expr :=
  let e := e.consumeMData.headBeta
  if e.isLet then e.letBody!.instantiate1 e.letValue! else e

private def same (actual expected : Expr) : Query Bool := do
  if actual.hasMVar || expected.hasMVar then return false
  return ← withReducibleAndInstances <| isDefEqGuarded actual expected

private def literal? (e : Expr) : Query (Option Nat) := do
  if let some n := e.rawNatLit? then return some n
  if e.isConstOf ``Nat.zero then return some 0
  if e.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := e.appFn!.appArg!.rawNatLit? then
      if ← same e (mkRawNatLit n) then return some n
  return none

private def op? (e : Expr) : Option (Expr × Expr × Expr) := do
  let .app (.app op x) y := e | none
  return (op,x,y)

/-- Check the operator, including all typeclass arguments, before translating
the operands. A locally redefined instance must never inherit Nat semantics. -/
private def standard (op : Expr) (names : List Name) : Query Bool := do
  for n in names do
    if ← same op (mkConst n) then return true
  return false

private def bounded (s : String) : Query String := do
  guard (s.utf8ByteSize < 120000)
  return s

private partial def number (term : Expr) : Query String := do
  let e := canonical term
  guard (← same (← instantiateMVars (← inferType e)) (mkConst ``Nat))
  if let some n ← literal? e then return toString n
  if e.isAppOfArity ``Nat.succ 1 then return s!"(+ {← number e.appArg!} 1)"
  let some (op,x,y) := op? e | return ← atom e
  let tag := op.getAppFn.constName?.getD Name.anonymous
  let candidate := match tag with
    | ``HAdd.hAdd | ``Add.add | ``Nat.add => some ``Nat.add
    | ``HSub.hSub | ``Sub.sub | ``Nat.sub => some ``Nat.sub
    | ``HMul.hMul | ``Mul.mul | ``Nat.mul => some ``Nat.mul
    | ``HDiv.hDiv | ``Div.div | ``Nat.div => some ``Nat.div
    | ``HMod.hMod | ``Mod.mod | ``Nat.mod => some ``Nat.mod
    | ``HPow.hPow | ``Pow.pow | ``Nat.pow => some ``Nat.pow
    | ``Max.max | ``Nat.max => some ``Nat.max
    | ``Min.min | ``Nat.min => some ``Nat.min
    | _ => none
  let some name := candidate | return ← atom e
  unless ← same op (mkConst name) do return ← atom e
  if name == ``Nat.pow then
    let some base ← literal? (canonical x) | return ← atom e
    let some exp ← literal? (canonical y) | return ← atom e
    if exp > 8192 || (base.log2 + 1) * exp > 16384 then return ← atom e
    return toString (base ^ exp)
  let a ← number x
  let b ← number y
  match name with
  | ``Nat.add => bounded s!"(+ {a} {b})"
  | ``Nat.sub => bounded s!"(ite (>= {a} {b}) (- {a} {b}) 0)"
  | ``Nat.mul => bounded s!"(* {a} {b})"
  | ``Nat.div => bounded s!"(ite (= {b} 0) 0 (div {a} {b}))"
  | ``Nat.mod => bounded s!"(ite (= {b} 0) {a} (mod {a} {b}))"
  | ``Nat.min => bounded s!"(ite (<= {a} {b}) {a} {b})"
  | ``Nat.max => bounded s!"(ite (>= {a} {b}) {a} {b})"
  | _ => failure

private def reverseOp (name : Name) : Expr :=
  let nat := mkConst ``Nat
  mkLambda `x .default nat (mkLambda `y .default nat
    (mkApp2 (mkConst name) (mkBVar 0) (mkBVar 1)))

private def notEqualTo (ty eq : Name) : Expr :=
  let t := mkConst ty
  mkLambda `x .default t (mkLambda `y .default t
    (mkApp (mkConst ``Bool.not) (mkApp2 (mkConst eq) (mkBVar 1) (mkBVar 0))))

private partial def boolean (term : Expr) : Query String := do
  let e := canonical term
  if e.isConstOf ``True || e.isConstOf ``Bool.true then return "true"
  if e.isConstOf ``False || e.isConstOf ``Bool.false then return "false"
  if e.isAppOfArity ``Not 1 || e.isAppOfArity ``Bool.not 1 then
    return s!"(not {← boolean e.appArg!})"
  if e.isAppOfArity ``Decidable.decide 2 then return ← boolean e.appFn!.appArg!
  if let .forallE _ p q _ := e then
    guard (!q.hasLooseBVars && (← isProp p))
    return ← bounded s!"(=> {← boolean p} {← boolean q})"
  let some (op,x,y) := op? e | failure
  if op.isConstOf ``And || op.isConstOf ``Bool.and then
    return ← bounded s!"(and {← boolean x} {← boolean y})"
  if op.isConstOf ``Or || op.isConstOf ``Bool.or then
    return ← bounded s!"(or {← boolean x} {← boolean y})"
  if op.isConstOf ``Iff then return ← bounded s!"(= {← boolean x} {← boolean y})"
  if op.isAppOfArity ``BEq.beq 2 || op.isConstOf ``Bool.beq then
    if ← same op (mkConst ``Bool.beq) then
      return ← bounded s!"(= {← boolean x} {← boolean y})"
  if op.isAppOfArity ``bne 2 then
    let ne ← whnf op
    if ← same ne (notEqualTo ``Bool ``Bool.beq) then
      return ← bounded s!"(distinct {← boolean x} {← boolean y})"
    guard (← same ne (notEqualTo ``Nat ``Nat.beq))
    return ← bounded s!"(distinct {← number x} {← number y})"
  if op.isAppOfArity ``Eq 1 || op.isAppOfArity ``Ne 1 then
    let ty := op.appArg!
    let cmp := if op.isAppOfArity ``Eq 1 then "=" else "distinct"
    if ← same ty (mkConst ``Nat) then
      return ← bounded s!"({cmp} {← number x} {← number y})"
    guard ((← same ty (mkConst ``Bool)) || (← same ty (mkSort .zero)))
    return ← bounded s!"({cmp} {← boolean x} {← boolean y})"
  let cmp ← match op.getAppFn.constName?.getD Name.anonymous with
    | ``LT.lt | ``Nat.lt | ``Nat.blt =>
      guard (← standard op [``Nat.lt, ``Nat.blt]); pure "<"
    | ``LE.le | ``Nat.le | ``Nat.ble =>
      guard (← standard op [``Nat.le, ``Nat.ble]); pure "<="
    | ``GT.gt => guard (← same op (reverseOp ``Nat.lt)); pure ">"
    | ``GE.ge => guard (← same op (reverseOp ``Nat.le)); pure ">="
    | ``BEq.beq | ``Nat.beq => guard (← same op (mkConst ``Nat.beq)); pure "="
    | _ => failure
  bounded s!"({cmp} {← number x} {← number y})"

private def encode (target : Expr) : MetaM (String × Array Expr) := do
  let (some goal, vars) ← (boolean target).run.run {} | throwError "unsupported arithmetic goal"
  let mut vars := vars
  let mut facts := #[]
  let mut used := collectFVars {} target
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let fact ← instantiateMVars d.type
    if fact.hasMVar || !(← isProp fact) then continue
    -- Dropping a hypothesis weakens the assumptions. In particular, never
    -- retain just the recognized side of a disjunction or negation.
    let (some term, next) ← (boolean fact).run.run vars | continue
    vars := next
    facts := facts.push s!"(assert {term})"
    used := collectFVars used d.toExpr
  let deps ← used.addDependencies
  let ctx ← getLCtx
  let ids := ctx.getFVarIds.filter deps.fvarSet.contains
  if ids.any (fun id => (ctx.get! id).isAuxDecl) then
    throwError "arithmetic query depends on an auxiliary declaration"
  -- Share named local definitions instead of expanding the same RHS at
  -- every use. The universal closure below retains the defining lets.
  for id in ids do
    let some value ← id.getValue? | continue
    let value ← instantiateMVars value
    if value.hasMVar then continue
    let type ← instantiateMVars (← id.getType)
    if !type.isConstOf ``Nat then continue
    let eq := mkApp3 (mkConst ``Eq [.succ .zero]) type (mkFVar id) value
    let (some term, next) ← (boolean eq).run.run vars | continue
    vars := next
    facts := facts.push s!"(assert {term})"
  let declarations := (List.range vars.size).map fun i =>
    s!"(declare-const v{i} Int)\n(assert (>= v{i} 0))"
  let query := String.intercalate "\n" (declarations ++ facts.toList ++ [s!"(assert (not {goal}))"])
  return (query, ids.map mkFVar)

private def prove (solver : String) : TacticM Unit := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  unless !target.hasMVar && (← isProp target) do throwError "expected a proposition without metavariables"
  let (query, vars) ← encode target
  if query.utf8ByteSize ≥ 120000 then throwError "arithmetic query too large"
  let cmd := (← IO.getEnv "HENCE_SOLVER_PYTHON").getD "python3"
  let output ← IO.Process.output { cmd, args := #["scripts/solver_query.py", solver, query] }
  unless output.exitCode == 0 && output.stdout.trimAscii == "unsat" do
    throwError "{solver} did not establish unsat (exit {output.exitCode}): {output.stdout} {output.stderr}"
  -- Universal closure keeps proof hypotheses even when the goal doesn't
  -- mention them syntactically. Local definitions remain let expressions,
  -- while a 'have' is a binder: its hidden proof may use cleared locals.
  let ctx ← getLCtx
  let ty ← instantiateMVars (← mkForallFVars vars target false false true)
  if ty.hasFVar || ty.hasMVar || ty.hasLooseBVars then
    throwError "arithmetic proof depends on unresolved variables"
  let params := (collectLevelParams {} ty).params.toList
  let name ← mkAuxDeclName (Name.mkSimple ("_hence_" ++ solver))
  addDecl <| .axiomDecl { name, type := ty, levelParams := params, isUnsafe := false }
  let args := vars.filter fun x => !((ctx.get! x.fvarId!).isLet)
  let proof := mkAppN (mkConst name (params.map mkLevelParam)) args
  closeMainGoal (Name.mkSimple ("hence_" ++ solver)) proof
  let entry := Json.mkObj [("name",toJson name.toString),("solver",toJson solver),("query",toJson query)]
  logInfo m!"HENCE_QUERY {entry.compress}"

elab "hence_z3" : tactic => prove "z3"
elab "hence_cvc5" : tactic => prove "cvc5"

end Hence.Automation.Solver
