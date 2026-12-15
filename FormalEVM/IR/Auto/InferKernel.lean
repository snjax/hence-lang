import FormalEVM.IR.Auto.InferUpdates

/-! Recover a shared partial function from a view and its uses in updates.
Only the arguments and the surrounding control flow are inferred here.
The independent bytecode checker still needs a certificate for the callee. -/
namespace FormalEVM.IR.Auto.Shared
open DSL.Fixed Lean Meta Elab Inference Update

structure Branch where
  condition : Test
  yes : List Test
  no : List Test
  deriving Repr, ToExpr

structure Use where
  before : List Test
  branch : Option Branch
  post : Plan
  deriving Repr

structure Group where
  view : Header
  operands : List Source
  uses : List Use
  deriving Repr

def invocation (fn : Name) (e : Expr) : MetaM (Option (Array Expr)) := do
  let mut e := e
  for _ in [:16] do
    e := (← zetaReduce e.headBeta).headBeta.consumeMData
    if e.isAppOf fn then return some e.getAppArgs
    if e.isAppOf ``DSL.Checked.add || e.isAppOf ``DSL.Checked.sub ||
       e.isAppOf ``DSL.Checked.mul || e.isAppOf ``DSL.Checked.div then return none
    let some defn ← unfoldDefinition? e | return none
    e := defn
  return none

def operands (ctx : Expr) (slots : Array Expr) (fn : Name) (call : Expr) :
    MetaM (Array Source) := do
  let call := call.consumeMData
  unless call.isAppOf ``liftM do throwError "expected a lifted partial function, got {call}"
  let some xs ← invocation fn call.appArg! | throwError "expected {fn}, got {call}"
  sources ctx #[] slots #[] xs

private def read (state ctx d : Expr) (slots : Array Expr) (fn : Name) :
    MetaM (Array Source) := do
  let d := d.consumeMData
  unless d.isAppOfArity ``query 5 && (← elements d.appFn!.appFn!.appArg!).isEmpty &&
         (← whnf d.appFn!.appArg!).isConstOf ``Atom.uint do
    throwError "expected an argument-free uint256 query"
  let body := (← zetaReduce (mkApp2 d.appArg! state ctx).headBeta).headBeta.consumeMData
  if body.isAppOf ``Bind.bind then
    withLocalDeclD `result (mkConst ``Nat) fun x => do
      unless ← isDefEq (mkApp body.appArg! x) (← mkAppM ``Flow.done #[x]) do
        throwError "query must return the shared result unchanged"
    return ← operands ctx slots fn body.appFn!.appArg!
  operands ctx slots fn body

private def write (state ctx encode d : Expr) (slots : Array Expr)
    (fn : Name) (expected : Array Source) : MetaM Expr := do
  let d := d.consumeMData
  unless d.isAppOfArity ``action 4 do throwError "expected a Fixed action"
  let fields ← elements d.appFn!.appArg!
  for field in fields do
    unless ← isDefEq field (← mkAppM ``Field.scalar #[mkConst ``Atom.uint]) do
      throwError "only uint256 arguments supported"
  withLocalDeclsD (fields.map fun _ => (`arg,fun _ => pure (mkConst ``Nat))) fun args => do
    let term := mkAppN d.appArg! (#[state,ctx] ++ args)
    withTemps ctx args slots #[] term (stop := fun e => do return (← invocation fn e).isSome)
      fun _ tests body => do
        unless body.isAppOf ``Bind.bind do throwError "action must bind {fn}, got {body}"
        unless (← operands ctx slots fn body.appFn!.appArg!) == expected do
          throwError "different operands for {fn}"
        -- The prefix's arithmetic temporaries are dead at this boundary.
        withLocalDeclD `result (mkConst ``Nat) fun x => do
          withTemps ctx args slots #[x] (mkApp body.appArg! x) fun temps guards tail => do
            let mut branch := none
            let mut post := tail
            if tail.isAppOf ``ite then
              let [cond] ← comparisons ctx args slots temps tail.getAppArgs[1]! |
                throwError "expected one comparison in conditional"
              -- Lean distributes the rest of the do-block into both arms.
              -- Rejoin only at identical results independent of local temps.
              let split := fun t => withTemps ctx args slots temps t fun vs ts result => do
                for v in vs.extract temps.size vs.size do
                  if result.containsFVar v.fvarId! then throwError "branch result depends on local arithmetic"
                return (ts.toList, result)
              let (yes, a) ← split tail.appFn!.appArg!
              let (no, b) ← split tail.appArg!
              unless ← isDefEq a b do throwError "different branch results"
              branch := some (Branch.mk cond yes no)
              post := a
            let p ← lowerContinuation ctx encode d post args slots temps
            let effects ← mkAppM ``Plan.mk #[
              ← mkAppM ``Plan.header #[p], toExpr guards.toList,
              ← mkAppM ``Plan.writes #[p], ← mkAppM ``Plan.logs #[p]]
            unless (← elements (← mkAppM ``Plan.tests #[p])).isEmpty do
              throwError "unexpected tests after branch"
            mkAppM ``Use.mk #[toExpr tests.toList, toExpr branch, effects]

/-- Keep the source positions attached to the exact plans that passed
`read` and `write`. Indexed replay uses the original endpoint table. -/
structure Rows where
  queryIndex : Nat
  header : Header
  operands : List Source
  actions : List (Nat × Use)

def Rows.queries (rows : Rows) : List Nat := [rows.queryIndex]

private def Rows.select (rows : Rows) (branched : Bool) :=
  rows.actions.filter fun (_, u) => u.branch.isSome == branched

def Rows.branching (rows : Rows) : List Nat := (rows.select true).map Prod.fst

def Rows.straight (rows : Rows) : List Nat := (rows.select false).map Prod.fst

/-- Emit the view first and branch users before straight-line users,
preserving declaration order within each action class. -/
def Rows.plan (rows : Rows) : Group :=
  ⟨rows.header, rows.operands, (rows.select true ++ rows.select false).map Prod.snd⟩

/-- Discover a single shared query and its compatible actions. Probe both
kinds with the strict compiler. A rejected candidate remains available to
other compilers and is still required by the coverage check. -/
elab "infer_kernel_rows " ds:term " using " enc:term " with_fn " f:ident : term => do
  let fn ← realizeGlobalConstNoOverloadWithInfo f
  withSelection ds enc none fun state ctx encode slots methods => do
    let mut view := none
    for d in methods, i in [:methods.size] do
      unless d.consumeMData.isAppOfArity ``query 5 do continue
      let some xs ← observing? (read state ctx d slots fn) | continue
      if view.isSome then throwError "ambiguous shared query for {fn}"
      view := some (i, d, xs)
    let some (index, d, xs) := view | throwError "missing shared query for {fn}"
    let mut actions := #[]
    for a in methods, i in [:methods.size] do
      unless a.consumeMData.isAppOfArity ``action 4 do continue
      let some u ← observing? (write state ctx encode a slots fn xs) | continue
      actions := actions.push (← mkAppM ``Prod.mk #[mkNatLit i,u])
    let pair ← mkAppM ``Prod #[mkConst ``Nat, mkConst ``Use]
    mkAppM ``Rows.mk #[mkNatLit index, ← mkAppM ``Endpoint.header #[d], toExpr xs.toList,
      ← mkListLit pair actions.toList]

private def inferGroup (ds enc : Term) (ks : Option Term) (f : Ident) : Term.TermElabM Expr := do
  let fn ← realizeGlobalConstNoOverloadWithInfo f
  withSelection ds enc ks fun state ctx encode slots methods => do
    let some d := methods[0]? | throwError "missing shared query"
    let xs ← read state ctx d slots fn
    let uses ← (methods.extract 1 methods.size).mapM fun a => write state ctx encode a slots fn xs
    mkAppM ``Group.mk #[← mkAppM ``Endpoint.header #[d], toExpr xs.toList,
      ← mkListLit (mkConst ``Use) uses.toList]

elab "infer_kernel " ds:term " selecting " ks:term " using " enc:term " with_fn " f:ident : term =>
  inferGroup ds enc (some ks) f

elab "infer_kernel " ds:term " using " enc:term " with_fn " f:ident : term =>
  inferGroup ds enc none f

end FormalEVM.IR.Auto.Shared
