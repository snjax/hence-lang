import Hence.Core.Exec.Verify

/-! Conditions of a function that several methods call. They are proved for any arguments, so nothing
names the tables behind the storage that the function reads. -/
open Lean Meta Elab Hence.Core Hence.Core.Exec

/-- The function has loaded two slots and has seen that the first value is smaller than the second. At
the place where its paths meet it owes that the words `a` and `b` are in this order. -/
def compared (a b : W) : Leaf :=
  ⟨{path := [.test (.bin .lt (.var 1) (.var 2)) true,.name 2 (.sel 0 (.lit 1)),.name 1 (.sel 0 (.lit 0))], vars := 3},.fault,[],
    some (.start {pc := 0, vars := [], args := [], law := .rel .lt (.arg 0) (.arg 1), rank := .num (.lit 0), bound := 0, price := 0}
      [a,b])⟩

/-- `owes n : l` proves for any arguments what the path `l` owes, as a certificate does it. -/
elab "owes " name:ident " : " leaf:term : command => Command.liftTermElabM do
  let .ok spec := Spec.parse "contract Any {}" | throwError "no contract"
  let l ← Term.withSynthesize <| Term.elabTermEnsuringType leaf (some (.const ``Leaf []))
  let l ← Verify.define (name.getId ++ `leaf) (.const ``Leaf []) (toExpr (← Verify.evalAs Leaf (.const ``Leaf []) l))
  let type := Expr.app (.const ``Leaf.Always []) l
  let goal ← mkFreshExprSyntheticOpaqueMVar type
  let rest ← Tactic.run goal.mvarId! <| do
    try Verify.always {
      package := .const ``Bool.true [], spec, leaf := name.getId ++ `leaf, low := .anonymous, method := .anonymous
      flow := .anonymous, kind := .fault, inputs := []} (← Tactic.getMainGoal)
    catch _ => throwError "open"
    Tactic.setGoals []
  unless rest.isEmpty do throwError "open"
  Verify.theorem_ name.getId type goal

-- the tests and the statement speak about the same places of the storage
owes same : compared (.sel 0 (.lit 0)) (.sel 0 (.lit 1))
owes mixed : compared (.sel 0 (.lit 0)) (.var 2)

/-- error: open -/
#guard_msgs in owes swapped : compared (.sel 0 (.lit 1)) (.sel 0 (.lit 0))
-- another slot
/-- error: open -/
#guard_msgs in owes other : compared (.sel 0 (.lit 0)) (.sel 0 (.lit 2))
-- after a call the slot can hold anything
/-- error: open -/
#guard_msgs in owes after : compared (.sel 0 (.lit 0)) (.sel 5 (.lit 1))
-- transient storage has places of its own
/-- error: open -/
#guard_msgs in owes transient : compared (.sel 0 (.lit 0)) (.tsel 0 (.lit 1))

/-! A method can have some hundred paths, and the memory after a few calls shares almost all of its parts. -/

/-- The proofs of 400 paths become one statement about their list. -/
elab "many" : command => Command.liftTermElabM do
  let list ← mkListLit (.const ``Nat []) ((List.range 400).map mkNatLit)
  let type ← withLocalDeclD `x (.const ``Nat []) fun x => do
    mkForallFVars #[x] (← mkArrow (← mkAppM ``Membership.mem #[list,x]) (← mkEq x x))
  let proof ← `(rfl)
  Verify.unhurried do Verify.prove `many type (← Verify.each (.replicate 400 proof))

many

-- Every sum has the one before it twice, so a walk that forgets what it has seen takes `2^60` steps.
run_meta withLocalDeclD `d (.const ``Hence.EVM.Bytes []) fun d => do
  let e ← mkAppM ``Hence.EVM.read #[mkNatLit 32,d]
  let mut sum := e
  for _ in [0:60] do sum ← mkAppM ``HAdd.hAdd #[sum,sum]
  withLocalDeclD `h (← mkEq sum (mkNatLit 0)) fun _ => do
    let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq (mkNatLit 0) e)
    let some g ← Tactic.nameAll goal.mvarId! #[(e,`word)] | throwError "no names"
    g.withContext do
      let some h := (← getLCtx).findFromUserName? `h | throwError "the fact is gone"
      let some x := (← getLCtx).findFromUserName? `word | throwError "no name"
      for t in [h.type,← g.getType] do
        if (t.find? (·.isAppOf ``Hence.EVM.read)).isSome || !t.containsFVar x.fvarId then
          throwError "the number kept its old form"
