import Hence.Core.Tactic.Seal

/-! The parts of a proof that become theorems. The paths of a contract are proved apart from each other
and then put together, so two different statements must never get one name. -/
open Lean Meta Hence.Core.Tactic

/-- A long proof of `n = n`. -/
private def long (n : Expr) : MetaM Expr := do
  let same ← mkEqRefl n
  let step := mkApp5 (.const ``Eq.trans [1]) (.const ``Nat []) n n n same
  return (List.range 3000).foldl (init := same) fun h _ => .app step h

private def name (n : Nat) : MetaM Name := do
  let n := mkNatLit n
  let some name := (← Seal.sealed (← long n) (← mkEq n n)).getAppFn.constName? | throwError "no theorem"
  unless (`Hence.Core._part).isPrefixOf name do throwError "{name} is no part"
  return name

-- two texts or selectors at the start of a word differ only above the low 64 bits
run_meta do
  let same ← name (5 <<< 224)
  unless (← name (5 <<< 224)) == same do throwError "one statement with two names"
  for n in [6 <<< 224, 5 <<< 224 + 1, 5 <<< 64] do
    if (← name n) == same then throwError "two statements with one name"
