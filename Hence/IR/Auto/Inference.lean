import Hence.DSL.StaticList

namespace Hence.IR.Auto.Inference

abbrev elements := DSL.StaticList.elements

/-- Preserve declaration order and the association between a selected method and
its lowering. Final ABI coverage and replay check both lists independently. -/
structure Matches (α : Type) where
  entries : List (Nat × α)

def Matches.rows {α : Type} (m : Matches α) := m.entries.map Prod.fst
def Matches.plans {α : Type} (m : Matches α) := m.entries.map Prod.snd

open Lean Meta in
def Matches.ofPlans (plan : Name) (found : Array (Nat × Expr)) : MetaM Expr := do
  let pairs ← found.mapM fun (i,p) => mkAppM ``Prod.mk #[mkNatLit i,p]
  let pair ← mkAppM ``Prod #[mkConst ``Nat, mkConst plan]
  mkAppM ``Matches.mk #[← mkListLit pair pairs.toList]

end Hence.IR.Auto.Inference
