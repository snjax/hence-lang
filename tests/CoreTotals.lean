import Hence.Core.Exec.Placed

/-! A total without a cell.

The rule about a sum determines the total only if the entries of all objects have cells and the total doesn't cancel. -/
namespace Hence.Core.Spec

private def total : Expr := .read "total" []

/-- Whether the rule about the sum of `units` determines `total`, if `n` has a cell and the units of these keys have some. -/
private def determined (rule : Rule) : Bool :=
  rule.summed "total" (· == "n") fun T types => T == "units" && types.all (·.bound.isSome)

example : determined (.whole "units" [.address] total) = true := by decide
example : determined (.whole "units" [.address] (.op .add total (.read "n" []))) = true := by decide

/-- The storage has no place for the entries of all numbers. -/
example : determined (.whole "units" [.uint] total) = false := by decide
example (P : Package) : P.stored "units" [.uint] = false := by simp [Package.stored,Ty.bound]

/-- The entries of this table have no cells. -/
example : determined (.whole "other" [.address] total) = false := by decide

/-- The total stands in the rule, but every value of it fits. -/
example : determined (.whole "units" [.address] (.op .add (.op .sub total total) (.read "n" []))) = false := by decide

/-- A sum over a part of the entries. -/
example : determined (.sum [] [.address] (.op .mul (.lit 2) (.read "units" [.var 0])) total) = false := by decide

end Hence.Core.Spec
