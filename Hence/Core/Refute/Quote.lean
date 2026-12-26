import Hence.Core.Refute.Story
import Hence.Core.Exec.Quote

/-! A story as a term of Lean. -/
namespace Hence.Core.Refute
open Spec
deriving instance Lean.ToExpr for Reply
deriving instance Lean.ToExpr for Spec.Log
deriving instance Lean.ToExpr for Input
deriving instance Lean.ToExpr for Ctx
deriving instance Lean.ToExpr for Request
deriving instance Lean.ToExpr for Heard
deriving instance Lean.ToExpr for Entry
deriving instance Lean.ToExpr for Story
end Hence.Core.Refute
