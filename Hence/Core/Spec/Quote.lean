import Lean
import Hence.Core.Spec.Syntax

/-! Specifications as terms of Lean. -/
namespace Hence.Core

deriving instance Lean.ToExpr for Spec.Ty
deriving instance Lean.ToExpr for Spec.Wire
deriving instance Lean.ToExpr for Spec.Slot
deriving instance Lean.ToExpr for Spec.Ambient
deriving instance Lean.ToExpr for Spec.Op
deriving instance Lean.ToExpr for Spec.Expr
deriving instance Lean.ToExpr for Spec.Choice
deriving instance Lean.ToExpr for Spec.Change
deriving instance Lean.ToExpr for Spec.Reason
deriving instance Lean.ToExpr for Spec.Trust
deriving instance Lean.ToExpr for Spec.Signature
deriving instance Lean.ToExpr for Spec.Step
deriving instance Lean.ToExpr for Spec.Body
deriving instance Lean.ToExpr for Spec.Method
deriving instance Lean.ToExpr for Spec.Table
deriving instance Lean.ToExpr for Spec.Rule
deriving instance Lean.ToExpr for Spec.Invariant
deriving instance Lean.ToExpr for Spec.Event
deriving instance Lean.ToExpr for Spec.ErrorDecl
deriving instance Lean.ToExpr for Spec.Decoding
deriving instance Lean.ToExpr for Spec.Due
deriving instance Lean.ToExpr for Spec.Owed
deriving instance Lean.ToExpr for Spec

end Hence.Core
