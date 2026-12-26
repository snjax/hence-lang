import Lean
import Hence.Core.Exec.Goal
import Hence.Core.Spec.Source
import Hence.Core.Spec.Reverts

/-! Literals of computed data. A certificate contains them as terms and has
them recomputed by the kernel-checked statement that mentions them. -/
namespace Hence.Core

deriving instance Lean.ToExpr for Exec.Un
deriving instance Lean.ToExpr for Exec.Bin
deriving instance Lean.ToExpr for Exec.Buf
deriving instance Lean.ToExpr for Exec.W
deriving instance Lean.ToExpr for Exec.Rel
deriving instance Lean.ToExpr for Exec.NumOp
deriving instance Lean.ToExpr for Exec.Num
deriving instance Lean.ToExpr for Exec.Law
deriving instance Lean.ToExpr for Exec.Rank
deriving instance Lean.ToExpr for Exec.Site
deriving instance Lean.ToExpr for Exec.Cut
deriving instance Lean.ToExpr for Exec.Help
deriving instance Lean.ToExpr for Exec.Owed
deriving instance Lean.ToExpr for Exec.Fact
deriving instance Lean.ToExpr for Exec.Src
deriving instance Lean.ToExpr for Exec.Chunk
deriving instance Lean.ToExpr for Exec.SLog
deriving instance Lean.ToExpr for Exec.Sent
deriving instance Lean.ToExpr for Exec.Room
deriving instance Lean.ToExpr for Exec.Sym
deriving instance Lean.ToExpr for Exec.Kind
deriving instance Lean.ToExpr for Exec.Leaf
deriving instance Lean.ToExpr for Piece
deriving instance Lean.ToExpr for Exec.Read
deriving instance Lean.ToExpr for Exec.Row
deriving instance Lean.ToExpr for Exec.Lowered
deriving instance Lean.ToExpr for Spec.Ty
deriving instance Lean.ToExpr for Spec.Limit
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
deriving instance Lean.ToExpr for Spec
deriving instance Lean.ToExpr for Spec.Cause
deriving instance Lean.ToExpr for Spec.Branch
deriving instance Lean.ToExpr for Spec.Revert
deriving instance Lean.ToExpr for Storage.Dim
deriving instance Lean.ToExpr for Storage.Naming
deriving instance Lean.ToExpr for Storage.Name
deriving instance Lean.ToExpr for Storage.Row
deriving instance Lean.ToExpr for Storage.Entry
deriving instance Lean.ToExpr for Storage.Layout
deriving instance Lean.ToExpr for Place

/-- Bytes of a hexadecimal literal. Anything else is refused by `hexOk`. -/
def hexDigit (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - 48 else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 87 else 16

def hexBytes : List Char → List UInt8
  | a :: b :: r => UInt8.ofNat (16*hexDigit a+hexDigit b) :: hexBytes r
  | _ => []

def hexOk (s : String) : Bool := s.toList.all (hexDigit · < 16) && s.toList.length % 2 = 0

def hex (s : String) : List UInt8 := hexBytes s.toList

end Hence.Core
