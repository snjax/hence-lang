import FormalEVM.DSL.Service.Source
import Lean.Elab.Deriving.ToExpr

/- Untrusted reification. A consumer must prove Translation from the bytes;
   no correctness property depends on the elaborator or these instances. -/
namespace FormalEVM.DSL

deriving instance Lean.ToExpr for Ty
deriving instance Lean.ToExpr for Mutability
deriving instance Lean.ToExpr for Expr
deriving instance Lean.ToExpr for Dependency
deriving instance Lean.ToExpr for Policy
deriving instance Lean.ToExpr for Signature
deriving instance Lean.ToExpr for Interaction
deriving instance Lean.ToExpr for Notice
deriving instance Lean.ToExpr for Change
deriving instance Lean.ToExpr for Clause
deriving instance Lean.ToExpr for Rule
deriving instance Lean.ToExpr for Event
deriving instance Lean.ToExpr for Service.Action
deriving instance Lean.ToExpr for Service.Body
deriving instance Lean.ToExpr for Service.Entry

def Service.quoteExtension (base : Lean.Name) (raw : List Nat) (i : Service.Imports) :
    Lean.Elab.Term.TermElabM Lean.Expr := do
  match Service.parse raw i with
  | .error e => throwError "{e}"
  | .ok p =>
    return Lean.mkApp4 (Lean.mkConst ``Service.Program.mk) (Lean.mkConst base)
      (Lean.toExpr p.events) (Lean.toExpr p.methods) (Lean.toExpr p.receive)

end FormalEVM.DSL
