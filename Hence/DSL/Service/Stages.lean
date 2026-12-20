import Hence.DSL.Service.Quote

/-! Independent, kernel-checked stages for service translation. The base
    witness includes the lexical environment and private transition bodies.
    Matching only the exported contract would be insufficient here. -/
namespace Hence.DSL

deriving instance Lean.ToExpr for Method
deriving instance Lean.ToExpr for Invariant
deriving instance Lean.ToExpr for ErrorDef
deriving instance Lean.ToExpr for Interface
deriving instance Lean.ToExpr for Contract
deriving instance Lean.ToExpr for Source.Kind
deriving instance Lean.ToExpr for Source.Formula
deriving instance Lean.ToExpr for Source.Curve
deriving instance Lean.ToExpr for Source.Catalog
deriving instance Lean.ToExpr for Source.Value
deriving instance Lean.ToExpr for Source.Param
deriving instance Lean.ToExpr for Source.Transition
deriving instance Lean.ToExpr for Source.Ratio
deriving instance Lean.ToExpr for Source.Declarations
deriving instance DecidableEq for Source.Kind, Source.Formula, Source.Curve, Source.Catalog,
  Source.Value, Source.Param, Source.Transition, Source.Ratio, Source.Declarations

namespace Source

abbrev Expansion := Declarations × List String × List Transition

def quoteExpansion (raw : List Nat) (imports : Imports) : Lean.Elab.Term.TermElabM Lean.Expr := do
  match elaborate raw imports with
  | .error reason => throwError "{reason}"
  | .ok unit => return Lean.toExpr unit

def quoteTokens (raw : List Nat) : Lean.Elab.Term.TermElabM Lean.Expr := do
  match tokenize raw with
  | .error reason => throwError "{reason}"
  | .ok tokens => return Lean.toExpr tokens

private theorem ok {α : Type} {v : Except String α} {x : α} (h : v.toOption = some x) :
    v = .ok x := by
  cases v <;> simp_all [Except.toOption]

theorem translated {raw : List Nat} {i : Imports} {e : Expansion}
    (h : (elaborate raw i).toOption = some e) :
    Translation raw ⟨e.1.spec,e.2.1⟩ i := by
  constructor
  unfold parse
  rw [ok h]
  rfl

end Source

theorem Service.Translation.staged {raw : List Nat} {i : Service.Imports} {p : Service.Program}
    {e : Source.Expansion} {ts : Source.Tokens}
    (base : (Source.elaborate i.source i.base).toOption = some e)
    (tokens : (Source.tokenize raw).toOption = some ts) (size : raw.length ≤ 16384)
    (link : (Service.Parser.extend i e.1 e.2.1 e.2.2 ts).toOption = some p) :
    Service.Translation raw i p := by
  constructor
  unfold Service.parse
  rw [Source.ok base, Source.ok tokens]
  simp only [size, ite_true]
  exact link

end Hence.DSL
