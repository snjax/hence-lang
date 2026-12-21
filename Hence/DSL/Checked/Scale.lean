import Hence.DSL.Checked.Source
import Hence.DSL.Checked.Fold
import Lean.Elab.BuiltinTerm

/-! A checked, internal scaling rule in an imported contract. The parser
    preserves both operands even when their ratio could be simplified.
    A different multiplier can change which arguments overflow. -/
namespace Hence.DSL.Checked

structure Scale where
  numerator : Nat
  denominator : Nat
  deriving DecidableEq, Repr

/-- A checked rule followed by optional read-only projections. Keep the
    source order. An unknown declaration is never treated as a comment. -/
private def parseViews : Nat → List String → Except String (List (String × String))
  | _, ["}"] => pure []
  | 0, _ => throw "too many additional views"
  | fuel+1, "external" :: "view" :: name :: "(" :: ")" :: "=" :: field :: rest => do
      unless BinarySource.identifier name && BinarySource.identifier field do
        throw "expected a method name and a state field"
      let more ← parseViews fuel rest
      if more.any (fun v => v.1 == name) then throw s!"duplicate view {name}"
      return (name,field) :: more
  | _, _ => throw "expected one rule with an argument multiplied and divided by constants, followed by optional views"

/-- Closed constants for an imported model. The model must resolve every
    name and bind its selected values in the delivery statement. -/
private def constants : Nat → List String →
    Except String (List (String × Nat) × List String)
  | fuel+1, "const" :: key :: "=" :: tokens => do
    unless BinarySource.identifier key do throw "expected constant name"
    let (e, rest) ← expression [] tokens
    let some value := e.eval [] | throw s!"undefined constant {key}"
    let (more, tail) ← constants fuel rest
    if more.any (fun p => p.1 == key) then throw s!"duplicate constant {key}"
    return ((key, value) :: more, tail)
  | _, "const" :: _ => throw "invalid or excessive constant declarations"
  | _, ts => return ([], ts)

def Scale.parameters (raw : List Nat) (model : String) :
    Except String (List (String × Nat) × List String) := do
  let (name,ts) ← BinarySource.header raw
  unless name = model do throw s!"expected contract {model}"
  constants 16 ts

def Scale.declarations (raw : List Nat) (model rule : String) :
    Except String (Expr × List (String × String)) := do
  let (_,ts) ← parameters raw model
  let "checked"::fn::"("::x::":"::"UInt"::")"::tokens := ts
      | throw s!"expected checked {rule}(fee: UInt) = expression"
  unless fn = rule && BinarySource.identifier x && x != "checked" do
    throw s!"expected the internal rule {rule} with one argument"
  let (e,rest) ← formula [x] tokens
  return (e, ← parseViews 16 rest)

def Scale.source (raw : List Nat) (model rule : String) : Except String Expr :=
  Prod.fst <$> declarations raw model rule

def Scale.views (raw : List Nat) (model rule : String) : Except String (List (String × String)) :=
  Prod.snd <$> declarations raw model rule

def Scale.term (s : Scale) : Expr :=
  .bin .div (.bin .mul (.arg 0) (.lit s.numerator)) (.lit s.denominator)

/-- Normalize only the order of the two factors in a checked scale.
    Keep the multiplication before division and never cancel factors. -/
def Scale.normal (e : Expr) : Expr :=
  match e.fold with
  | .bin .div (.bin .mul (.lit n) (.arg 0)) (.lit d) => (Scale.mk n d).term
  | other => other

theorem Scale.eval_normal (e : Expr) (x : Nat) : (normal e).eval [x] = e.eval [x] := by
  rw [← Expr.eval_fold [x] e]
  unfold normal
  split
  · simp [*, term, Expr.eval, Bin.eval, mul, Nat.mul_comm]
  · rfl

def Scale.parse (raw : List Nat) (model rule : String) : Except String Scale := do
  let .bin .div (.bin .mul (.arg 0) (.lit n)) (.lit d) := normal (← source raw model rule)
      | throw "expected an argument multiplied and divided by valid checked constants"
  unless d > 0 do throw "expected a positive denominator"
  return ⟨n,d⟩

def Scale.eval (s : Scale) (x : Nat) : Option Nat := do
  div (← mul x s.numerator) s.denominator

/-- Bind the exact text to the rule used by all endpoints, including
    failure at the intermediate multiplication. -/
def Scale.Realizes (raw : List Nat) (model rule : String) (f : Nat → Option Nat) : Prop :=
  ∃ e, (source raw model rule).toOption = some e ∧ ∀ x, f x = e.eval [x]

theorem Scale.realizes {raw model rule f} (s : Scale)
    (ok : (source raw model rule).toOption.map normal = some s.term ∧ s.denominator > 0)
    (same : ∀ x, f x = s.eval x) : Realizes raw model rule f := by
  obtain ⟨e,parsed,folded⟩ := Option.map_eq_some_iff.mp ok.1
  refine ⟨e,parsed,fun x => ?_⟩
  rw [← eval_normal,folded,same]
  rfl

open Lean in
/-- Proposal only. The delivery proves Realizes again from the original bytes. -/
def Scale.quote (source model rule : String) (mulDiv : Name) : Elab.Term.TermElabM Lean.Expr := do
  match parse (source.toUTF8.data.toList.map UInt8.toNat) model rule with
  | .error e => throwError "{e}"
  | .ok s =>
    return mkLambda `x .default (mkConst ``Nat)
      (mkApp3 (mkConst mulDiv) (mkBVar 0) (toExpr s.numerator) (toExpr s.denominator))

end Hence.DSL.Checked
