import Hence.DSL.Checked.Source
import Hence.DSL.Checked.Fold
import Hence.DSL.Source.Expressions
import Lean.Elab.BuiltinTerm

/-! A checked, internal scaling rule in an imported contract. The parser
    preserves both operands even when their ratio could be simplified.
    A different multiplier can change which arguments overflow. -/
namespace Hence.DSL.Checked

structure Scale where
  numerator : Nat
  denominator : Nat
  deriving DecidableEq, Repr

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
  unless raw.length ≤ 4096 do throw "contract exceeds 4096 bytes"
  let "contract" :: name :: "{" :: ts ← DSL.Source.tokenize raw | throw "expected contract Name { ... }"
  unless name = model do throw s!"expected contract {model}"
  constants 16 ts

/-- An optional checked fee and an optional adjustment of the amount
    available for payment. Parse all rules before exposing any of them. -/
structure Scale.Rules where
  scale : Expr
  rate : Option (String × Expr) := none
  output : Option Expr := none
  remaining : List String

def Scale.declarations (raw : List Nat) (model rule : String) : Except String Rules := do
  let (_,ts) ← parameters raw model
  let (fn,[_],e,rest) ← internalRule ts
    | throw s!"expected checked {rule}(fee: UInt) = expression"
  unless fn = rule do throw s!"expected the internal rule {rule}"
  let (rate,rest) ← if rest.head? == some "checked" && rest[1]? != some "swapOutput" then do
    let (name,[_,_],f,tail) ← internalRule rest
      | throw "expected two parameters in the second rule"
    unless name != rule do throw s!"duplicate rule {name}"
    pure (some (name,f), tail)
  else pure (none, rest)
  if rest.head? == some "checked" then
    let ("swapOutput",[_],f,tail) ← internalRule rest
      | throw "expected checked swapOutput(delta: UInt)"
    if tail.head? == some "checked" then throw "unexpected additional checked rule"
    return ⟨e,rate,some f,tail⟩
  return ⟨e,rate,none,rest⟩

def Scale.source (raw : List Nat) (model rule : String) : Except String Expr :=
  Rules.scale <$> declarations raw model rule

def Scale.remaining (raw : List Nat) (model rule : String) : Except String (List String) :=
  Rules.remaining <$> declarations raw model rule

namespace ProductRate

def term (d bias : Nat) : Expr :=
  .bin .div (.bin .add (.bin .mul (.arg 0) (.arg 1)) (.lit bias)) (.lit d)

def source (raw : List Nat) (model scale rule : String) (fallback : Nat) : Except String Expr := do
  let extra := (← Scale.declarations raw model scale).rate
  let some (name,e) := extra | return term fallback 0
  unless name = rule do throw s!"unknown rule {name}, expected {rule}"
  return e

def normal (e : Expr) : Expr :=
  match e.fold with
  | .bin .div (.bin .mul (.arg 0) (.arg 1)) (.lit d)
  | .bin .div (.bin .mul (.arg 1) (.arg 0)) (.lit d) => term d 0
  | .bin .div (.bin .add (.bin .mul (.arg 1) (.arg 0)) (.lit k)) (.lit d) => term d k
  | .bin .div (.bin .add (.lit k) (.bin .mul (.arg 0) (.arg 1))) (.lit d)
  | .bin .div (.bin .add (.lit k) (.bin .mul (.arg 1) (.arg 0))) (.lit d) => term d k
  | other => other

def parameters (decl : Except String Expr) : Except String (Nat × Nat) := do
  let .bin .div (.bin .add (.bin .mul (.arg 0) (.arg 1)) (.lit bias)) (.lit d) := normal (← decl)
    | throw "expected (amount * rate + optional constant) / positive constant"
  unless 0 < d do throw "expected a positive fee denominator"
  unless bias < d do throw "fee rounding constant must be below the denominator"
  return (d, bias)

def divisor (decl : Except String Expr) : Except String Nat :=
  Prod.fst <$> parameters decl

/-- A successful checked multiplication already fits a word.
    In the common case there is no need to add or check zero. -/
def eval (d bias a b : Nat) : Option Nat :=
  match bias with
  | 0 => do div (← mul a b) d
  | k+1 => do div (← add (k+1) (← mul a b)) d

theorem eval_term (d bias a b : Nat) : (term d bias).eval [a,b] = eval d bias a b := by
  cases bias with
  | zero =>
    simp [term, Expr.eval, Bin.eval, eval, mul]
    split <;> simp_all [add]
  | succ => simp [term,Expr.eval,Bin.eval,eval,Option.bind_assoc,add,Nat.add_comm]

theorem eval_normal (e : Expr) (a b : Nat) : (normal e).eval [a,b] = e.eval [a,b] := by
  rw [← Expr.eval_fold [a,b] e]
  unfold normal
  split
  · simp [*, eval_term, eval, Expr.eval, Bin.eval]
  · simp [*, eval_term, eval, Expr.eval, Bin.eval, mul, Nat.mul_comm]
  · simp [*, term, Expr.eval, Bin.eval, mul, Nat.mul_comm]
  · simp [*, term, Expr.eval, Bin.eval, add, Nat.add_comm]
  · simp [*, term, Expr.eval, Bin.eval, mul, Nat.mul_comm, add, Nat.add_comm]
  · rfl

/-- The checked source fixes both the denominator and rounding. Every
    intermediate, including the addition, must agree on success and failure. -/
def Realizes (decl : Except String Expr) (d : Nat) (f : Nat → Nat → Option Nat) : Prop :=
  0 < d ∧ ∃ bias e, bias < d ∧ decl.toOption = some e ∧ normal e = term d bias ∧
    ∀ a b, f a b = e.eval [a,b]

theorem realizes {decl d f} (bias : Nat)
    (ok : (Except.toOption decl).map normal = some (term d bias) ∧ bias < d)
    (same : ∀ a b, f a b = eval d bias a b) : Realizes decl d f := by
  obtain ⟨e,parsed,folded⟩ := Option.map_eq_some_iff.mp ok.1
  refine ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) ok.2,bias,e,ok.2,parsed,folded,fun a b => ?_⟩
  rw [← eval_normal, folded, same, eval_term]

end ProductRate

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
