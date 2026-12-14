import FormalEVM.DSL.Pure

/- A recognizer and complete source-level semantics for one stored Nat,
   one getter and one update. This module has no EVM or parser dependency. -/
namespace FormalEVM.DSL.Cell

/-- The two abstract inputs of the arithmetic library are the stored
    value and the sole ABI argument, in that order. -/
def binary : Expr → Bool
  | .arg 0 | .arg 1 | .lit _ => true
  | .add a b | .sub a b | .mul a b | .div a b => binary a && binary b
  | _ => false

def bind (slot : String) : Expr → Expr
  | .arg 0 => .scalar slot
  | .arg 1 => .arg 0
  | .add a b => .add (bind slot a) (bind slot b)
  | .sub a b => .sub (bind slot a) (bind slot b)
  | .mul a b => .mul (bind slot a) (bind slot b)
  | .div a b => .div (bind slot a) (bind slot b)
  | e => e

/-- Producer convenience only. A successful certificate checks the entire
    original contract against the recovered formula, including statement order. -/
def unbind (slot : String) : Expr → Option Expr
  | .scalar s => if s = slot then some (.arg 0) else none
  | .arg 0 => some (.arg 1)
  | .lit n => some (.lit n)
  | .add a b => return .add (← unbind slot a) (← unbind slot b)
  | .sub a b => return .sub (← unbind slot a) (← unbind slot b)
  | .mul a b => return .mul (← unbind slot a) (← unbind slot b)
  | .div a b => return .div (← unbind slot a) (← unbind slot b)
  | _ => none

def getter (slot viewName : String) : Method :=
  {name := viewName, inputs := [], output := .uint, mutability := .view, result := .scalar slot}

def setter (slot updateName : String) (e : Expr) (guarded : Bool) : Method :=
  let n := bind slot e
  let write : Rule := {clause := .write (.scalar slot) (.assign n)}
  let check : Rule := {clause := .check n}
  let bound : Rule := {clause := .require (.le n (.sub (.lit (2^256)) (.lit 1))) none}
  {name := updateName, inputs := [.uint], output := .uint, mutability := .nonpayable,
   body := if guarded then [check,bound,write] else [check,write], result := n}

/-- Optional bound is exactly the source statement `require n <= 2^256 - 1`.
    The order is significant if a static call also overflows. -/
def Shape (c : Contract) (slot viewName updateName : String) (e : Expr)
    (guarded : Bool := false) : Prop :=
  c.valid = true ∧ viewName ≠ updateName ∧ binary e = true ∧
    c = {name := c.name, scalars := [slot],
         methods := [getter slot viewName,setter slot updateName e guarded]}

instance (c : Contract) (s v u : String) (e : Expr) (g : Bool) :
    Decidable (Shape c s v u e g) := by unfold Shape; infer_instance

/-- `let` rejects partial Nat operations before checking the write permission.
    Unbounded arithmetic may exceed the wire range. Unless explicitly guarded,
    that range is checked on return, after the attempted write. -/
def outcome (x y : Nat) (static : Bool) (e : Expr) (guarded : Bool := false) : Outcome :=
  match e.eval {args := [x,y]} with
  | none => {result := .failure .empty}
  | some n =>
    if guarded && decide (2^256 ≤ n) then {result := .failure .empty}
    else if static then {result := .failure .staticViolation}
    else if n < 2^256 then {result := .success n}
    else {result := .failure .empty}

def put (s : State) (slot : String) (n : Nat) : State :=
  fun k => if k = .scalar slot then n else s k

def after (s : State) (slot : String) (y : Nat) (static : Bool) (e : Expr)
    (guarded : Bool := false) : State :=
  match (outcome (s (.scalar slot)) y static e guarded).result with
  | .success n => put s slot n
  | .failure _ => s

end FormalEVM.DSL.Cell
