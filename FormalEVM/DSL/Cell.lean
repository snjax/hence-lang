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


variable {c : Contract} {slot viewName updateName : String} {e : Expr}
  {x y n sender : Nat} {s next : State} {out : Outcome} {static guarded : Bool}

theorem unbind_bind (slot : String) (ok : binary e = true) :
    unbind slot (bind slot e) = some e := by
  induction e with
  | arg i => match i with
    | 0 | 1 => simp [bind,unbind]
    | i+2 => simp [binary] at ok
  | add a b ha hb | sub a b ha hb | mul a b ha hb | div a b ha hb =>
    simp [binary] at ok
    simp [bind,unbind,ha ok.1,hb ok.2]
  | _ => simp_all [binary,bind,unbind]

theorem eval_bind (ok : binary e = true) (s : State) (slot : String) (y sender : Nat)
    (static : Bool) :
    (bind slot e).eval {args := [y],sender,read := s,static} =
      e.eval {args := [s (.scalar slot),y]} := by
  induction e with
  | arg i => match i with
    | 0 | 1 => rfl
    | i+2 => simp [binary] at ok
  | add a b ha hb | sub a b ha hb | mul a b ha hb | div a b ha hb =>
    simp [binary] at ok
    simp only [bind,Expr.eval,ha ok.1,hb ok.2]
  | _ => simp_all [binary,bind,Expr.eval]

theorem output_iff :
    e.output .uint {args := [x,y]} = some n ↔
      e.eval {args := [x,y]} = some n ∧ n < 2^256 := by
  cases v : e.eval {args := [x,y]} with
  | none => simp [Expr.output,v]
  | some k =>
    by_cases h : k < 2^256 <;> simp [Expr.output,Ty.fits,v,h] <;> grind

theorem fits (h : e.output .uint {args := [x,y]} = some n) : n < 2^256 :=
  (output_iff.mp h).2

theorem success (h : e.output .uint {args := [x,y]} = some n) (static guarded : Bool) :
    outcome x y static e guarded =
      if static then {result := .failure .staticViolation} else {result := .success n} := by
  obtain ⟨v,lt⟩ := output_iff.mp h
  simp [outcome,v,lt,Nat.not_le_of_lt lt]

theorem failure (h : e.output .uint {args := [x,y]} = none) (static guarded : Bool) :
    outcome x y static e guarded = {result := .failure .empty} ∨
      static = true ∧ guarded = false ∧
      (∃ n, e.eval {args := [x,y]} = some n ∧ 2^256 ≤ n) ∧
      outcome x y static e guarded = {result := .failure .staticViolation} := by
  cases v : e.eval {args := [x,y]} with
  | none => simp [outcome,v]
  | some k =>
    have high : 2^256 ≤ k := Nat.le_of_not_lt fun lt =>
      by cases h.symm.trans (output_iff.mpr ⟨v,lt⟩)
    cases static <;> cases guarded <;> simp [outcome,v,high,Nat.not_lt_of_ge high]



variable (shape : Shape c slot viewName updateName e guarded)
include shape

theorem Shape.valid : c.valid = true := shape.1
theorem Shape.formula : binary e = true := shape.2.2.1
theorem Shape.methods :
    c.methods = [getter slot viewName,setter slot updateName e guarded] :=
  congrArg Contract.methods shape.2.2.2

theorem Shape.get : c.method viewName = some (getter slot viewName) := by
  simp [Contract.method,shape.methods,getter]

theorem Shape.set : c.method updateName = some (setter slot updateName e guarded) := by
  simp [Contract.method,shape.methods,getter,setter,shape.2.1]

theorem Shape.invariant (s : State) : c.invariant s :=
  Contract.stateless_invariant (congrArg Contract.addresses shape.2.2.2)
    (congrArg Contract.invariants shape.2.2.2) s

theorem initializes (hs : Ty.address.fits sender = true) :
    c.initializes sender [] out next ↔ out = {result := .success 0} ∧ next = empty := by
  have creation : c.creation = [] := congrArg Contract.creation shape.2.2.2
  have run : c.initializer.execute {sender} [] = some {result := .success 0} := by
    rw [Contract.initializer,creation]; rfl
  simp [Contract.initializes,shape.valid,hs,run,Plan.realizes,Equations.nil_iff,shape.invariant]

theorem read (hs : Ty.address.fits sender = true)
    (fit : Ty.uint.fits (s (.scalar slot)) = true) :
    c.admits viewName {sender,read := s,static} [] out next ↔
      out = {result := .success (s (.scalar slot))} ∧ next = s := by
  rw [Contract.admits_pure_iff shape.valid shape.get rfl rfl hs (shape.invariant s)]
  simp [Method.outputValue,getter,Expr.output,Expr.eval,fit,Outcome.ofValue]



omit shape in
theorem equations :
    Equations [.assign (.scalar slot) n] s next ↔ next = put s slot n := by
  constructor
  · intro h
    funext k
    by_cases same : .scalar slot = k
    · subst k
      simpa [put,equation,Equation.holds,Update.target] using h (.scalar slot)
    · simpa [put,Ne.symm same] using h.frame (k := k) (by simp [Update.target,same])
  · rintro rfl k
    by_cases same : .scalar slot = k
    · subst k
      simp [put,equation,Equation.holds,Update.target]
    · simp [put,equation,Equation.holds,Update.target,same,Ne.symm same]

theorem update (hs : Ty.address.fits sender = true) (hy : Ty.uint.fits y = true) :
    c.admits updateName {args := [y],sender,read := s,static} [] out next ↔
      out = outcome (s (.scalar slot)) y static e guarded ∧
      next = after s slot y static e guarded := by
  have eval := eval_bind shape.formula s slot y sender static
  simp only [Contract.admits,shape.valid,hs,shape.invariant,shape.set,true_and]
  cases value : e.eval {args := [s (.scalar slot),y]} with
  | none =>
    cases guarded <;>
      simp [setter,Method.execute,Signature.accepts,hy,Frame.step,Frame.apply,enabled,
        Frame.fail,eval,value,Frame.close,Plan.realizes,outcome,after,eq_comm (a := s) (b := next)]
  | some n =>
    have high : 2^256 ≤ n ↔ ¬ n < 2^256 := by omega
    have bound : n ≤ 2^256 - 1 ↔ n < 2^256 := by omega
    cases static <;> cases guarded <;> by_cases fit : n < 2^256 <;>
      simp [setter,Method.execute,Signature.accepts,hy,Frame.step,Frame.apply,enabled,
        Frame.fail,eval,value,Frame.close,Plan.realizes,outcome,after,eq_comm (a := s) (b := next),
        Expr.eval,Expr.key,Change.update,underfunded,equation,Equation.underfunded,Update.target,
        Method.outputValue,Expr.output,show Ty.uint.fits n = decide (n < 2^256) from rfl,
        Failure.fromNotice,equations,shape.invariant,high,bound,fit,show 1 ≤ 2^256 by decide,
        -Nat.reducePow,-Nat.reduceSub]


end FormalEVM.DSL.Cell
