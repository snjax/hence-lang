import Hence.DSL.Core

namespace Hence.DSL

structure Scope where
  contract : Contract
  inputs : List Ty := []
  responses : List Ty := []
  mutability : Mutability := .nonpayable
  environment : Bool := true

private def matchTy (x : Option Ty) (a b : Ty) : Option Ty :=
  if x == some a then some b else none

/-- Independent type checking of the expanded terms. -/
def Expr.typeOf : Expr → Scope → Option Ty
  | .arg i, s => s.inputs[i]?.map Ty.word
  | .response i, s => s.responses[i]?
  | .boundary slot upper predicate, s =>
    if slot ≤ s.inputs.length && upper.typeOf s == some .uint then
      matchTy (predicate.typeOf {s with inputs := s.inputs.take slot ++ [.uint]}) .bool .uint
    else none
  | .lit _, _ => some .uint
  | .byte n, _ => if Ty.uint8.fits n then some .uint8 else none
  | .text _, _ => none -- only literal view returns may be dynamic
  | .boolean _, _ => some .bool
  | .addr n, _ => if Ty.address.fits n then some .address else none
  | .sender, s => if s.environment && s.mutability != .pure then some .address else none
  | .scalar f, s =>
    if s.mutability == .pure then none
    else if s.contract.addresses.contains f then some .address
    else if s.contract.scalars.contains f then some .uint else none
  | .field f a, s =>
    if s.mutability != .pure && s.contract.fields.contains f then
      matchTy (a.typeOf s) .address .uint else none
  | .relation f a b, s =>
    if s.mutability != .pure && s.contract.relations.contains f && a.typeOf s == some .address
      then matchTy (b.typeOf s) .address .uint else none
  | .add x y, s | .sub x y, s | .mul x y, s | .div x y, s =>
    if x.typeOf s == some .uint then matchTy (y.typeOf s) .uint .uint else none
  | .lt x y, s | .le x y, s =>
    if x.typeOf s == some .uint then matchTy (y.typeOf s) .uint .bool else none
  | .eq x y, s | .ne x y, s =>
    if let some ty := x.typeOf s then matchTy (y.typeOf s) ty .bool else none

/-- Constants have no frame inputs. In particular, checked subtraction and
    division have to be defined even when their result is unused. -/
@[simp] def Expr.constant (e : Expr) (h : (e.typeOf {
    contract := {name := "", methods := []}, environment := false, mutability := .pure
  } == some .uint && (e.eval {}).isSome) = true) : Nat :=
  (e.eval {}).get (Bool.and_eq_true_iff.mp h).2

def Expr.writable : Expr → Bool
  | .scalar _ | .field .. | .relation .. => true
  | _ => false

private def argsMatch (s : Scope) (args : List Expr) (types : List Ty) : Bool :=
  args.map (·.typeOf s) == types.map some

private def unique (names : List String) : Bool :=
  names.eraseDups.length == names.length && names.all (!·.isEmpty)

private def Policy.valid (contract : Contract) : Policy → Bool
  | .closed => true
  | .callback names phase =>
    !phase.isEmpty && !names.isEmpty && unique names && names.all fun name =>
      contract.methods.any (fun m => m.name == name && m.mutability == .nonpayable)

def Signature.valid (sig : Signature) : Bool :=
  !sig.name.isEmpty && Ty.validInputs sig.inputs && sig.output.word == sig.output

def Interface.valid (api : Interface) : Bool :=
  unique (api.functions.map (·.name)) && api.functions.all Signature.valid &&
  unique (api.events.map (·.name)) && api.events.all (fun e =>
    e.inputs.all (fun t => t.word == t && t != .unit && t != .string) && e.indexed.length == e.inputs.length &&
    e.indexed.count true ≤ 3) &&
  unique (api.errors.map (·.name)) && api.errors.all (fun e => e.inputs.all (fun t => t.word == t && t != .unit && t != .string))

/-- The selected method must exist, be unique in the imported interface and
    return the type declared by the receiving binding. -/
def Interface.select? (api : Interface) (name : String) (ty : Ty) : Option Signature :=
  if api.valid then api.functions.find? fun f => f.name == name && f.output == ty else none

def Interface.select (api : Interface) (name : String) (ty : Ty)
    (checked : (api.select? name ty).isSome = true) : Signature :=
  (api.select? name ty).get checked

private def validate (s : Scope) (guarded : Bool) : Clause → Bool
  | .enterTransient => !guarded && s.contract.transient && s.mutability == .nonpayable
  | .check e => (e.typeOf s).isSome
  | .require p why => p.typeOf s == some .bool && match why with
    | none => true
    | some n => argsMatch s n.args n.inputs && s.contract.errors.contains ⟨n.name,n.inputs⟩
  | .write target effect =>
    s.mutability == .nonpayable && target.writable &&
    match target.typeOf s with
    | none => false
    | some ty => match effect with
      | .assign e => e.typeOf s == some ty
      | .debit e | .credit e => ty == .uint && e.typeOf s == some .uint
      | .unknown => ty == .uint
      | .constrain caps p => ty == .uint && caps.all (fun x => x.typeOf s == some .uint) &&
          p.typeOf {contract := s.contract, inputs := List.replicate (caps.length+1) .uint,
                    environment := false, mutability := .pure} == some .bool
  | .emit n => s.mutability == .nonpayable && argsMatch s n.args n.inputs &&
    s.contract.events.any (fun e => e.name == n.name && e.inputs == n.inputs)
  | .call i =>
    !guarded && (s.mutability == .nonpayable ||
      (s.mutability == .view && i.method.mutability != .nonpayable)) &&
    i.target.typeOf s == some .address &&
    i.method.valid && i.method.output != .string && argsMatch s i.args i.method.inputs && i.policy.valid s.contract &&
    ((!s.contract.transient && i.method.mutability == .nonpayable) || i.policy == .closed) &&
    match i.dependency with
    | .abi => true
    | .assumed n | .certified n => !n.isEmpty

def Rule.scope (r : Rule) (s : Scope) : Option Scope :=
  if r.guards.all (·.typeOf s == some .bool) && validate s (!r.guards.isEmpty) r.clause then
    match r.clause with
    | .call i => some { s with responses := s.responses ++ [i.method.output] }
    | _ => some s
  else none

/-- Check guard placement on the expanded AST, including calls inherited
    from internal transitions. An active guard forbids all callbacks. -/
def guardsValid (required held : Bool) : List Rule → Bool
  | [] => true
  | r :: rs =>
    match r.clause with
    | .enterTransient =>
      required && !held && r.guards.isEmpty &&
      (match rs with
       | ⟨[],.call i⟩::_ => i.method.mutability == .nonpayable
       | _ => false) && guardsValid required true rs
    | .call i => (!required || held || i.method.mutability != .nonpayable) &&
      guardsValid required held rs
    | _ => guardsValid required held rs

def Method.valid (contract : Contract) (m : Method) : Bool :=
  let start : Scope := {contract, inputs := m.inputs, mutability := m.mutability}
  m.toSignature.valid && guardsValid contract.transient false m.body &&
    match m.body.foldlM (fun s r => r.scope s) start with
    | none => false
    | some s =>
      match m.output with
      | .unit => m.result == .lit 0
      | .string => m.mutability == .view && (match m.result with | .text _ => true | _ => false)
      | _ => m.result.typeOf s == some m.output

def Invariant.valid (contract : Contract) : Invariant → Bool
  | .sum f e => contract.fields.contains f &&
    e.typeOf {contract, environment := false} == some .uint
  | .every p => p.typeOf {contract, environment := false, inputs := [.address]} == some .bool
  | .holds p => p.typeOf {contract, environment := false} == some .bool

def Contract.valid (c : Contract) : Bool :=
  c.abi.valid && unique (c.scalars ++ c.addresses ++ c.fields ++ c.relations) &&
  c.invariants.all (Invariant.valid c) && c.methods.all (Method.valid c) &&
  Method.valid c {name := "constructor", inputs := [], output := .unit, mutability := .nonpayable,
                  body := c.creation}

def Contract.implementsABI (c : Contract) (abi : Interface) : Bool :=
  c.valid && abi.valid && c.abi.functions.length == abi.functions.length &&
  abi.functions.all c.abi.functions.contains && c.events == abi.events && c.errors == abi.errors

end Hence.DSL
