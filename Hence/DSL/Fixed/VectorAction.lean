import Hence.DSL.Checked
import Hence.DSL.Fixed.Protocol
import Hence.DSL.Source.Methods

/-!
Interpret a scalar + fixed vector ABI in a typed local scope. Index variables
are introduced only by a bounded traversal, and cannot be supplied via ABI
or reintroduced by a numeric let. Imported operations describe individual
calls or checked computations. The source sequences them and selects the
arguments, guards, assignment and final event.
-/
namespace Hence.DSL.Fixed

namespace VectorAction

open Source (Tokens)

inductive Kind where | word | vec | index

abbrev Denote (V : Type) : Kind → Type
  | .word | .index => Nat
  | .vec => V

def Signature (V T : Type) : List Kind → Type
  | [] => T
  | k :: ks => Denote V k → Signature V T ks

inductive Op (σ V R : Type) where
  | read (args : List Kind) (f : σ → Context → Signature V (Flow Nat) args)
  | change (args : List Kind) (f : Signature V (Option R) args)
  | effect (args : List Kind) (f : σ → Context → Signature V (Flow Unit) args)

/-- The carrier and checked functions belong to the imported library.
    Evaluation order, arguments and commits come from the action body. -/
structure Library (σ : Type) where
  width : Nat
  V : Type
  R : Type
  domain : String
  column : String
  get : σ → V
  put : σ → V → σ
  atIndex : V → Nat → Nat
  decode : Vector Nat width → V
  encode : V → List Nat
  zero : V
  subtract : V → V → Option V
  gather : (Nat → Flow Nat) → Flow V
  visit : (Nat → Flow Unit) → Flow Unit
  flags : List (String × (σ → Bool)) := []
  words : List (String × (σ → Nat)) := []
  scalars : List (String × (R → Nat)) := []
  vectors : List (String × (R → V)) := []
  ops : List (String × Op σ V R)

variable {σ Γ Δ T : Type} {lib : Library σ}

private inductive Ref (lib : Library σ) (Γ : Type) where
  | word (x : Γ → Nat)
  | vec (x : Γ → lib.V)
  | change (x : Γ → lib.R)
  | index (x : Γ → Nat)

private structure Scope (lib : Library σ) (Γ : Type) where
  state : Γ → σ
  msg : Γ → Context
  lookup : String → Option (Ref lib Γ)
  reserved : List String

private def Ref.map (f : Δ → Γ) : Ref lib Γ → Ref lib Δ
  | .word x => .word (x ∘ f)
  | .vec x => .vec (x ∘ f)
  | .index x => .index (x ∘ f)
  | .change x => .change (x ∘ f)

-- Project only the selected binding. Mapping the entire list on each let
-- makes kernel reduction of a long scope unnecessarily expensive.
private def Scope.extend (p : Scope lib Γ) (x : String) (a : Ref lib (Γ × T)) :
    Scope lib (Γ × T) :=
  ⟨p.state ∘ Prod.fst,p.msg ∘ Prod.fst,
   fun y => if y == x then some a else (p.lookup y).map (Ref.map Prod.fst),p.reserved⟩

private abbrev Parse (α : Type) := Tokens → Except String (α × Tokens)

private def Scope.fresh (p : Scope lib Γ) (x : String) : Except String Unit := do
  Source.fresh {} [] x
  if (p.lookup x).isSome || p.reserved.contains x then throw s!"shadowed name {x}"

private def expect : (k : Kind) → Ref lib Γ → Except String (Γ → Denote lib.V k)
  | .word, .word x => pure x
  | .vec, .vec x => pure x
  | .index, .index x => pure x
  | _, _ => throw "incompatible scalar, index or vector"

/-- Bind only arguments of the declared kind, even when both are represented
    by Nat. The list of kinds determines the Lean type of the function. -/
private def call : (ks : List Kind) → (Γ → Signature lib.V T ks) →
    List (Ref lib Γ) → Except String (Γ → T)
  | [], f, [] => pure f
  | k :: ks, f, a :: as => do
    let x ← expect k a
    call ks (fun c => f c (x c)) as
  | _,_,_ => throw "wrong number of arguments"

private def Scope.atom (p : Scope lib Γ) : Parse (Ref lib Γ)
  | "0" :: rest => pure (.word fun _ => 0,rest)
  | name :: "[" :: i :: "]" :: ts => do
    let some (.vec v) := p.lookup name | throw s!"unknown vector {name}"
    let some (.index ix) := p.lookup i | throw "expected the loop index"
    return (.word (fun c => lib.atIndex (v c) (ix c)),ts)
  | name :: "." :: field :: ts => do
    let some (.change r) := p.lookup name | throw s!"unknown result {name}"
    match lib.scalars.lookup field, lib.vectors.lookup field with
    | some f,none => return (.word (fun c => f (r c)),ts)
    | none,some f => return (.vec (fun c => f (r c)),ts)
    | _,_ => throw s!"unknown or ambiguous result field {field}"
  | name :: ts => do
    let some v := p.lookup name | throw s!"unknown vector action value {name}"
    return (v,ts)
  | [] => throw "expected a value"

private def Scope.word (p : Scope lib Γ) : Parse (Γ → Nat) := fun ts => do
  let (a,rest) ← p.atom ts
  return (← expect .word a,rest)

private def Scope.payment (p : Scope lib Γ) : Parse (Γ → Flow Unit)
  | fn :: ts => do
    let some (.effect ks f) := lib.ops.lookup fn | throw s!"unknown effect {fn}"
    let (args,rest) ← Source.arguments p.atom ts
    return (← call ks (fun c => f (p.state c) (p.msg c)) args,rest)
  | _ => throw "expected an effect"

private inductive Value (lib : Library σ) (Γ : Type) where
  | word (f : Γ → Flow Nat)
  | vec (f : Γ → Flow lib.V)
  | change (f : Γ → Flow lib.R)

private def Scope.rhs (p : Scope lib Γ) : Parse (Value lib Γ)
  | fn :: "(" :: ts => do
    let (args,rest) ← Source.arguments p.atom ("(" :: ts)
    match lib.ops.lookup fn with
    | some (.read ks f) =>
      return (.word (← call ks (fun c => f (p.state c) (p.msg c)) args),rest)
    | some (.change ks f) =>
      let compute ← call ks (fun _ => f) args
      return (.change (fun c => liftM (compute c)),rest)
    | _ => throw s!"unknown function {fn}"
  | ts => do
    let (lhs,op :: ts) ← p.atom ts | throw "expected a binary operation"
    let (rhs,rest) ← p.atom ts
    match lhs,op,rhs with
    | .word x, "+", .word y => return (.word (fun c => liftM (Checked.add (x c) (y c))),rest)
    | .word x, "-", .word y => return (.word (fun c => liftM (Checked.sub (x c) (y c))),rest)
    | .vec x, "-", .vec y => return (.vec (fun c => liftM (lib.subtract (x c) (y c))),rest)
    | _,_,_ => throw "expected scalar addition or matching subtraction"

private def Scope.test (p : Scope lib Γ) : Parse (Γ → Flow Unit) := fun ts => do
  if let flag :: "==" :: "false" :: rest := ts then
    let some get := lib.flags.lookup flag | throw s!"unknown flag {flag}"
    return (fun c => require (!(get (p.state c))),rest)
  let (a,op :: ts) ← p.word ts | throw "expected comparison"
  let (b,ts) ← p.word ts
  match op,ts with
  | ">=", "else" :: "\"" :: message :: rest =>
    return (fun c => insist (a c ≥ b c) message,rest)
  | "<=", "else" :: "\"" :: message :: rest =>
    return (fun c => insist (a c ≤ b c) message,rest)
  | "<=", rest => return (fun c => require (a c ≤ b c),rest)
  | _,_ => throw "expected an inclusive bound"

private abbrev End (lib : Library σ) (T : Type) :=
  ∀ {Γ : Type}, Scope lib Γ → Parse (Γ → Flow T)

private def finishIndex : End lib Nat := fun p ts => do
  let "return" :: ts := ts | throw "expected an indexed result"
  let (a,rest) ← p.word ts
  match rest with
  | "}" :: tail => return (fun c => pure (a c),tail)
  | "+" :: more =>
    let (b,"}" :: tail) ← p.word more | throw "expected a checked sum"
    return (fun c => (do return ← Checked.add (a c) (b c)),tail)
  | _ => throw "expected an indexed result"

private def logPart : Ref lib Γ → Except String (Field × (Γ → List Nat))
  | .word x => pure (.scalar .uint,fun c => [x c])
  | .vec x => pure (.vector .uint lib.width,fun c => lib.encode (x c))
  | _ => throw "expected a UInt or vector in the event"

private def finish (events : List Fixed.Event) : End lib (Result σ) := fun p ts => do
  let field :: "=" :: rest := ts | throw "expected a vector assignment"
  unless field == lib.column do throw s!"cannot assign {field}"
  let (.vec v,"emit" :: name :: "(" :: "msg" :: "." :: "sender" :: "," :: tail) ← p.atom rest
    | throw "expected an event after the assignment"
  let (args,"}" :: rest) ← Source.arguments p.atom ("(" :: tail) | throw "expected a final event"
  let [e] := events.filter (·.name == name) | throw s!"unknown event {name}"
  let parts ← args.mapM logPart
  unless e.inputs.map Prod.fst == .scalar .address :: parts.map Prod.fst do
    throw s!"invalid event arguments for {name}"
  return (fun c => pure {state := lib.put (p.state c) (v c), logs := [⟨e.named,
    (p.msg c).sender :: parts.flatMap (fun part => part.2 c)⟩]},rest)

/-- Factor the continuation during normalization. Only after projection of
    the library and locals do we unfold the two binds for call inference. -/
def onZero (n : Nat) (op : Flow Nat) (k : Nat → Flow T) : Flow T :=
  if n = 0 then (pure 0 >>= k) else (op >>= k)

/-- Each continuation closes over exactly the scope at its statement. An
    iteration gets a fresh index and cannot leak its locals to later code.
    Only the final commit can write storage. -/
private def body : Nat → {Γ T : Type} → Scope lib Γ → End lib T → Bool → Parse (Γ → Flow T)
  | 0,_,_,_,_,_,_ => throw "vector action too large"
  | n+1,_,_,p,done,inner,ts => do
    match ts with
    | "let" :: x :: "=" :: "each" :: i :: "in" :: domain :: "{" :: rest =>
      if inner || domain != lib.domain || x == i then throw "invalid iteration"
      p.fresh x
      p.fresh i
      let (element,after) ← body n (p.extend (T := Nat) i (.index Prod.snd)) finishIndex true rest
      let (k,tail) ← body n (p.extend (T := lib.V) x (.vec Prod.snd)) done inner after
      return (fun c => (do
        let v ← lib.gather (fun j => element (c,j))
        k (c,v)),tail)
    | "let" :: x :: "=" :: "if" :: rest =>
      p.fresh x
      let (a,"==" :: "0" :: "then" :: "0" :: "else" :: more) ← p.word rest
        | throw "expected a zero shortcut"
      let (.word f,after) ← p.rhs more | throw "expected a scalar expression"
      let (k,tail) ← body n (p.extend (T := Nat) x (.word Prod.snd)) done inner after
      return (fun c => onZero (a c) (f c) (fun w => k (c,w)),tail)
    | "if" :: rest =>
      let (a,"==" :: "0" :: "{" :: "require" :: more) ← p.word rest
        | throw "expected a conditional requirement"
      let (b,">" :: "0" :: "}" :: after) ← p.word more | throw "expected a positive amount"
      let (k,tail) ← body n p done inner after
      return (fun c => (do require (a c ≠ 0 ∨ b c > 0); k c),tail)
    | "for" :: i :: "in" :: domain :: "{" :: "if" :: rest =>
      if inner || domain != lib.domain then throw "invalid iteration"
      p.fresh i
      let q := p.extend (T := Nat) i (.index Prod.snd)
      let (a,"!=" :: "0" :: "{" :: more) ← q.word rest | throw "expected a nonzero test"
      let (op,"}" :: "}" :: after) ← q.payment more | throw "expected a conditional effect"
      let (k,tail) ← body n p done inner after
      return (fun c => (do
        lib.visit fun j => do
          if a (c,j) ≠ 0 then op (c,j)
        k c),tail)
    | "let" :: x :: "=" :: rest =>
      p.fresh x
      let (op,after) ← p.rhs rest
      match op with
      | .word f =>
        let (k,tail) ← body n (p.extend (T := Nat) x (.word Prod.snd)) done inner after
        return (fun c => (do let w ← f c; k (c,w)),tail)
      | .vec f =>
        let (k,tail) ← body n (p.extend (T := lib.V) x (.vec Prod.snd)) done inner after
        return (fun c => (do let v ← f c; k (c,v)),tail)
      | .change f =>
        let (k,tail) ← body n (p.extend (T := lib.R) x (.change Prod.snd)) done inner after
        return (fun c => (do let r ← f c; k (c,r)),tail)
    | "require" :: rest =>
      let (test,after) ← p.test rest
      let (k,tail) ← body n p done inner after
      return (fun c => (do test c; k c),tail)
    | _ :: "(" :: _ =>
      let (op,after) ← p.payment ts
      let (k,tail) ← body n p done inner after
      return (fun c => (do op c; k c),tail)
    | _ => done p ts

private abbrev Input (lib : Library σ) := σ × Context × lib.V × Nat

def endpoint (lib : Library σ) (name : String) (vectorFirst : Bool)
    (f : Input lib → Flow (Result σ)) : Endpoint σ :=
  if vectorFirst then
    action name [.vector .uint lib.width,.scalar .uint] fun s msg v n => f (s,msg,lib.decode v,n)
  else
    action name [.scalar .uint,.vector .uint lib.width] fun s msg n v => f (s,msg,lib.decode v,n)

private def param : Parse (String × Option Nat)
  | x :: ":" :: "UInt" :: tail => do
    let ts := match tail with | "@" :: "uint256" :: ts => ts | _ => tail
    let "[" :: n :: "]" :: rest := ts | return ((x,none),ts)
    return ((x,some (← Source.literal n)),rest)
  | _ => throw "expected a UInt or fixed vector"

def parse? (lib : Library σ) (events : List Fixed.Event) (env : Source.Bindings) (ts : Tokens) :
    Except String (Option (Endpoint σ × Tokens)) := do
  let name :: "(" :: rest := ts | return none
  unless (rest.takeWhile (· != ")")).contains "[" do return none
  let (params,"{" :: more) ← Source.arguments param ("(" :: rest) | throw "expected a vector action"
  let (v,n,vectorFirst,width) ← match params with
    | [(v,some w),(n,none)] => pure (v,n,true,w)
    | [(n,none),(v,some w)] => pure (v,n,false,w)
    | _ => throw "expected one scalar and one vector"
  unless width > 0 && width == lib.width do throw "wrong vector length"
  Source.fresh {} env name
  let reserved := ["for","in","each","zeros",lib.domain,lib.column] ++
    lib.flags.map Prod.fst ++ lib.words.map Prod.fst ++ lib.ops.map Prod.fst
  unless reserved.eraseDups.length == reserved.length do throw "ambiguous vector action library"
  for x in [v,n] do
    Source.fresh {} env x
    if x == name || v == n || reserved.contains x then throw s!"shadowed parameter {x}"
  let p : Scope lib (Input lib) := ⟨Prod.fst,(·.2.1),
    fun key => List.lookup key ([(v,.vec (·.2.2.1)),(n,.word (·.2.2.2)),("zeros",.vec (fun _ => lib.zero)),
      (lib.column,.vec (fun a => lib.get a.1))] ++
      lib.words.map (fun (field,get) => (field,.word (fun a => get a.1))) : List (String × Ref lib (Input lib))),
    name :: reserved ++ env.map Prod.fst⟩
  let (f,tail) ← body 48 p (finish events) false more
  return some (endpoint lib name vectorFirst f,tail)

end VectorAction
end Hence.DSL.Fixed
