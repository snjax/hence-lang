import Hence.DSL.Checked
import Hence.DSL.Fixed.Protocol
import Hence.DSL.Source.Methods

/- Actions on a bounded column. Keys are signed on the wire and checked
   once on entry. Only registered operations can interact with peers.
   Operands read the entry state. The buffered writes must be disjoint. -/
namespace Hence.DSL.Fixed.IndexedAction

inductive Kind | key | amount deriving DecidableEq, Repr
def fields : List Kind → List Field
  | [] => []
  | .key :: ks => .scalar .int128 :: fields ks
  | .amount :: ks => .scalar .uint :: fields ks

abbrev Reader (σ : Type) := (Nat → Flow (Result σ)) → Flow (Result σ)
def prepare {σ : Type} : List (Reader σ) → (List Nat → Flow (Result σ)) → Flow (Result σ)
  | [],k => k []
  | h :: t,k => h fun n => prepare t fun xs => k (n :: xs)
def curry {σ : Type} (width : Nat) (ks : List Kind)
    (k : List (Reader σ) → Flow (Result σ)) : Args (fields ks) (Flow (Result σ)) :=
  match ks with
  | [] => k []
  | .key :: tail => fun i =>
     curry width tail fun vs => k ((fun next => do
       let t ← index i width
       next t) :: vs)
  | .amount :: tail => fun i => curry width tail fun vs => k ((fun next => next i) :: vs)


variable {σ : Type}

-- No call-specific continuation or state writer in the library. The source
-- selects the operands and the subsequent checks, writes, calls and log.
def Params : List Kind → Type → Type
  | [], t => t
  | _ :: xs, t => Nat → Params xs t

inductive Output | unit | word | pair deriving DecidableEq
def Output.type : Output → Type
  | .unit => Unit
  | .word => Nat
  | .pair => Nat × Nat

structure Call (σ : Type) where
  name : String
  inputs : List Kind
  out : Output
  run : σ → Context → Params inputs (Flow out.type)

structure Library (σ : Type) where
  column : String
  length : Nat
  get : σ → Nat → Nat
  put : σ → Nat → Nat → σ
  disabled : String
  flag : σ → Bool
  values : List (String × (σ → Nat))
  calls : List (Call σ)

private abbrev Ref (σ : Type) := σ → List Nat → Nat
private abbrev Run (σ : Type) := σ → Context → List Nat → σ → Flow (Result σ)
private abbrev Op (σ : Type) := Run σ → Run σ

-- Construct the flat bind sequence expected by inference. In particular a
-- checked operation does not introduce an extra pure step or a new call.
private def bindResult (out : Output) (f : σ → Context → List Nat → Flow out.type) : Op σ :=
  match out with
  | .unit => fun k s msg vs next => do
    f s msg vs
    k s msg vs next
  | .word => fun k s msg vs next => do
    let x ← f s msg vs
    k s msg (x :: vs) next
  | .pair => fun k s msg vs next => do
    let (x,y) ← f s msg vs
    k s msg (y :: x :: vs) next

private def apply {α : Type} : (ks : List Kind) → Params ks α → List Nat → α
  | [], f, _ => f
  | _ :: ks, f, vs => apply ks (f (vs.headD 0)) vs.tail

private abbrev Locals := List (String × Kind)

private def localRef (locals : Locals) (name : String) : Except String (Kind × Ref σ) := do
  let some k := locals.lookup name | throw s!"unknown local {name}"
  let i := locals.findIdx (·.1 == name)
  return (k, fun _ vs => vs[i]?.getD 0)

private def key (locals : Locals) (name : String) : Except String (Ref σ) := do
  let (.key, ref) ← localRef locals name | throw s!"expected checked index {name}"
  return ref

private def value (lib : Library σ) (locals : Locals) (x : String) :
    Except String (Kind × Ref σ) := do
  if let [(_,f)] := lib.values.filter (·.1 == x) then return (.amount,fun s _ => f s)
  localRef locals x

private def call (lib : Library σ) (locals : Locals) (out : Output) (name : String)
    (tokens : Source.Tokens) : Except String (Op σ × Source.Tokens) := do
  -- Validate the source token before dispatch. The operation itself may
  -- carry an opaque function, so keep lexing separate from that value.
  Source.fresh {} [] name
  let [f] := lib.calls.filter (·.name == name) | throw s!"unknown or ambiguous operation {name}"
  let (args,rest) ← Source.arguments (fun ts => do
    let x :: xs := ts | throw "missing argument"
    return (← value lib locals x, xs)) tokens
  unless out == f.out && args.map Prod.fst == f.inputs do throw s!"wrong signature for {name}"
  let op := bindResult f.out fun s msg vs =>
    apply f.inputs (f.run s msg) (args.map fun (_,r) => r s vs)
  return (op,rest)

private def operand (lib : Library σ) (locals : Locals) :
    Source.Tokens → Except String (Ref σ × Source.Tokens)
  | x :: "[" :: i :: "]" :: ts => do
    unless x == lib.column do throw s!"unknown column {x}"
    let a ← key (σ := σ) locals i
    return (fun s vs => lib.get s (a s vs),ts)
  | x :: ts => do
    let (.amount,r) ← value lib locals x | throw s!"expected amount {x}"
    return (r,ts)
  | [] => throw "missing operand"

private abbrev Calc (σ : Type) := σ → List Nat → (Nat → Flow (Result σ)) → Flow (Result σ)

private def extend (lib : Library σ) (locals : Locals) :
    Nat → Calc σ → Source.Tokens → Except String (Calc σ × Source.Tokens)
  | 0, _, _ => throw "too many arithmetic operations"
  | n+1, left, op :: rest => do
    unless op == "+" || op == "-" do return (left,op :: rest)
    let (right,ts) ← operand lib locals rest
    let f := if op == "+" then Checked.add else Checked.sub
    extend lib locals n (fun s vs k => left s vs fun a => do
      let b ← f a (right s vs)
      k b) ts
  | _, left, [] => pure (left,[])

private def update (lib : Library σ) (locals : Locals) (i op : String)
    (ts : Source.Tokens) : Except String (Op σ × Source.Tokens) := do
  let idx ← key (σ := σ) locals i
  let (a,ts) ← operand lib locals ts
  let (rhs,ts) ← extend lib locals 17 (fun s vs k => k (a s vs)) ts
  unless ["=","+=","-="].contains op do throw "unknown indexed assignment"
  let modify : Op σ := fun k s msg vs next =>
    let j := idx s vs
    let write := fun n => k s msg vs (lib.put next j n)
    rhs s vs fun n =>
      if op == "=" then write n
      else do
        let f := if op == "+=" then Checked.add else Checked.sub
        let w ← f (lib.get s j) n
        write w
  return (modify,ts)

private def finish (events : List Event) (locals : Locals) (name : String)
    (ts : Source.Tokens) : Except String (Run σ × Source.Tokens) := do
  let [e] := events.filter (·.name == name) | throw s!"unknown or ambiguous event {name}"
  let "(" :: "msg" :: "." :: "sender" :: tail := ts | throw "expected sender as first log field"
  unless tail.head? == some "," || tail.head? == some ")" do throw "expected , or ) after sender"
  if tail.take 2 == [",",")"] then throw "trailing comma in event"
  let (args,"}" :: rest) ← Source.arguments (fun ts => do
    let x :: xs := ts | throw "missing event argument"
    return (← localRef (σ := σ) locals x, xs)) ("(" :: (if tail.head? == some "," then tail.tail else tail))
    | throw "expected final event"
  let kinds := Field.scalar .address :: fields (args.map Prod.fst)
  unless kinds == e.inputs.map Prod.fst do throw s!"invalid log signature {name}"
  return (fun s msg vs next => pure {state := next, logs :=
    [⟨e.named,msg.sender :: args.map fun (_,r) => r s vs⟩]},rest)

private def fresh (lib : Library σ) (env : Source.Bindings) (locals : Locals) (x : String) :
    Except String Unit := do
  Source.fresh {} env x
  if (locals.lookup x).isSome || lib.calls.any (·.name == x) ||
      (lib.values.lookup x).isSome || x == lib.column || x == lib.disabled then
    throw s!"shadowed name {x}"

private structure Scope where
  locals : Locals
  apart : List (String × String) := []
  writes : List String := []

private def body (lib : Library σ) (env : Source.Bindings) (events : List Event) :
    Nat → Scope → Source.Tokens → Except String (Run σ × Source.Tokens)
  | 0, _, _ => throw "indexed action too long"
  | fuel+1, scope, tokens => do
    let ls := scope.locals
    let (op,scope,ts) ← match tokens with
      | "emit" :: _ => throw "unexpected event"
      | "let" :: "(" :: a :: "," :: b :: ")" :: "=" :: f :: ts => do
        fresh lib env ls a
        fresh lib env ((a,.amount) :: ls) b
        let (op,ts) ← call lib ls .pair f ts
        pure (op,{scope with locals := (b,.amount) :: (a,.amount) :: ls},ts)
      | "let" :: x :: "=" :: f :: ts => do
        fresh lib env ls x
        let (op,ts) ← call lib ls .word f ts
        pure (op,{scope with locals := (x,.amount) :: ls},ts)
      | "require" :: i :: "!=" :: j :: ts => do
        let l ← key (σ := σ) ls i
        let r ← key (σ := σ) ls j
        if i == j then throw "contradictory index guard"
        let op := bindResult (σ := σ) .unit fun s _ vs => require (l s vs ≠ r s vs)
        pure (op,{scope with apart := (i,j) :: (j,i) :: scope.apart},ts)
      | "require" :: a :: cmp :: b :: "else" :: "\"" :: message :: ts => do
        let (.amount,l) ← value lib ls a | throw "expected amount"
        let (.amount,r) ← value lib ls b | throw "expected amount"
        -- Keep the strict comparison even at the largest ABI word.
        -- Increasing the minimum by one would add a spurious overflow case.
        let check : Nat → Nat → Flow Unit ← match cmp with
          | ">=" => pure fun x y => insist (x ≥ y) message
          | ">" => pure fun x y => insist (y < x) message
          | _ => throw "expected >= or > for an indexed minimum"
        let op := bindResult (σ := σ) .unit fun s _ vs => check (l s vs) (r s vs)
        pure (op,scope,ts)
      | col :: "[" :: i :: "]" :: op :: ts => do
        unless col == lib.column do throw s!"unknown writable column {col}"
        unless scope.writes.all (fun j => scope.apart.contains (i,j)) do
          throw s!"write to {col}[{i}] may alias another update"
        let (op,ts) ← update lib ls i op ts
        pure (op,{scope with writes := i :: scope.writes},ts)
      | f :: args => do
        let (op,ts) ← call lib ls .unit f args
        pure (op,scope,ts)
      | [] => throw "expected indexed statement"
    let (rest,ts) ← match ts with
      | "emit" :: name :: args => finish events scope.locals name args
      | _ => body lib env events fuel scope ts
    return (op rest,ts)

def endpoint (name : String) (lib : Library σ) (ks : List Kind) (run : Run σ) : Endpoint σ :=
  action name (fields ks) fun s msg =>
    curry (σ := σ) lib.length ks fun ins => do
      require (!lib.flag s)
      prepare ins fun xs => run s msg xs s

def parse? (config : Option (Library σ))
    (parameter : Source.Tokens → Except String ((String × Field) × Source.Tokens))
    (env : Source.Bindings) (events : List Event) (tokens : Source.Tokens) :
    Except String (Option (Endpoint σ × Source.Tokens)) := do
  let some lib := config | return none
  let name :: ts := tokens | return none
  if name == "view" then return none
  let .ok (ps,tail) := Source.arguments parameter ts | return none
  unless ps.any (fun p => p.2 == .scalar .int128) do return none
  fresh lib env [] name
  let "{" :: "require" :: flag :: "==" :: "false" :: ts := tail
    | throw "expected indexed action with entry guard"
  unless flag == lib.disabled do throw "expected registered pause flag"
  let mut ls : Locals := []
  for (x,t) in ps do
    fresh lib env ls x
    let kind ← match t with
      | .scalar .uint => pure Kind.amount
      | .scalar .int128 => pure Kind.key
      | _ => throw "expected index or amount"
    ls := ls ++ [(x,kind)]
  let (f,rest) ← body lib env events 48 {locals := ls} ts
  return some (endpoint name lib (ls.map Prod.snd) f,rest)
end Hence.DSL.Fixed.IndexedAction
