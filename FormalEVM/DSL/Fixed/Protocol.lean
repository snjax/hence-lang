import FormalEVM.DSL.Fixed.Core

namespace FormalEVM.DSL.Fixed

structure Context where
  sender : Nat
  self : Nat
  time : Nat
  deriving Repr, DecidableEq

structure Request where
  target : Nat
  method : Header
  args : List Nat
  deriving Repr, DecidableEq

inductive Reply where
  | reverted
  | malformed
  | returned (words : List Nat)
  deriving Repr, DecidableEq

/-- Only atomic transitions. Pending calls expose no provisional state.
    A callback-enabled protocol must use an explicit open section. -/
inductive Flow (α : Type) where
  | fail
  | reason (message : String)
  | done (value : α)
  | call (req : Request) (resume : Reply → Flow α)

def Flow.bind {α β : Type} (m : Flow α) (f : α → Flow β) : Flow β :=
  match m with
  | .fail => .fail
  | .reason m => .reason m
  | .done x => f x
  | .call req k => .call req fun r => (k r).bind f

instance : Monad Flow where
  pure := .done
  bind := Flow.bind

instance : MonadLift Option Flow where
  monadLift
    | none => .fail
    | some x => .done x

def require (p : Prop) [Decidable p] : Flow Unit :=
  if p then .done () else .fail

def insist (p : Prop) [Decidable p] (message : String) : Flow Unit :=
  if p then .done () else .reason message

structure Log where
  event : Event
  values : List Nat
  deriving Repr, DecidableEq

def Log.valid (l : Log) (events : List Event) : Bool :=
  events.contains l.event && accepts (l.event.inputs.flatMap (·.1.layout)) l.values

structure Result (σ : Type) where
  state : σ
  values : List Nat := []
  logs : List Log := []

abbrev Atom.Denote : Atom → Type
  | .int128 => Int
  | .bool => Bool
  | _ => Nat

def Atom.decode : (t : Atom) → Nat → t.Denote
  | .int128, n => signed n
  | .bool, n => n == 1
  | .address, n => n
  | .uint, n => n

abbrev Field.Denote : Field → Type
  | .scalar t => t.Denote
  | .vector t n => Vector t.Denote n

def Field.decode : (t : Field) → List Nat → t.Denote
  | .scalar t, xs => t.decode (xs.headD 0)
  | .vector t n, xs => Vector.ofFn fun i : Fin n => t.decode (xs[i.val]?.getD 0)

def Args : List Field → Type → Type
  | [], α => α
  | t :: ts, α => t.Denote → Args ts α

def applyArgs {α : Type} : (ts : List Field) → Args ts α → List Nat → α
  | [], f, _ => f
  | t :: ts, f, xs => applyArgs ts (f (t.decode xs)) (xs.drop t.layout.length)

structure Endpoint (σ : Type) where
  header : Header
  body : σ → Context → List Nat → Flow (Result σ)

variable {σ : Type}

def Endpoint.admit (d : Endpoint σ) (s : σ) (c : Context) (xs : List Nat) :=
  if d.header.accepts xs then d.body s c xs else .fail

def query (name : String) (inputs : List Field) (output : Atom)
    (f : σ → Context → Args inputs (Flow Nat)) : Endpoint σ :=
  ⟨⟨name,inputs,[.scalar output],true⟩,fun s c xs => do
    let value ← applyArgs inputs (f s c) xs
    require (output.accepts value = true)
    return {state := s, values := [value]}⟩

def action (name : String) (inputs : List Field)
    (f : σ → Context → Args inputs (Flow (Result σ))) : Endpoint σ :=
  ⟨⟨name,inputs,[],false⟩,fun s c xs => applyArgs inputs (f s c) xs⟩

/-- The bool on a local writer is a success acknowledgement. Failed
transitions still revert. The return word is part of the source model. -/
def ackAction (name : String) (inputs : List Field)
    (f : σ → Context → Args inputs (Flow (Result σ))) : Endpoint σ :=
  ⟨⟨name,inputs,[.scalar .bool],false⟩,fun s c xs => do
    let result ← applyArgs inputs (f s c) xs
    return {result with values := [1]}⟩

structure Constructor (σ : Type) where
  inputs : List Field
  init : Context → List Nat → Flow σ

def boot (inputs : List Field) (f : Context → Args inputs (Flow σ)) : Constructor σ :=
  ⟨inputs, fun c xs =>
    if accepts (inputs.flatMap Field.layout) xs then applyArgs inputs (f c) xs else .fail⟩

end FormalEVM.DSL.Fixed
