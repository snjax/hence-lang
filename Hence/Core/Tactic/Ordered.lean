import Hence.Core.Tactic.Distinct
import Lean

/-!
Tables that keep the order in which their keys arrived.

A hash table is traversed in the order of the hashes, and the hash of a term depends on the numbers in the names
of its variables. With `Std.HashMap`, one more command at the start of a file could change the order in which a
search looks at terms, and with it whether a proof is found within the effort. The engine uses these tables
instead, also where it never traverses them: tests/core_order.py refuses the others.
-/
namespace Hence.Core.Tactic
open Lean

namespace Ordered

/-- A finite map. A traversal sees the keys in the order of their first insertion. -/
structure Map (α β : Type) [BEq α] [Hashable α] where
  /-- The place of each key. -/
  places : Std.HashMap α Nat
  /-- What was inserted. An erased key leaves a gap. -/
  entries : Array (Option (α × β))

variable {α β γ : Type} [BEq α] [Hashable α]

namespace Map

instance : EmptyCollection (Map α β) := ⟨⟨{},#[]⟩⟩
instance : Inhabited (Map α β) := ⟨⟨{},#[]⟩⟩

def size (m : Map α β) : Nat := m.places.size
def isEmpty (m : Map α β) : Bool := m.places.isEmpty
def contains (m : Map α β) (a : α) : Bool := m.places.contains a

def get? (m : Map α β) (a : α) : Option β := do
  let some (_,b) := m.entries[← m.places[a]?]?.join | none
  return b

def getD (m : Map α β) (a : α) (b : β) : β := (m.get? a).getD b
def get! [Inhabited β] (m : Map α β) (a : α) : β := (m.get? a).get!

instance : GetElem? (Map α β) α β fun m a => (m.get? a).isSome where
  getElem m a h := (m.get? a).get h
  getElem? := get?

/-- A key that is there keeps its place and gets the new value. -/
def insert (m : Map α β) (a : α) (b : β) : Map α β :=
  let ⟨places,entries⟩ := m
  match places[a]? with
  | some i => {places, entries := entries.setIfInBounds i (some (a,b))}
  | none => {places := places.insert a entries.size, entries := entries.push (some (a,b))}

def insertIfNew (m : Map α β) (a : α) (b : β) : Map α β := if m.contains a then m else m.insert a b

def toArray (m : Map α β) : Array (α × β) := m.entries.filterMap id
def toList (m : Map α β) : List (α × β) := m.toArray.toList
def ofArray (xs : Array (α × β)) : Map α β := xs.foldl (fun m (a,b) => m.insert a b) ∅

private partial def trimmed (xs : Array (Option (α × β))) : Array (Option (α × β)) :=
  match xs.back? with
  | some none => trimmed xs.pop
  | _ => xs

def erase (m : Map α β) (a : α) : Map α β :=
  let ⟨places,entries⟩ := m
  match places[a]? with
  | none => {places, entries}
  | some i =>
    let m : Map α β := {places := places.erase a, entries := trimmed (entries.setIfInBounds i none)}
    if m.entries.size > 2*m.places.size+32 then ofArray m.toArray else m

def foldl (f : γ → α → β → γ) (init : γ) (m : Map α β) : γ :=
  m.entries.foldl (init := init) fun acc e => match e with | some (a,b) => f acc a b | none => acc
abbrev fold (f : γ → α → β → γ) (init : γ) (m : Map α β) : γ := m.foldl f init

def any (m : Map α β) (p : α → β → Bool) : Bool := m.entries.any fun e => e.any fun (a,b) => p a b
def all (m : Map α β) (p : α → β → Bool) : Bool := m.entries.all fun e => e.all fun (a,b) => p a b
def filter (p : α → β → Bool) (m : Map α β) : Map α β := ofArray (m.toArray.filter fun (a,b) => p a b)
def map (f : α → β → γ) (m : Map α β) : Map α γ := {places := m.places, entries := m.entries.map (·.map fun (a,b) => (a,f a b))}

instance {m : Type → Type} [Monad m] : ForIn m (Map α β) (α × β) := ⟨fun t init f => ForIn.forIn t.toArray init f⟩

end Map

/-- A finite set. A traversal sees the members in the order of their first insertion. -/
structure Set (α : Type) [BEq α] [Hashable α] where
  members : Map α Unit

namespace Set

instance : EmptyCollection (Set α) := ⟨⟨∅⟩⟩
instance : Inhabited (Set α) := ⟨∅⟩

def size (s : Set α) : Nat := s.members.size
def isEmpty (s : Set α) : Bool := s.members.isEmpty
def contains (s : Set α) (a : α) : Bool := s.members.contains a
def insert (s : Set α) (a : α) : Set α := if s.contains a then s else let ⟨ms⟩ := s; ⟨ms.insert a ()⟩
def erase (s : Set α) (a : α) : Set α := let ⟨ms⟩ := s; ⟨ms.erase a⟩
def toArray (s : Set α) : Array α := s.members.entries.filterMap (·.map (·.1))
def toList (s : Set α) : List α := s.toArray.toList
def foldl (f : γ → α → γ) (init : γ) (s : Set α) : γ := s.members.foldl (fun acc a _ => f acc a) init
abbrev fold (f : γ → α → γ) (init : γ) (s : Set α) : γ := s.foldl f init
def any (s : Set α) (p : α → Bool) : Bool := s.members.any fun a _ => p a
def all (s : Set α) (p : α → Bool) : Bool := s.members.all fun a _ => p a
def filter (p : α → Bool) (s : Set α) : Set α := ⟨s.members.filter fun a _ => p a⟩

instance {m : Type → Type} [Monad m] : ForIn m (Set α) α := ⟨fun t init f => ForIn.forIn t.toArray init f⟩

end Set
end Ordered

abbrev ExprMap (β : Type) := Ordered.Map Expr β
abbrev ExprSet := Ordered.Set Expr
/-- Lean's own `FVarIdMap` and `FVarIdSet` compare the hashes of the names. -/
abbrev VarMap (β : Type) := Ordered.Map FVarId β
abbrev VarSet := Ordered.Set FVarId

end Hence.Core.Tactic
