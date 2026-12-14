import FormalEVM.DSL.Fixed.Protocol

namespace FormalEVM.IR.Auto.Surface
open DSL.Fixed

/-- The storage projection is part of the specification. It is independent
of the lifter. Its equality to the declared endpoints is checked separately. -/
structure FieldRead (σ : Type) where
  name : String
  slot : Nat
  kind : Atom
  count : Option Nat
  get : σ → Nat → Nat

variable {σ : Type}

def scalar (name : String) (slot : Nat) (kind : Atom) (get : σ → Nat) : FieldRead σ :=
  ⟨name,slot,kind,none,fun a _ => get a⟩
def array (name : String) (slot n : Nat) (kind : Atom) (get : σ → Nat → Nat) : FieldRead σ :=
  ⟨name,slot,kind,some n,get⟩

def scalarQuery (name : String) (kind : Atom) (get : σ → Nat) :=
  query name [] kind fun a _ => show Flow Nat from pure (get a)

def arrayQuery (name : String) (n : Nat) (kind : Atom) (get : σ → Nat → Nat) :=
  query name [.scalar .uint] kind fun a _ k => show Flow Nat from do
    require (k < n)
    return get a k

def FieldRead.endpoint (r : FieldRead σ) : Endpoint σ :=
  match r.count with
  | none => scalarQuery r.name r.kind (fun a => r.get a 0)
  | some n => arrayQuery r.name n r.kind r.get

end FormalEVM.IR.Auto.Surface
