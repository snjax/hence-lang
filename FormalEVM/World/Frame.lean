/- Call frames and rollback. S is the full reversible journal, including logs,
   storage and transient writes. Observations and gas are outside that journal.
   Fork-specific charging and rejection belong to the instantiating machine. -/
namespace FormalEVM.World

abbrev Address := Fin (2^160)
abbrev Bytes := List UInt8

structure Frame where
  owner : Address
  codeAt : Address
  sender : Address
  value : Nat
  data : Bytes
  gas : Nat
  readOnly : Bool
  deriving DecidableEq, Repr

inductive Kind where
  | call (value : Nat)
  | staticCall
  | delegateCall
  deriving DecidableEq, Repr

/-- A missing child here is a forbidden instruction in the parent frame.
    Pre-entry failures such as insufficient funds have their own outcome. -/
def Frame.child (p : Frame) (k : Kind) (to : Address) (args : Bytes) (gas : Nat) :
    Option Frame :=
  match k with
  | .call n =>
      if p.readOnly && n != 0 then none
      else some ⟨to, to, p.owner, n, args, gas, p.readOnly⟩
  | .staticCall => some ⟨to, to, p.owner, 0, args, gas, true⟩
  | .delegateCall => some ⟨p.owner, to, p.sender, p.value, args, gas, p.readOnly⟩

theorem Frame.static_transitive {p c : Frame} {k to args gas}
    (h : p.child k to args gas = some c) (ro : p.readOnly = true) :
    c.readOnly = true := by
  cases k <;> simp only [child, ro] at h
  · split at h <;> cases h
    rfl
  · cases h; rfl
  · cases h; rfl

theorem Frame.delegate_context {p c : Frame} {to args gas}
    (h : p.child .delegateCall to args gas = some c) :
    c.owner = p.owner ∧ c.sender = p.sender ∧ c.value = p.value ∧ c.codeAt = to := by
  cases h
  exact ⟨rfl, rfl, rfl, rfl⟩

inductive Exit where
  | returned (data : Bytes)
  | reverted (data : Bytes)
  | exception
  | refused
  deriving DecidableEq, Repr

def Exit.success : Exit → Bool
  | .returned _ => true
  | _ => false

structure Attempt (S O : Type) where
  pending : S
  exit : Exit
  gasLeft : Nat
  observed : List O

variable {S O : Type}

/-- Reverting a frame also reverts successful descendants in its journal. -/
def Attempt.finish (a : Attempt S O) (entry : S) : S :=
  if a.exit.success then a.pending else entry

theorem Attempt.rollback (a : Attempt S O) (entry : S) (fail : a.exit.success = false) :
    a.finish entry = entry := by simp [finish, fail]

/-- A parent that ends immediately after the child. Both levels of
    observations survive, even if one or both levels roll back. -/
def Attempt.wrap (a : Attempt S O) (prior : S) (earlier : List O) (e : Exit) (left : Nat) :
    Attempt S O := ⟨a.finish prior, e, left, earlier ++ a.observed⟩

theorem Attempt.nested (a : Attempt S O) (entry prior : S) (earlier : List O)
    (e : Exit) (left : Nat) :
    (a.wrap prior earlier e left).finish entry =
      (if e.success then (if a.exit.success then a.pending else prior) else entry) ∧
    (a.wrap prior earlier e left).observed = earlier ++ a.observed := ⟨rfl, rfl⟩

/-- An instantiation fixes the actual fork model and its extraction of code.
    run is indexed by the literal code fetched at the moment of the call. -/
structure Machine (S O : Type) where
  code : S → Address → Bytes
  run : Bytes → S → Frame → Attempt S O → Prop

abbrev Rule (S O : Type) := S → Frame → Attempt S O → Prop
abbrev Domain (S : Type) := S → Frame → Prop

def Machine.step (m : Machine S O) : Rule S O :=
  fun s f => m.run (m.code s f.codeAt) s f

end FormalEVM.World
