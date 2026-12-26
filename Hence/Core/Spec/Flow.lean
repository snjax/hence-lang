import Hence.Core.Spec.Syntax

/-!
What a method may do. A flow ends, fails or asks another contract something
and continues with the answer. It never mentions how any of this is computed.
-/
namespace Hence.Core.Spec

/-- The value of every table at every key. -/
abbrev State := String → List Nat → Nat

def State.empty : State := fun _ _ => 0

structure Ctx where
  sender : Nat
  self : Nat
  value : Nat := 0
  balance : Nat := 0
  time : Nat := 0
  deriving Repr, DecidableEq

def Ctx.get (c : Ctx) : Ambient → Nat
  | .sender => c.sender
  | .self => c.self
  | .value => c.value
  | .balance => c.balance
  | .time => c.time

/-- Data returned with a failure. With `invalid` there is none, and the gas is lost. -/
inductive Failure where
  | empty
  | invalid
  | text (message : String)
  | error (name : String) (args : List Nat)
  /-- Exactly these bytes. Another contract failed with them, and the method passes them on. -/
  | passed (data : List UInt8)
  deriving Repr, DecidableEq

structure Log where
  event : String
  args : List Nat
  deriving Repr, DecidableEq

structure Outcome where
  state : State
  values : List Nat := []
  logs : List Log := []

inductive Request where
  | call (target value : Nat) (method : Signature) (args : List Nat) (trust : Trust)
  /-- Ether without calldata. With `gas`, the code names at most this much gas for the other contract, which gets the
      stipend besides. Without it, the other contract gets all gas that the machine lets go. -/
  | send (target value : Nat) (gas : Option Nat)
  | create (contract : String) (inputs : List Slot) (args : List Nat) (value : Nat)
  deriving Repr, DecidableEq

/-- `failed` covers a reverted call, a method call to an address without code
    and return data that does not match the ABI. `data` is what the other contract
    said when it reverted, and empty in all other cases. -/
inductive Reply where
  | failed (data : List UInt8)
  | returned (values : List Nat)
  deriving Repr, DecidableEq

/-- What the other contract said when it failed. -/
def Reply.said : Reply → List UInt8
  | .failed data => data
  | .returned _ => []

def Reply.Fails : Reply → Prop
  | .failed _ => True
  | .returned _ => False

instance : (r : Reply) → Decidable r.Fails
  | .failed _ => .isTrue trivial
  | .returned _ => .isFalse id

/-- The state other contracts may observe during a call, and the methods they
    may enter. Without a window every entry is rejected. -/
structure Window where
  state : State
  methods : List String

inductive Flow where
  | done (result : Outcome)
  | fail (why : Failure)
  /-- The specification is contradictory or ambiguous here. No execution
      conforms to it, so a package with a reachable `stuck` is never certified. -/
  | stuck
  /-- `resume` receives the state after the call. It is the state before the
      call unless a window was open. -/
  | call (request : Request) (window : Option Window) (resume : State → Reply → Flow)

/-- One answered request. `state` is the storage when the call returned. -/
structure Exchange where
  request : Request
  reply : Reply
  state : State

/-- The rest of a flow after the given calls. -/
def Flow.after : Flow → List Exchange → Option Flow
  | f, [] => some f
  | .call q _ k, x :: xs =>
    if q = x.request then (k x.state x.reply).after xs else none
  | _, _ :: _ => none

/-- The flow fails with this reason whatever the other contracts answer. -/
inductive Flow.Fails (why : Failure) : Flow → Prop
  | now : Fails why (.fail why)
  | later {q w k} (all : ∀ s r, Fails why (k s r)) : Fails why (.call q w k)

/-- Nobody is at the address that the flow calls next, as far as `gone` knows, and the flow fails with this reason if this
    call fails without data. That is the answer of an address without code, see `Reply`. -/
def Flow.Deserts (gone : Nat → Prop) (why : Failure) : Flow → Prop
  | .call (.call target _ _ _ _) _ k => gone target ∧ ∀ s, (k s (.failed [])).Fails why
  | _ => False

theorem Flow.Deserts.nowhere {why : Failure} {f : Flow} : ¬ f.Deserts (fun _ => False) why := by
  unfold Flow.Deserts; split
  · exact fun h => h.1
  · exact id

theorem Flow.Deserts.mono {gone gone' : Nat → Prop} (more : ∀ t, gone t → gone' t) {why : Failure} {f : Flow}
    (h : f.Deserts gone why) : f.Deserts gone' why := by
  unfold Flow.Deserts at h ⊢
  split at h
  · exact ⟨more _ h.1,h.2⟩
  · exact h.elim

inductive Ending where
  | success (result : Outcome)
  | failure (why : Failure)

/-- The endings a flow permits after the calls that were actually made. A
    failure undoes everything, so it may come earlier or later than in the text
    of the specification, but only if it is certain and has the same reason.
    Running out of gas is a separate matter and is not described here. -/
def Flow.Permits (f : Flow) (calls : List Exchange) : Ending → Prop
  | .success r => ∃ g, f.after calls = some g ∧ g = .done r
  | .failure w => ∃ n g, f.after (calls.take n) = some g ∧ g.Fails w

theorem Flow.Permits.success_unique {f : Flow} {calls : List Exchange} {a b : Outcome}
    (ha : f.Permits calls (.success a)) (hb : f.Permits calls (.success b)) : a = b := by
  obtain ⟨g,hg,rfl⟩ := ha
  obtain ⟨h,hh,rfl⟩ := hb
  rw [hg] at hh
  cases hh
  rfl

end Hence.Core.Spec
