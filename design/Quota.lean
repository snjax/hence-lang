import Traces

/- The entire protocol example. All user quantities are naturals.
   A typed call already has its current sender. This is not an ABI decoder. -/
namespace Quota

structure Account where
  key : Fin (2^160)
  deriving DecidableEq

abbrev Map := Account → Nat
def cap : Nat := 10^24
def zero : Map := fun _ => 0
def assign (m : Map) (a : Account) (n : Nat) : Map :=
  fun b => if b = a then n else m b

structure Ledger where
  limit : Map
  used : Map

inductive State
  | v1 (limit : Map)
  | v2 (book : Ledger)

def Valid : State → Prop
  | .v1 m => ∀ a, m a ≤ cap
  | .v2 b => (∀ a, b.limit a ≤ cap) ∧ ∀ a, b.used a ≤ b.limit a

-- The migration policy is stronger than validity of the target ledger.
def Carry (m : Map) (b : Ledger) : Prop :=
  (∀ a, b.limit a = m a) ∧ ∀ a, b.used a = 0

def extend (m : Map) : Ledger := ⟨m, zero⟩

inductive Op
  | setLimit (who : Account) (amount : Nat)
  | upgrade
  | consume (amount : Nat)
  | available (who : Account)

structure Request where
  sender : Account
  op : Op

inductive Reply
  | ok
  | denied
  | amount (n : Nat)

abbrev Event := Request × Reply

-- V1 configures quotas. Upgrading freezes them and enables spending in V2.
def step (admin : Account) (s : State) (i : Request) : State × Reply :=
  match s, i.op with
  | .v1 m, .setLimit a n =>
      if i.sender = admin ∧ n ≤ cap then (.v1 (assign m a n), .ok) else (s, .denied)
  | .v1 m, .upgrade =>
      if i.sender = admin then (.v2 (extend m), .ok) else (s, .denied)
  | .v2 b, .consume n =>
      let total := b.used i.sender + n
      if total ≤ b.limit i.sender then
        (.v2 { b with used := assign b.used i.sender total }, .ok)
      else (s, .denied)
  | .v1 m, .available a => (s, .amount (m a))
  | .v2 b, .available a => (s, .amount (b.limit a - b.used a))
  | _, _ => (s, .denied)

def spec (admin : Account) := Blueprint.machine (.v1 zero) (step admin)

end Quota
