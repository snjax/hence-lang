import FormalEVM.DSL.ThreePool.Math

open FormalEVM DSL.ThreePool.Math

-- This state witnesses that the one-unit upper bound is tight.
def reserves : Triple := ⟨7*10^21, 7*10^9, 7*10^9⟩
#guard getDy reserves 2000 4000000 0 1 (10^18) == some 999600
#guard exchange reserves 2000 4000000 5000000000 0 1 (10^18) == some (999599, 199)

def chargePart (pre : Nat → Option Nat) (x fee : Nat) : Option Nat := do
  let y ← pre x
  DSL.Checked.div (← DSL.Checked.mul y fee) 1000

def receivePart (pre : Nat → Option Nat) (x fee : Nat) : Option Nat := do
  let y ← pre x
  DSL.Checked.sub y (← chargePart pre x fee)

def increase (x y : Nat) : Option Nat := DSL.Checked.add x y

def raises : Prop :=
  ∀ x y z, increase x y = some z → z < 2^256 ∧ x ≤ z

-- Opaque functions may fail. Successful paths must still agree on their value.
def splitFee : Prop :=
  ∀ (pre : Nat → Option Nat) (x fee net cost total : Nat),
    pre x = some total →
    chargePart pre x fee = some cost →
    receivePart pre x fee = some net →
    net + cost = total

def rectangle (x y : Nat) : Option Nat := DSL.Checked.mul x y

def area : Prop :=
  ∀ x y a, 2 ≤ y → rectangle x y = some a → 2*x ≤ a
