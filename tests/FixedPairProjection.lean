import Hence.IR.Auto.Batch.PairProjection

namespace Hence.Tests.PairProjection
structure Ledger where
  deposits : Nat
  permissions : Nat → Nat → Nat

def Independent (slots : Ledger → List Nat) (valid : Ledger → Prop)
    (measure : Ledger → Nat) : Prop :=
  ∀ z m, ∃ t, slots t = slots z ∧ t.permissions = m ∧
    (valid z → valid t) ∧ measure t = measure z

def slots (s : Ledger) := [s.deposits]
def valid (s : Ledger) := s.deposits < 2^256
def limit (s : Ledger) := s.permissions 3 7

example : Independent slots valid Ledger.deposits := by
  verify_pair_projection permissions

example : True := by
  fail_if_success
    have _ : Independent slots valid limit := by verify_pair_projection permissions
  fail_if_success
    have _ : Independent slots (fun z => limit z = 0) Ledger.deposits := by
      verify_pair_projection permissions
  fail_if_success
    have _ : Independent (fun z => [limit z]) valid Ledger.deposits := by
      verify_pair_projection permissions
  exact trivial
end Hence.Tests.PairProjection
