import FormalEVM.IR.Auto.Batch.AddressTail
import FormalEVM.World.Frame

namespace FormalEVM.IR.Auto.Batch.AddressTail
open FrameProof

/- The lifter emits a modular ADD. Canonicalize either stack order only
   after proving that the full range of address keys fits. Use the literal
   2^256 - 2^160 since replay suppresses reduction of powers. -/
theorem index (k : Nat) (a : World.Address) (h : k ≤ 0xffffffffffffffffffffffff0000000000000000000000000000000000000000) :
    (k + a.val) % 2^256 = k + a.val := by
  have := a.isLt
  apply Nat.mod_eq_of_lt
  omega

theorem indexR (k : Nat) (a : World.Address) (h : k ≤ 0xffffffffffffffffffffffff0000000000000000000000000000000000000000) :
    (a.val + k) % 2^256 = k + a.val := by
  rw [Nat.add_comm, index k a h]

-- Replay expands modulus before it normalizes membership.
theorem limits (xs : List Nat) (f : Nat → Nat) : (∀ x ∈ encode xs f, x < 2^256) ↔
    (∀ x ∈ xs, x < 2^256) ∧ ∀ k, k < 2^160 → f k < 2^256 := allWords xs f

theorem writeR (xs : List Nat) (f : Nat → Nat) (k base v : Nat) (h : base = xs.length) :
    (encode xs f).set (k + base) v = encode xs (assign f k v) := by
  rw [Nat.add_comm, write xs f k v h]

end FormalEVM.IR.Auto.Batch.AddressTail
