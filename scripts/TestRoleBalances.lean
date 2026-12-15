import FormalEVM.IR.Auto.Batch.RoleBalances
import FormalEVM.DSL.Fixed.Peer
open FormalEVM DSL.Fixed DSL.Fixed.Peer IR.Auto.Batch.Timed.Calls

interface Asset {
  view balanceOf(address) : uint256
  external transfer(address, uint256) : bool
  external transferFrom(address, address, uint256) : bool
}

private def probe (pool a b : World.Address) (user n x y z dy : Nat) : Transcript :=
  [(⟨a.val,Asset.balanceOf,[pool.val]⟩,.returned [x]),
   (⟨b.val,Asset.balanceOf,[pool.val]⟩,.returned [y]),
   Sends.ack ⟨a.val,Asset.transferFrom,[user,pool.val,n]⟩,
   (⟨a.val,Asset.balanceOf,[pool.val]⟩,.returned [z]),
   Sends.ack ⟨b.val,Asset.transfer,[user,dy]⟩]

example (pool a b : World.Address) (user n x y z dy x₀ y₀ x₁ y₁ : Nat)
    (separate : a ≠ b) (other : user ≠ pool.val)
    (left : FlowBalance pool a pool.val (probe pool a b user n x y z dy) x₀ x₁)
    (right : FlowBalance pool b pool.val (probe pool a b user n x y z dy) y₀ y₁) :
    x = x₀ ∧ y = y₀ ∧ z = x + n ∧ x₁ = z ∧ y₁ + dy = y := by
  normalize_balances [probe,separate,Ne.symm separate,other] at left, right
  omega

-- A transfer to self counts both legs, and repeated calls and a caught
-- child failure do not lose the state at the next read.
private def repeated (pool t : World.Address) (u n m x : Nat) : Transcript :=
  [Sends.ack ⟨t.val,Asset.transferFrom,[u,pool.val,n]⟩,
   Sends.ack ⟨t.val,Asset.transfer,[pool.val,m]⟩,
   (⟨t.val,Asset.transfer,[u,n]⟩,.reverted),
   Sends.ack ⟨t.val,Asset.transferFrom,[u,pool.val,m]⟩,
   (⟨t.val,Asset.balanceOf,[pool.val]⟩,.returned [x])]

example (pool t : World.Address) (u n m x a b : Nat) (other : u ≠ pool.val)
    (h : FlowBalance pool t pool.val (repeated pool t u n m x) a b) :
    x = a + n + m ∧ b = x := by
  normalize_balances [repeated,other] at h
  omega

-- Negative controls. A stale answer after receiving n>0, or a forged
-- terminal balance after a paid transfer, contradicts the projection.
example (pool t : World.Address) (u n m a b : Nat) (other : u ≠ pool.val) (pos : 0 < n) :
    ¬ FlowBalance pool t pool.val (repeated pool t u n m a) a b := by
  intro h
  normalize_balances [repeated,other] at h
  omega

example (pool t : World.Address) (u n a : Nat) (other : u ≠ pool.val) (pos : 0 < n) :
    ¬ FlowBalance pool t pool.val [Sends.ack ⟨t.val,Asset.transfer,[u,n]⟩] a a := by
  intro h
  normalize_balances [other] at h
  omega

-- A successful child transfer in a reverting parent does not carry over.
example (pool t : World.Address) (u n a : Nat) (o : World.Execution.Outcome) (vs : List Visit)
    (observed : vs.map Visit.entryValue = [Sends.ack ⟨t.val,Asset.transfer,[u,n]⟩])
    (failed : o.exit.success = false)
    (line : BalanceSeries pool t pool.val a [o] [vs] a) (other : u ≠ pool.val) :
    balance o.pending t pool.val = a ∧ n ≤ a := by
  refine ⟨line.reverted failed,?_⟩
  cases line with
  | step within _ _ =>
    normalize_balances [observed,other] at within
    omega
