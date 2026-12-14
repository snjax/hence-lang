import ir.Ops

namespace Proof.Wide
open Dispatch (M flag)
set_option maxHeartbeats 2000000

-- MULMOD modulo 2^256-1 returns the sum of the two limbs modulo 2^256-1.
def high (n : Nat) :=
  let mm := n % (M-1)
  let lo := n % M
  AMM.sub (AMM.sub mm lo) (flag (mm < lo))

theorem splitWord (n : Nat) (h : n < (M-1)^2) : high n = n/M := by
  have fold : n % (M-1) = (n%M + n/M) % (M-1) := by
    have eq : n = (n%M + n/M) + (M-1)*(n/M) := by
      unfold M
      omega
    conv => lhs; rw [eq, Nat.add_mul_mod_self_left]
  unfold high AMM.sub
  rw [fold]
  unfold flag M at *
  dsimp only
  split <;> omega

def less (x y : Nat) :=
  flag (high x < high y) + flag (high x = high y) * flag (x%M < y%M)

theorem lessExact (x y : Nat) (hx : x < (M-1)^2) (hy : y < (M-1)^2) :
    less x y = flag (x < y) := by
  unfold less
  rw [splitWord _ hx,splitWord _ hy]
  unfold flag M
  repeat' first | split | omega

end Proof.Wide
