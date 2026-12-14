import Columns
import Rotation

open private FormalEVM.EVM.Keccak.theta
  FormalEVM.EVM.Keccak.rhoPi
  FormalEVM.EVM.Keccak.chi
  from FormalEVM.EVM.Keccak
open private Ethereum.Crypto.Keccak256.chi
  from Ethereum.Crypto.Keccak256

namespace FormalEVM.Bridge.Keccak
open Ethereum.Crypto.Keccak256 (Lanes)
open FormalEVM.EVM

def project (s : Nat) : Lanes :=
  ⟨cut s 0, cut s 1, cut s 2, cut s 3, cut s 4,
   cut s 5, cut s 6, cut s 7, cut s 8, cut s 9,
   cut s 10, cut s 11, cut s 12, cut s 13, cut s 14,
   cut s 15, cut s 16, cut s 17, cut s 18, cut s 19,
   cut s 20, cut s 21, cut s 22, cut s 23, cut s 24⟩

def before (s j : Nat) := cut s j ^^^ delta s (j%5)

def row (s j : Nat) :=
  Ethereum.Crypto.Keccak256.chi (turned (before s) (5*(j/5)+j%5))
    (turned (before s) (5*(j/5)+(j%5+1)%5)) (turned (before s) (5*(j/5)+(j%5+2)%5))

theorem rowEq (s j : Nat) (h : j < 25) :
    cut (FormalEVM.EVM.Keccak.chi (FormalEVM.EVM.Keccak.rhoPi (FormalEVM.EVM.Keccak.theta s))) j = row s j := by
  have turn := fun j => turns (FormalEVM.EVM.Keccak.theta s) j (before s) (theta s)
  rw [chi _ _ h,turn,turn,turn]
  rfl

def round (s rc : Nat) := FormalEVM.EVM.Keccak.chi (FormalEVM.EVM.Keccak.rhoPi (FormalEVM.EVM.Keccak.theta s)) ^^^ rc

theorem one (s rc j : Nat) (smallRC : rc < 2^64) (h : j < 25) :
    cut (round s rc) j = if j=0 then row s j ^^^ rc else row s j := by
  rw [round,xor,small smallRC,rowEq _ _ h]
  split <;> simp

set_option maxHeartbeats 3000000 in
theorem projectRound (s rc : Nat) (h : rc < 2^64) :
    project (round s rc) = (project s).round rc := by
  unfold project
  rw [one s rc 0 h (by decide), one s rc 1 h (by decide), one s rc 2 h (by decide), one s rc 3 h (by decide), one s rc 4 h (by decide),
    one s rc 5 h (by decide), one s rc 6 h (by decide), one s rc 7 h (by decide), one s rc 8 h (by decide), one s rc 9 h (by decide),
    one s rc 10 h (by decide), one s rc 11 h (by decide), one s rc 12 h (by decide), one s rc 13 h (by decide), one s rc 14 h (by decide),
    one s rc 15 h (by decide), one s rc 16 h (by decide), one s rc 17 h (by decide), one s rc 18 h (by decide), one s rc 19 h (by decide),
    one s rc 20 h (by decide), one s rc 21 h (by decide), one s rc 22 h (by decide), one s rc 23 h (by decide), one s rc 24 h (by decide)]
  rfl

end FormalEVM.Bridge.Keccak
