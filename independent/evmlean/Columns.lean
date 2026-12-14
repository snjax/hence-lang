import Lanes

open private FormalEVM.EVM.Keccak.theta
  FormalEVM.EVM.Keccak.chi
  FormalEVM.EVM.Keccak.laneMask
  FormalEVM.EVM.Keccak.lane
  FormalEVM.EVM.Keccak.rotate
  FormalEVM.EVM.Keccak.pack
  from FormalEVM.EVM.Keccak
open private Ethereum.Crypto.Keccak256.rotl
  Ethereum.Crypto.Keccak256.chi
  from Ethereum.Crypto.Keccak256

namespace FormalEVM.Bridge.Keccak
open Ethereum.Crypto.Keccak256 (Lanes)
open FormalEVM.EVM

/-- Column parity and diffusion, projected to one of the 25 lanes. -/
def parity (s x : Nat) :=
  cut s x ^^^ cut s (5+x) ^^^ cut s (10+x) ^^^ cut s (15+x) ^^^ cut s (20+x)

def delta (s x : Nat) :=
  parity s ((x+4)%5) ^^^ Ethereum.Crypto.Keccak256.rotl (parity s ((x+1)%5)) 1

theorem parityLimit (s x : Nat) : parity s x < 2^64 := by
  unfold parity
  repeat' first | apply Nat.xor_lt_two_pow | apply limit

theorem deltaLimit (s x : Nat) : delta s x < 2^64 := by
  exact Nat.xor_lt_two_pow (parityLimit _ _) (bound (parityLimit _ _) _)

private theorem repeatFive (s j : Nat) (h : j < 25) :
    let d := FormalEVM.EVM.Keccak.pack 5 (delta s)
    cut (s ^^^ d ^^^ (d <<< 320) ^^^ (d <<< 640) ^^^ (d <<< 960) ^^^ (d <<< 1280)) j =
      cut s j ^^^ delta s (j%5) := by
  dsimp only
  simp only [xor,show 320 = 64*5 from rfl,show 640 = 64*10 from rfl,show 960 = 64*15 from rfl,
    show 1280 = 64*20 from rfl,up,pack _ (deltaLimit _)]
  split_ifs <;> (first | omega | (simp only [Nat.xor_zero]; congr 2; omega))

theorem theta (s j : Nat) (h : j < 25) :
    cut (FormalEVM.EVM.Keccak.theta s) j = cut s j ^^^ delta s (j%5) := by
  have col (x : Nat) :
      FormalEVM.EVM.Keccak.lane (s ^^^ s >>> 320 ^^^ s >>> 640 ^^^ s >>> 960 ^^^ s >>> 1280) x 0 =
        parity s x := by
    simp only [lane,Nat.mul_zero,Nat.zero_add,show 320 = 64*5 from rfl,show 640 = 64*10 from rfl,
      show 960 = 64*15 from rfl,show 1280 = 64*20 from rfl,xor,down,parity]
  unfold FormalEVM.EVM.Keccak.theta
  simp only [col,rotate]
  exact repeatFive _ _ h

theorem chi (s j : Nat) (h : j < 25) :
    cut (FormalEVM.EVM.Keccak.chi s) j =
      Ethereum.Crypto.Keccak256.chi (cut s (5*(j/5)+j%5))
        (cut s (5*(j/5)+(j%5+1)%5)) (cut s (5*(j/5)+(j%5+2)%5)) := by
  unfold FormalEVM.EVM.Keccak.chi
  simp only [lane]
  rw [pack,ite_eq_left h]
  · rfl
  · intro i
    exact Nat.xor_lt_two_pow (limit _ _) (Nat.lt_of_le_of_lt Nat.and_le_right (limit _ _))

end FormalEVM.Bridge.Keccak
