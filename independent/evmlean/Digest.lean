import Permute

open private Ethereum.Crypto.Keccak256.laneBytes
  from Ethereum.Crypto.Keccak256

namespace FormalEVM.Bridge.Keccak
open Ethereum.Crypto.Keccak256 (Lanes)
open FormalEVM.EVM

private theorem dropHigh (s k : Nat) (h : k < 8) :
    (s % 2^64) / 2^(8*k) % 256 = s / 2^(8*k) % 256 := by
  have choices : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem byte (s j k : Nat) (h : k < 8) :
    ((cut s j) >>> (8*k)).toUInt8 = UInt8.ofNat (s / 256^(8*j+k)) := by
  apply UInt8.toNat_inj.mp
  change ((cut s j) >>> (8*k)) % 256 = (s / 256^(8*j+k)) % 256
  rw [cut,Nat.shiftRight_eq_div_pow,dropHigh _ _ h,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,
    ←Nat.pow_add,show 64*j+8*k=8*(8*j+k) by omega,Nat.pow_mul]

private theorem bytes (s j : Nat) : Ethereum.Crypto.Keccak256.laneBytes (cut s j) =
    [UInt8.ofNat (s/256^(8*j+0)),
     UInt8.ofNat (s/256^(8*j+1)),
     UInt8.ofNat (s/256^(8*j+2)),
     UInt8.ofNat (s/256^(8*j+3)),
     UInt8.ofNat (s/256^(8*j+4)),
     UInt8.ofNat (s/256^(8*j+5)),
     UInt8.ofNat (s/256^(8*j+6)),
     UInt8.ofNat (s/256^(8*j+7))] := by
  unfold Ethereum.Crypto.Keccak256.laneBytes
  refine congrArg₂ List.cons ?_ ?_
  · simpa only [Nat.mul_zero,Nat.shiftRight_zero] using byte s j 0 (by decide)
  refine congrArg₂ List.cons ?_ ?_
  · exact byte s j 1 (by decide)
  refine congrArg₂ List.cons ?_ ?_
  · exact byte s j 2 (by decide)
  refine congrArg₂ List.cons ?_ ?_
  · exact byte s j 3 (by decide)
  refine congrArg₂ List.cons ?_ ?_
  · exact byte s j 4 (by decide)
  refine congrArg₂ List.cons ?_ ?_
  · exact byte s j 5 (by decide)
  refine congrArg₂ List.cons ?_ ?_
  · exact byte s j 6 (by decide)
  refine congrArg₂ List.cons ?_ ?_
  · exact byte s j 7 (by decide)
  rfl

def digest (a : Lanes) : Bytes :=
  Ethereum.Crypto.Keccak256.laneBytes a.a0 ++ Ethereum.Crypto.Keccak256.laneBytes a.a1 ++ Ethereum.Crypto.Keccak256.laneBytes a.a2 ++ Ethereum.Crypto.Keccak256.laneBytes a.a3

theorem digestEq (s : Nat) :
    digest (project s) = (write 32 s).reverse := by
  simp only [digest,project,bytes]
  rfl

end FormalEVM.Bridge.Keccak
