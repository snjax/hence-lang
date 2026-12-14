import FormalEVM.EVM.Keccak

/-! Address of a contract created by a transaction, before incrementing the
    sender's nonce. The deployment proof must still establish vacancy, gas and
    successful execution of initcode. This module covers the address only.

    https://github.com/ethereum/execution-specs/blob/master/src/ethereum/forks/cancun/utils/address.py
    https://ethereum.org/developers/docs/data-structures-and-encoding/rlp/
    https://eips.ethereum.org/EIPS/eip-2681
-/

namespace FormalEVM.EVM.Create

private def width (n : Nat) :=
  if n < 256 then 1 else if n < 256^2 then 2 else if n < 256^3 then 3
  else if n < 256^4 then 4 else if n < 256^5 then 5 else if n < 256^6 then 6
  else if n < 256^7 then 7 else 8

def nonce (n : Nat) : Bytes :=
  if n = 0 then [0x80]
  else if n < 128 then [UInt8.ofNat n]
  else UInt8.ofNat (128 + width n) :: write (width n) n

def payload (sender : Fin (2^160)) (n : Nat) : Bytes :=
  0x94 :: (write 20 sender.val ++ nonce n)

def input (sender : Fin (2^160)) (n : Nat) : Bytes :=
  let xs := payload sender n
  UInt8.ofNat (192 + xs.length) :: xs

def address (sender : Fin (2^160)) (n : Nat) : Fin (2^160) :=
  ⟨keccak (input sender n) % 2^160, Nat.mod_lt _ (by decide)⟩

/-- Only the short string and short list variants of RLP are needed. -/
def Canonical (n : Nat) (bs : Bytes) : Prop :=
  (n = 0 ∧ bs = [0x80]) ∨
  (0 < n ∧ n < 128 ∧ bs = [UInt8.ofNat n]) ∨
  (128 ≤ n ∧ ∃ k, 1 ≤ k ∧ k ≤ 8 ∧ 256^(k-1) ≤ n ∧ n < 256^k ∧
    bs = UInt8.ofNat (128+k) :: write k n ∧ read k (write k n) = n)

private theorem minimal {n : Nat} (bound : n < 2^64) (pos : 128 ≤ n) :
    1 ≤ width n ∧ width n ≤ 8 ∧ 256^(width n-1) ≤ n ∧ n < 256^width n := by
  unfold width
  repeat' first | split | omega

theorem canonical {n : Nat} (bound : n < 2^64) : Canonical n (nonce n) := by
  unfold nonce
  split
  · exact .inl ⟨by assumption, rfl⟩
  split
  · exact .inr (.inl ⟨by omega, by assumption, rfl⟩)
  have pos : 128 ≤ n := by omega
  obtain ⟨a,b,c,d⟩ := minimal bound pos
  exact .inr (.inr ⟨pos,_,a,b,c,d,rfl,(read_write _ _).trans (Nat.mod_eq_of_lt d)⟩)

theorem short (sender : Fin (2^160)) {n : Nat} (bound : n < 2^64) :
    22 ≤ (payload sender n).length ∧ (payload sender n).length ≤ 30 ∧
    read 20 (write 20 sender.val) = sender.val ∧ Canonical n (nonce n) := by
  have ok := canonical bound
  have bytes : 1 ≤ (nonce n).length ∧ (nonce n).length ≤ 9 := by
    rcases ok with ⟨_,h⟩|⟨_,_,h⟩|⟨_,k,low,high,_,_,h,_⟩
    · simp [h]
    · simp [h]
    · simp only [h,List.length_cons,write_length]; omega
  refine ⟨?_,?_,(read_write _ _).trans (Nat.mod_eq_of_lt sender.isLt),ok⟩ <;>
    simp only [payload,List.length_cons,List.length_append,write_length] <;> omega

/-- The three transactions to deploy two implementations and their proxy.
    Each address is computed from the same sender and the correct nonce. -/
def Sequence (sender : Fin (2^160)) (start : Nat) (a b c : Fin (2^160)) : Prop :=
  start + 3 ≤ 2^64 - 1 ∧
  address sender start = a ∧ address sender (start+1) = b ∧ address sender (start+2) = c ∧
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ sender ≠ a ∧ sender ≠ b ∧ sender ≠ c ∧
  10 < a.val ∧ 10 < b.val ∧ 10 < c.val

end FormalEVM.EVM.Create
