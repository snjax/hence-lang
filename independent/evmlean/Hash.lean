import Absorb
import Digest

open private FormalEVM.Bridge.Pure.decodeList from Encoding

namespace FormalEVM.Bridge.Keccak
open Ethereum (UInt256)
open FormalEVM.EVM

/-- Every 64-byte preimage, including arbitrary noncanonical memory contents. -/
theorem bytes64 (b : ByteArray) (size : b.size = 64) :
    (Ethereum.KEC b).data.toList =
      (write 32 (FormalEVM.EVM.Keccak.absorb (b.data.toList.length / 136) b.data.toList 0)).reverse := by
  rw [←digestEq,absorb _ size]
  rfl

/-- Unconditional agreement of both digest algorithms at the token's hash length. -/
theorem verified : Slots.Hash64 := by
  intro b size
  rw [Ethereum.fromByteArrayBigEndian_eq,FormalEVM.Bridge.Pure.decodeList,bytes64 _ size,List.length_reverse,write_length]
  exact UInt256.toNat_ofNat_of_lt (read_lt 32 _)

end FormalEVM.Bridge.Keccak
