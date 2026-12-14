import Absorb
import Digest

open private FormalEVM.Bridge.Pure.decodeList from Encoding

namespace FormalEVM.Bridge.Keccak
open Ethereum (UInt256)
open FormalEVM.EVM

/-- Keccak-256 over arbitrary byte strings. -/
theorem digestAll (b : ByteArray) : (Ethereum.KEC b).data.toList =
    (write 32 (FormalEVM.EVM.Keccak.absorb (b.data.toList.length / 136) b.data.toList 0)).reverse := by
  rw [←digestEq,blocks _ _ _ rfl]
  unfold pad
  rw [ByteArray.length_toList]
  rfl

theorem agrees (b : ByteArray) :
    (Ethereum.UInt256.ofNat (Ethereum.fromByteArrayBigEndian (Ethereum.KEC b))).toNat =
      keccak b.data.toList := by
  rw [Ethereum.fromByteArrayBigEndian_eq,FormalEVM.Bridge.Pure.decodeList,digestAll,
    List.length_reverse,write_length]
  exact Ethereum.UInt256.toNat_ofNat_of_lt (read_lt 32 _)

theorem abi (signature : String) :
    ((Ethereum.UInt256.ofNat (Ethereum.fromByteArrayBigEndian (Ethereum.KEC signature.toUTF8))).toNat
      >>> 224) = methodID signature := by
  rw [agrees,methodID,ByteArray.toList_eq_data_toList]

/-- The opcode bridge for the fixed memory slices used by this token. -/
theorem verified : Slots.Hash64 := fun b _ => agrees b

end FormalEVM.Bridge.Keccak
