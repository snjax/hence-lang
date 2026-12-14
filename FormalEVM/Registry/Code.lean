import FormalEVM.DSL.Registry
import FormalEVM.Proof.LibraryPaths
import FormalEVM.Proof.Steps

namespace FormalEVM.Registry
open EVM
set_option maxRecDepth 10000

/-- Unrolled write 20 avoids normalizing repeated list appends during opcode checks. -/
private def link20 (n : Nat) (tail : Bytes) : Bytes :=
  UInt8.ofNat (n / 256^19) :: UInt8.ofNat (n / 256^18) :: UInt8.ofNat (n / 256^17) ::
  UInt8.ofNat (n / 256^16) :: UInt8.ofNat (n / 256^15) :: UInt8.ofNat (n / 256^14) ::
  UInt8.ofNat (n / 256^13) :: UInt8.ofNat (n / 256^12) :: UInt8.ofNat (n / 256^11) ::
  UInt8.ofNat (n / 256^10) :: UInt8.ofNat (n / 256^9) :: UInt8.ofNat (n / 256^8) ::
  UInt8.ofNat (n / 256^7) :: UInt8.ofNat (n / 256^6) :: UInt8.ofNat (n / 256^5) ::
  UInt8.ofNat (n / 256^4) :: UInt8.ofNat (n / 256^3) :: UInt8.ofNat (n / 256^2) ::
  UInt8.ofNat (n / 256^1) :: UInt8.ofNat (n / 256^0) :: tail

private theorem link20_eq (n : Nat) (tail : Bytes) : link20 n tail = write 20 n ++ tail := rfl

def Config.runtime (c : Config) : EVM.Bytes :=
  0x60::4::0x35::0x80::0x60::160::0x1c::0x60::36::0x36::0x10::0x17::0x34::0x17::0x60::163::0x57::0x80::0x73::
  link20 c.tokenA.val (0x14::0x73::link20 c.poolA.val (0x02::0x90::0x73::
  link20 c.tokenB.val (0x14::0x73::link20 c.poolB.val
  [0x02,0x17,0x5f,0x35,0x60,224,0x1c,0x80,0x63,6,0xf2,0xbf,0x62,0x14,0x60,155,0x57,
   0x63,0x66,0xd3,0x82,3,0x18,0x81,0x15,0x17,0x60,163,0x57,
   0x60,36,0x5f,0x5f,0x37,0x60,32,0x5f,0x60,36,0x5f,0x5f,0x85,0x5a,0xf1,
   0x15,0x60,163,0x57,0x00,0x5b,0x50,0x5f,0x52,0x60,32,0x5f,0xf3,0x5b,0x5f,0x5f,0xfd])))

def Config.creation (c : Config) : EVM.Bytes :=
  [0x34,0x60,13,0x57,0x60,167,0x80,0x60,17,0x5f,0x39,0x5f,0xf3,0x5b,0x5f,0x5f,0xfd] ++ c.runtime

theorem Config.size (c : Config) : c.runtime.length = 167 := rfl
theorem Config.jumps (c : Config) : jumpdests c.runtime = [163,155] := rfl

private theorem link {raw : EVM.Bytes} (a : Fin (2^160)) (off : Nat)
    (h : raw.drop off = write 20 a.val ++ raw.drop (off+20)) :
    read 20 (raw.drop off) = a.val := by
  rw [h,Proof.Inline.read_prefix,read_write,Nat.mod_eq_of_lt a.isLt]

theorem Config.readA (c : Config) : read 20 (c.runtime.drop 19) = c.tokenA.val :=
  link c.tokenA _ rfl
theorem Config.readX (c : Config) : read 20 (c.runtime.drop 41) = c.poolA.val :=
  link c.poolA _ rfl
theorem Config.readB (c : Config) : read 20 (c.runtime.drop 64) = c.tokenB.val :=
  link c.tokenB _ rfl
theorem Config.readY (c : Config) : read 20 (c.runtime.drop 86) = c.poolB.val :=
  link c.poolB _ rfl

end FormalEVM.Registry
