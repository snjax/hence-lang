import FormalEVM.EVM.Bytes

namespace FormalEVM.Proof.Cell.Tight
open EVM

/-- A match leaves a zero on the stack for SLOAD. A mismatch leaves the
    difference for the second comparison. Only usable with a proof that
    the first selector cannot be a zero-padded short input. -/
def front (r w : Nat) : Bytes :=
  [0x5f,0x35,0x60,0xe0,0x1c,0x63] ++ write 4 r ++
  [0x18,0x80,0x60,30,0x57,0x34,0x60,26,0x57,0x54,0x5f,0x52,0x60,32,0x5f,0xf3,
    0x5b,0x5f,0x5f,0xfd,0x5b,0x63] ++ write 4 (r ^^^ w) ++
  [0x18,0x60,36,0x36,0x10,0x17,0x34,0x17,0x60,26,0x57,0x60,4,0x35,0x5f,0x54]

def finish (plain : Bool) : Bytes :=
  (if plain then [] else [0x60,26,0x57]) ++ [0x80,0x5f,0x55,0x5f,0x52,0x60,32,0x5f,0xf3]

abbrev image (r w : Nat) (body : Bytes) := front r w ++ body

def runtime (plain : Bool) (r w : Nat) (fragment : Bytes) : Bytes :=
  image r w (fragment ++ finish plain)

theorem front_length (r w : Nat) : (front r w).length = 52 := rfl

end FormalEVM.Proof.Cell.Tight
