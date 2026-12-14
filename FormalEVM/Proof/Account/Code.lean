import FormalEVM.EVM.Bytes

namespace FormalEVM.Proof.Account
open EVM

/-- Both selectors take precisely one ABI word. Decode it once. On the
    read branch only, check its high bits before using it as a storage key.
    The update branch always takes the key from CALLER. -/
def header (r w : Nat) (fused : Bool) : Bytes :=
  [0x60,4,0x35,0x60,36,0x36,0x10,0x34,0x17,0x5f,0x35,0x60,224,0x1c,0x63] ++
  (write 4 w ++ ([0x14,0x60,53,0x57,0x5f,0x35,0x60,224,0x1c,0x63] ++ (write 4 r ++
  ([0x18,0x17,0x81,0x60,160,0x1c,0x17,0x60,49,0x57,
   0x54,0x5f,0x52,0x59,0x5f,0xf3,0x5b,0x5f,0x5f,0xfd,
   0x5b] ++ (if fused then [0x81,0x15,0x17,0x60,49,0x57] else [0x60,49,0x57])))))

abbrev image (r w : Nat) (body : Bytes) (fused : Bool := false) := header r w fused ++ body

def gatePC (fused : Bool) : Nat := if fused then 60 else 57
def gateGas (fused : Bool) : Nat := if fused then 23 else 14

def front (r w : Nat) := image r w [0x33,0x54]

def finish (plain : Bool) : Bytes :=
  (if plain then [] else [0x60,49,0x57]) ++ [0x80,0x33,0x55,0x5f,0x52,0x60,32,0x5f,0xf3]

def runtime (plain : Bool) (r w : Nat) (fragment : Bytes) : Bytes :=
  front r w ++ (fragment ++ finish plain)

theorem front_length (r w : Nat) : (front r w).length = 59 := rfl

end FormalEVM.Proof.Account
