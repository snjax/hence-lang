import Hence.EVM.Storage

/-! The hash of the search for examples.

`EVM.keccak` is made for proofs and takes most of the time of a call. The search makes thousands of calls. So it uses this
version on 64-bit numbers. Nothing says that both are equal, and nobody has to trust it: a call that the search finds runs again
with `EVM.keccak` before it is shown, and `hence verify` does that once more. -/
namespace Hence.Core.Quick
open EVM (Bytes modulus)

private def constants : List UInt64 := [
  0x0000000000000001,0x0000000000008082,0x800000000000808a,0x8000000080008000,0x000000000000808b,0x0000000080000001,
  0x8000000080008081,0x8000000000008009,0x000000000000008a,0x0000000000000088,0x0000000080008009,0x000000008000000a,
  0x000000008000808b,0x800000000000008b,0x8000000000008089,0x8000000000008003,0x8000000000008002,0x8000000000000080,
  0x000000000000800a,0x800000008000000a,0x8000000080008081,0x8000000000008080,0x0000000080000001,0x8000000080008008]

/-- Where the lanes go and how far they turn. -/
private def turns : Array (Nat × UInt64) := Id.run do
  let mut out := Array.replicate 25 (0,0)
  let mut (x,y) := (1,0)
  for t in [0:24] do
    out := out.set! (x+5*y) (y + 5*((2*x+3*y)%5),(((t+1)*(t+2)/2)%64).toUInt64)
    (x,y) := (y,(2*x+3*y)%5)
  return out

private def turn (x n : UInt64) : UInt64 := if n = 0 then x else (x <<< n) ||| (x >>> (64-n))

private def permute (a : Array UInt64) : Array UInt64 := Id.run do
  let mut a := a
  for rc in constants do
    let c (x : Nat) := a[x]! ^^^ a[x+5]! ^^^ a[x+10]! ^^^ a[x+15]! ^^^ a[x+20]!
    let c := #[c 0,c 1,c 2,c 3,c 4]
    let mut b := Array.replicate 25 (0 : UInt64)
    for i in [0:25] do
      let (to,n) := turns[i]!
      b := b.set! to (turn (a[i]! ^^^ c[(i+4)%5]! ^^^ turn c[(i+1)%5]! 1) n)
    for i in [0:25] do
      let row := i/5*5
      a := a.set! i (b[i]! ^^^ ((~~~ b[row+(i+1)%5]!) &&& b[row+(i+2)%5]!))
    a := a.set! 0 (a[0]! ^^^ rc)
  return a

def keccak (bs : Bytes) : Nat := Id.run do
  let last := bs.length % 136
  let bytes := (bs ++ (if last = 135 then [0x81] else 0x01 :: List.replicate (134-last) 0 ++ [0x80])).toArray
  let mut s := Array.replicate 25 (0 : UInt64)
  for block in [0:bytes.size/136] do
    for i in [0:17] do
      let mut lane : UInt64 := 0
      for k in [0:8] do lane := (lane <<< 8) ||| bytes[136*block+8*i+7-k]!.toNat.toUInt64
      s := s.set! i (s[i]! ^^^ lane)
    s := permute s
  let mut out := 0
  for i in [0:4] do
    for k in [0:8] do out := out*256 + ((s[i]! >>> (8*k).toUInt64) % 256).toNat
  return out

/-- The hash as the interpreter wants it. -/
def hash : EVM.Hash := ⟨fun bs => keccak bs % modulus,fun _ => Nat.mod_lt _ (by decide)⟩

/-- The selector of a method. -/
def selector (canonical : String) : Nat := keccak canonical.toUTF8.toList >>> 224

-- around the end of a block
#guard [0,4,64,135,136,137,272].all fun n => let bs := (List.range n).map fun i => UInt8.ofNat (7*i+1); keccak bs == EVM.keccak bs

end Hence.Core.Quick
