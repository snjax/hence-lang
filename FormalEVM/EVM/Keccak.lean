import FormalEVM.EVM.Bytes

/-!
Ethereum Keccak-256 on bytes, using KECCAK[512](M, 256) with the empty suffix.
FIPS 202 §§3–5, https://doi.org/10.6028/NIST.FIPS.202.
The state is one natural number. Bit z of lane (x,y) is bit 64*(5*y+x)+z.
Numbers, shifts and bitwise operations reduce inside the Lean kernel.
-/

namespace FormalEVM.EVM
namespace Keccak

private def laneMask : Nat := 0xffffffffffffffff

private def lane (s x y : Nat) := (s >>> (64 * (5*y+x))) &&& laneMask

private def rotate (a r : Nat) :=
  ((a <<< r) &&& laneMask) ||| (a >>> (64-r))

private def pack (count : Nat) (f : Nat → Nat) : Nat :=
  (List.range count).foldl (fun s i => s ||| (f i <<< (64*i))) 0

/-- FIPS 202 §3.2.1. The low row of c consists of the five column parities. -/
private def theta (s : Nat) : Nat :=
  let c := s ^^^ (s >>> 320) ^^^ (s >>> 640) ^^^ (s >>> 960) ^^^ (s >>> 1280)
  let d := pack 5 fun x =>
    lane c ((x+4)%5) 0 ^^^ rotate (lane c ((x+1)%5) 0) 1
  s ^^^ d ^^^ (d <<< 320) ^^^ (d <<< 640) ^^^ (d <<< 960) ^^^ (d <<< 1280)

/-- FIPS 202 §§3.2.2–3.2.3. Lane (0,0) stays in place. The remaining
    lanes follow the cycle beginning at (1,0) in Algorithm 2. -/
private def rhoPi (s : Nat) : Nat :=
  let result := (List.range 24).foldl (fun (x,y,b) t =>
    let r := ((t+1)*(t+2)/2)%64
    let newY := (2*x+3*y)%5
    (y, newY, b ||| (rotate (lane s x y) r <<< (64*(5*newY+y)))))
    (1, 0, lane s 0 0)
  result.2.2

/-- FIPS 202 §3.2.4. XOR with the mask complements exactly one lane. -/
private def chi (s : Nat) : Nat :=
  pack 25 fun i =>
    let x := i%5
    let y := i/5
    lane s x y ^^^ ((laneMask ^^^ lane s ((x+1)%5) y) &&& lane s ((x+2)%5) y)

/-- FIPS 202 §3.2.5. The low bit gives rc(t). A shift past bit 7 feeds
    back into bits 0, 4, 5 and 6. Seven steps give one round constant. -/
private def constant (lfsr : Nat) : Nat × Nat :=
  (List.range 7).foldl (fun (r,c) j =>
    let bit := (r &&& 1) <<< (2^j - 1)
    let next := ((r <<< 1) &&& 255) ^^^ (if r < 128 then 0 else 0x71)
    (next, c ||| bit)) (lfsr, 0)

/-- Keccak-f[1600], with iota acting on lane (0,0) only. -/
private def permute (s : Nat) : Nat :=
  let result := (List.range 24).foldl (fun (r,a) _ =>
    let (next, rc) := constant r
    (next, chi (rhoPi (theta a)) ^^^ rc)) (1, s)
  result.2

private def little (bs : Bytes) : Nat :=
  bs.foldr (fun b n => b.toNat ||| (n <<< 8)) 0

/-- FIPS 202 §§4–5. The 1088-bit rate takes 136 bytes. After all complete
    blocks there are at most 135 bytes, leaving space for both padding bits.
    For exactly 135 bytes they share the final octet (0x81). -/
def absorb : Nat → Bytes → Nat → Nat
  | 0, bs, s => permute (s ^^^ little bs ^^^ (1 <<< (8*bs.length)) ^^^ (1 <<< 1087))
  | n+1, bs, s => absorb n (bs.drop 136) (permute (s ^^^ little (bs.take 136)))

end Keccak

/-- Output the first 32 sponge bytes, interpreted in EVM big-endian order. -/
def keccak (bs : Bytes) : Nat :=
  let s := Keccak.absorb (bs.length / 136) bs 0
  read 32 (write 32 s).reverse

/-- The ABI uses the high four digest bytes of the canonical signature. -/
def methodID (canonical : String) : Nat :=
  keccak canonical.toUTF8.toList >>> 224

theorem keccak_lt (bs : Bytes) : keccak bs < modulus := by
  exact read_lt 32 _

theorem methodID_lt (signature : String) : methodID signature < 2^32 := by
  unfold methodID keccak
  rw [selector]
  exact read_lt 4 _

end FormalEVM.EVM
