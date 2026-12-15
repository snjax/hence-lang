import FormalEVM.EVM.Storage

/-!
A conservative, gas-independent validator for local callee images.
Track stack shape and selected constants. Unknown jump destinations, an
unproved stack requirement, or an analysis budget exhausted on a cycle
fail closed. Branches are explored independently of calldata or storage.
-/
namespace FormalEVM.IR.Auto.FrameProof.Remote.Local
open EVM

abbrev Stack := List (Option Nat)
abbrev Check := Nat → Stack → Bool

/-- Shift propagation is used for byte-indexed jump tables. -/
def shift (x y : Option Nat) : Option Nat := do
  let i ← x
  let w ← y
  return if i < 256 then (w <<< i)%modulus else 0

def bytes (table : Option Nat) (k : Option Nat → Bool) : Bool :=
  match table with
  | none => k none
  | some w => (List.range 33).all fun i => k (some (byteAt i w))

def inspectRange (c : Bytes) (pc op : Nat) (xs : Stack) (next : Check) : Bool :=
    let go := next (pc+1)
    if 0 < width op then
      next (pc+1+width op) (some (read (width op) (c.drop (pc+1)))::xs)
    else if 0x80 ≤ op ∧ op ≤ 0x8f then go (none::xs)
    else if 0x90 ≤ op ∧ op ≤ 0x9f then go (List.replicate xs.length none)
    else if 0xa0 ≤ op ∧ op ≤ 0xa4 then go (xs.drop (2 + (op-0xa0)))
    else false
/-- One transfer of the abstract interpreter. Out-of-range reads see STOP.
Only jump targets propagated as constants can reach another block. -/
def inspect (c : Bytes) (pc op : Nat) (s : Stack) (next : Check) : Bool :=
  let go := next (pc+1)
  match op, s with
  | 0x00, _ => true
  | 0xf3, _::_::_ | 0xfd, _::_::_ => true
  | 0x01, _::_::xs | 0x02, _::_::xs | 0x03, _::_::xs | 0x04, _::_::xs
  | 0x06, _::_::xs | 0x10, _::_::xs | 0x11, _::_::xs | 0x14, _::_::xs
  | 0x16, _::_::xs | 0x17, _::_::xs | 0x18, _::_::xs | 0x1c, _::_::xs
  | 0x20, _::_::xs => go (none::xs)
  | 0x09, _::_::_::xs => go (none::xs)
  | 0x15, _::xs | 0x19, _::xs | 0x35, _::xs | 0x51, _::xs | 0x54, _::xs => go (none::xs)
  | 0x1a, _::y::xs => bytes y (fun z => go (z::xs))
  | 0x1b, x::y::xs => go (shift x y::xs)
  | 0x33, xs | 0x34, xs | 0x36, xs | 0x38, xs | 0x58, xs | 0x59, xs => go (none::xs)
  | 0x39, _::_::_::xs => go xs
  | 0x50, _::xs => go xs
  | 0x52, _::_::xs | 0x55, _::_::xs => go xs
  | 0x56, some dst::xs => if dst ∈ jumpdests c then next dst xs else true
  | 0x57, some dst::_::xs => go xs && next dst xs
  | 0x5b, xs => go xs
  | 0x5f, xs => go (some 0::xs)
  | _, xs =>
    inspectRange c pc op xs next

def analyze (code : Bytes) : Nat → Check
  | 0, _, _ => false
  | fuel+1, pc, s =>
    inspect code pc (code[pc]?.getD 0).toNat s (analyze code fuel)

/-- The storage interpreter omits transient storage and frame-specific
opcodes. Check those against World.Execution instead, without adding any
assumption about the incoming transaction, the lock or the static flag.
Calls into other frames are still outside this local certificate. -/
def inspectWorld (c : Bytes) (pc op : Nat) (s : Stack) (next : Check) : Bool :=
  match op with
  | 0x5c => match s with
    | _::xs => next (pc+1) (none::xs)
    | _ => false
  | 0x5d => match s with
    | _::_::xs => next (pc+1) xs
    | _ => false
  | 0x30 | 0x3d | 0x42 | 0x47 | 0x5a => next (pc+1) (none::s)
  | _ => inspect c pc op s next

def explore (code : Bytes) : Nat → Check
  | 0, _, _ => false
  | fuel+1, pc, s =>
    inspectWorld code pc (code[pc]?.getD 0).toNat s (explore code fuel)

def check (code : Bytes) (limit := 256) := explore code limit 0 []

end FormalEVM.IR.Auto.FrameProof.Remote.Local
