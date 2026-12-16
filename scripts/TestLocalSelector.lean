import FormalEVM.IR.Checked.Dispatch
import FormalEVM.IR.Checked.Gates

/-! Exercise both entry layouts on the final bytes, including direct misses,
    all four selector encodings, and a tag that requires the size prologue. -/
namespace TestLocalSelector
open FormalEVM EVM IR

def selector : Bytes := [0x5f, 0x35, 0x60, 0xe0, 0x1c]
def reject : Bytes := [0x5b, 0x5f, 0x5f, 0xfd]
def method (tag : UInt8) : Bytes := [0x80, 0x63, 0, 0, 0, tag, 0x14]
def single (encoding : Bucket.Encoding) (pc : Nat) (tag : Nat := 1) : Bucket.Plan :=
  { encoding, mode := .high, methods := [⟨tag, pc⟩] }
def linear8 := selector ++ method 1 ++ [0x60, 19, 0x57] ++ reject ++ [0x5b]
def linear16 := selector ++ method 1 ++ [0x61, 0, 20, 0x57] ++ reject ++ [0x5b]
def locked := [0x5f, 0x5c, 0x60, 20, 0x57] ++ selector ++ method 1 ++ [0x60, 24, 0x57] ++ reject ++ [0x5b]

#guard GatedBucket.check linear8 (single .linear8 19) true false
#guard GatedBucket.check linear16 (single .linear16 20) true false
#guard GatedBucket.check locked (single .linear8 24) true
#guard !GatedBucket.check linear8 (single .linear8 19) true
#guard !GatedBucket.check locked (single .linear8 24) true false
#guard !GatedBucket.check linear16 (single .linear16 19) true false

def indexed (direct : Bool) : Bytes :=
  let miss : UInt8 := if direct then 44 else 48
  let stride : UInt8 := if direct then 1 else 4
  let tail := if direct then [0x56] else [0x60, 2, 0x1b, 0x56, 0]
  selector ++ [0x7f, (miss+4)/stride] ++ List.replicate 31 (miss/stride) ++
    [0x81, 0x60, 27, 0x1c, 0x1a] ++ tail ++ reject ++ [0x5b] ++ method 1 ++
    [0x61, 0, miss+19, 0x57, 0x60, miss, 0x56, 0x5b]

#guard GatedBucket.check (indexed true) (single .absolute 63) true false
#guard GatedBucket.check (indexed false) (single .indexed 67) true false
#guard !GatedBucket.check (indexed true) (single .absolute 63) true
#guard !GatedBucket.check (indexed false) (single .indexed 67) true

def padded (dst : UInt8) : Bytes :=
  selector ++ method 0 ++ [0x60, 19, 0x57] ++ reject ++
  [0x5b, 0x60, 4, 0x36, 0x10, 0x60, dst, 0x57, 0x5b]
#guard GatedBucket.check (padded 15) (single .linear8 27 0) true false
#guard !GatedBucket.check (padded 14) (single .linear8 27 0) true false
#guard !GatedBucket.check (padded 15) (single .linear8 27 0) false false

example : World.Execution.Gate.Deny linear8 (GatedBucket.rejectPC (single .linear8 19) false) := by
  have h : GatedBucket.check linear8 (single .linear8 19) true false = true := by decide +kernel
  fail_if_success have := GatedBucket.installed (c := linear8) (p := single .linear8 19) (sized := true) h
  exact GatedBucket.rejection h

example {c : Bytes} {p : Bucket.Plan} (h : GatedBucket.check c p true = true) :
    World.Execution.Gate.Installed c (GatedBucket.rejectPC p) :=
  GatedBucket.installed h

end TestLocalSelector
