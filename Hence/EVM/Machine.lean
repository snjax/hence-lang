import Hence.EVM.Bytes

/- Cancun instruction semantics for pure frames. The input is the actual byte
   sequence including immediates. Missing opcodes cannot justify an outcome. -/
namespace Hence.EVM

structure Input where
  data : Bytes
  value : Nat
  deriving Repr

structure Frame where
  pc : Nat := 0
  stack : List Nat := []
  memory : Bytes := []

inductive Action where
  | next (cost : Nat) (f : Frame)
  | halt (cost : Nat) (reverted : Bool) (data : Bytes)
  | exception
  | unsupported

inductive Result where
  | done (reverted : Bool) (data : Bytes) (left : Nat)
  | exception
  | unsupported
  deriving Repr, DecidableEq

def words (n : Nat) := (n+31)/32
def memCost (size : Nat) := 3 * words size + words size ^ 2 / 512
def expand (m : Bytes) (off n : Nat) : Nat :=
  if n = 0 then 0 else memCost (off+n) - memCost m.length

def slice (xs : Bytes) (off n : Nat) : Bytes :=
  let part := (xs.drop off).take n
  part ++ List.replicate (n-part.length) 0

def put (m : Bytes) (off : Nat) (data : Bytes) : Bytes :=
  if data.isEmpty then m else slice m 0 off ++ data ++ m.drop (off+data.length)

def width (op : Nat) := if 0x60 ≤ op ∧ op ≤ 0x7f then op - 0x5f else 0

/-- Collect jumpdest positions while skipping the data inside every PUSH. -/
def jumpdests (code : Bytes) : List Nat :=
  (code.foldl (fun (pc,skip,ds) b =>
    if skip = 0 then (pc+1,width b.toNat,if b = 0x5b then pc::ds else ds)
    else (pc+1,skip-1,ds)) (0,0,[])).2.2

def flag (p : Prop) [Decidable p] : Nat := if p then 1 else 0

def byteAt (index word : Nat) : Nat :=
  if index < 32 then (word >>> (8*(31-index))) % 256 else 0

/-- Two's complement interpretation of a 256-bit stack word. -/
def signedWord (x : Nat) : Int :=
  if x < 2^255 then x else (x : Int) - modulus

/-- The word of a signed number, in two's complement. -/
def ofSigned (x : Int) : Nat := (x % modulus).toNat

/-- SDIV rounds towards zero. The only quotient that does not fit, `-2^255 / -1`, is `-2^255` again. -/
def signedDiv (x y : Nat) : Nat := if y = 0 then 0 else ofSigned ((signedWord x).tdiv (signedWord y))

/-- SMOD has the sign of the dividend. -/
def signedMod (x y : Nat) : Nat := if y = 0 then 0 else ofSigned ((signedWord x).tmod (signedWord y))

/-- SIGNEXTEND reads the last `k+1` bytes of `x` as a signed number. -/
def extendSign (k x : Nat) : Nat :=
  if k < 31 then
    let low := x % 256^(k+1)
    if 2*low < 256^(k+1) then low else low + (modulus - 256^(k+1))
  else x

/-- SAR divides a signed number by `2^k` and rounds down. From `k = 255` on only its sign is left. -/
def signedShift (k x : Nat) : Nat := ofSigned (signedWord x / 2^(min k 255))

/-- EXP. The compiled code squares and multiplies, see `power_fast`. -/
def power (x y : Nat) : Nat := x^y % modulus

/-- The number of bytes of a word without its leading zeros, for the price of EXP (EIP-160). -/
def byteLength (x : Nat) : Nat := if x = 0 then 0 else x.log2/8+1

private def powerFast (x y : Nat) : Nat :=
  if h : y = 0 then 1 % modulus else
    let half := powerFast (x*x % modulus) (y/2)
    if y % 2 = 0 then half else half*x % modulus
termination_by y
decreasing_by omega

private theorem powerFast_eq (x y : Nat) : powerFast x y = power x y := by
  induction y using Nat.strongRecOn generalizing x with
  | _ y ih =>
    unfold powerFast
    split
    · next h => subst h; rfl
    · next h =>
      have half : powerFast (x*x % modulus) (y/2) = x^(2*(y/2)) % modulus := by
        rw [ih _ (by omega),power,← Nat.pow_mod,Nat.pow_mul,Nat.pow_two]
      dsimp only
      rw [half,power]
      split
      · rw [show 2*(y/2) = y by omega]
      · rw [Nat.mod_mul_mod,← Nat.pow_succ,show (2*(y/2)).succ = y by omega]

@[csimp] theorem power_fast : @power = @powerFast := by
  funext x y; exact (powerFast_eq x y).symm

/-- Pure instructions outside PUSH1–32, DUP and SWAP. If their operand pattern
    did not match, the instruction is known but the stack is too short. -/
def fixedOpcode : Nat → Bool
  | 0x00 | 0x01 | 0x02 | 0x03 | 0x04 | 0x05 | 0x06 | 0x07 | 0x08 | 0x09 | 0x0a | 0x0b
  | 0x10 | 0x11 | 0x12 | 0x13 | 0x14 | 0x15 | 0x16 | 0x17 | 0x18 | 0x19 | 0x1a | 0x1b | 0x1c | 0x1d
  | 0x34 | 0x35 | 0x36 | 0x38 | 0x39
  | 0x50 | 0x51 | 0x52 | 0x53 | 0x56 | 0x57 | 0x58 | 0x59 | 0x5b | 0x5e | 0x5f
  -- EIP-141 INVALID always takes the exceptional fallback, at every stack depth.
  | 0xf3 | 0xfd | 0xfe => true
  | _ => false

/-- The price and the new stack of arithmetic that the match in `step` leaves out. ADDMOD takes the remainder of the
    untruncated sum, as MULMOD does. -/
def further : Nat → List Nat → Option (Nat × List Nat)
  | 0x05, x::y::s => some (5,signedDiv x y::s)
  | 0x07, x::y::s => some (5,signedMod x y::s)
  | 0x08, x::y::m::s => some (8,(if m = 0 then 0 else (x+y)%m)::s)
  | 0x0a, x::y::s => some (10+50*byteLength y,power x y::s)
  | 0x0b, k::x::s => some (5,extendSign k x::s)
  | 0x1d, k::x::s => some (3,signedShift k x::s)
  | _, _ => none

theorem further_some {op g : Nat} {s t : List Nat} (h : further op s = some (g,t)) :
    0 < g ∧ (op = 0x05 ∨ op = 0x07 ∨ op = 0x08 ∨ op = 0x0a ∨ op = 0x0b ∨ op = 0x1d) := by
  unfold further at h
  split at h <;> cases h <;> exact ⟨by omega,by decide⟩

/-- As in EVM.Frame, the final word can omit trailing zeros. MSIZE and
    expansion costs both round the represented length up to whole words. -/
def Storage.extend (m : Bytes) (off n : Nat) : Bytes :=
  if n = 0 ∨ off+n ≤ m.length then m else m ++ List.replicate (off+n-m.length) 0

def step (code : Bytes) (i : Input) (f : Frame) : Action :=
  let go := fun (g : Nat) (s : List Nat) =>
    Action.next g ⟨f.pc+1,s,f.memory⟩
  let jump := fun (g dest : Nat) (s : List Nat) =>
    if dest ∈ jumpdests code then Action.next g ⟨dest,s,f.memory⟩ else .exception
  let op := (code[f.pc]?.getD 0).toNat
  match op, f.stack with
  | 0x00, _ => .halt 0 false []
  | 0x01, x::y::s => go 3 ((x+y)%modulus::s)
  | 0x02, x::y::s => go 5 ((x*y)%modulus::s)
  | 0x03, x::y::s => go 3 ((x+modulus-y)%modulus::s)
  | 0x04, x::y::s => go 5 (x/y::s)
  | 0x06, x::y::s => go 5 ((if y = 0 then 0 else x%y)::s)
  -- MULMOD takes the remainder of the untruncated product (Yellow Paper, App. H).
  | 0x09, x::y::m::s => go 8 ((if m = 0 then 0 else (x*y)%m)::s)
  | 0x09, _ => .exception
  | 0x10, x::y::s => go 3 (flag (x < y)::s)
  | 0x11, x::y::s => go 3 (flag (x > y)::s)
  | 0x12, x::y::s => go 3 (flag (signedWord x < signedWord y)::s)
  | 0x13, x::y::s => go 3 (flag (signedWord x > signedWord y)::s)
  | 0x14, x::y::s => go 3 (flag (x = y)::s)
  | 0x15, x::s => go 3 (flag (x = 0)::s)
  | 0x16, x::y::s => go 3 ((x &&& y)::s)
  | 0x17, x::y::s => go 3 ((x ||| y)::s)
  | 0x18, x::y::s => go 3 ((x ^^^ y)::s)
  | 0x19, x::s => go 3 ((modulus-1-x)::s)
  | 0x1a, x::y::s => go 3 (byteAt x y::s)
  | 0x1b, x::y::s => go 3 ((if x < 256 then (y <<< x)%modulus else 0)::s)
  | 0x1c, x::y::s => go 3 ((y >>> x)::s)
  | 0x34, s => go 2 (i.value::s)
  | 0x35, x::s => go 3 (read 32 (i.data.drop x)::s)
  | 0x36, s => go 2 (i.data.length::s)
  | 0x38, s => go 2 (code.length::s)
  | 0x39, off::src::n::s =>
    .next (3+3*words n+expand f.memory off n)
      ⟨f.pc+1,s,put f.memory off (slice code src n)⟩
  | 0x50, _::s => go 2 s
  | 0x51, off::s =>
    .next (3+expand f.memory off 32)
      ⟨f.pc+1,read 32 (f.memory.drop off)::s,put f.memory off (slice f.memory off 32)⟩
  | 0x52, off::x::s =>
    .next (3+expand f.memory off 32) ⟨f.pc+1,s,put f.memory off (write 32 x)⟩
  | 0x53, off::x::s =>
    .next (3+expand f.memory off 1) ⟨f.pc+1,s,put f.memory off (write 1 x)⟩
  | 0x56, dest::s => jump 8 dest s
  | 0x57, dest::cond::s => if cond = 0 then go 10 s else jump 10 dest s
  | 0x58, s => go 2 (f.pc::s)
  | 0x59, s => go 2 (32*words f.memory.length::s)
  | 0x5b, s => go 1 s
  -- EIP-5656 reads the original bytes, also when the ranges overlap. The price covers the growth over both ranges.
  -- An empty range makes neither grow.
  | 0x5e, dst::src::n::s =>
    .next (3+3*words n+expand f.memory (max dst src) n)
      ⟨f.pc+1,s,put (Storage.extend f.memory src n) dst (slice f.memory src n)⟩
  | 0x5f, s => go 2 (0::s)
  | 0xf3, off::n::_ => .halt (expand f.memory off n) false (slice f.memory off n)
  | 0xfd, off::n::_ => .halt (expand f.memory off n) true (slice f.memory off n)
  | _, s =>
    if 0 < width op then
      .next 3 ⟨f.pc+1+width op,read (width op) (code.drop (f.pc+1))::s,f.memory⟩
    else if 0x80 ≤ op ∧ op ≤ 0x8f then
      match s[op-0x80]? with
      | some x => go 3 (x::s)
      | none => .exception
    else if 0x90 ≤ op ∧ op ≤ 0x9f then
      match s, s[op-0x8f]? with
      | x::_, some y => go 3 ((s.set 0 y).set (op-0x8f) x)
      | _, _ => .exception
    else match further op s with
      | some (g,s) => go g s
      | none => if fixedOpcode op then .exception else .unsupported

/-- Each continuing instruction costs at least one gas. The evaluation bound
    derives from the actual budget and never provides a successful outcome. -/
def drive (code : Bytes) (i : Input) : Nat → Nat → Frame → Result
  | 0, _, _ => .unsupported
  | fuel+1, gas, f =>
    match step code i f with
    | .next c f' =>
      if gas < c ∨ f'.stack.length > 1024 then .exception else drive code i fuel (gas-c) f'
    | .halt c rev data => if gas < c then .exception else .done rev data (gas-c)
    | .exception => .exception
    | .unsupported => .unsupported

def run (code : Bytes) (i : Input) (gas : Nat) := drive code i (gas+1) gas {}

end Hence.EVM
