import Lean

/-!
Checked arithmetic in the generated Curve 3pool runtime. The file reader builds
closed List Nat literals during elaboration. The kernel checks the actual opcodes
and each universal theorem about them. This model starts at an instruction boundary
with two words, sufficient stack headroom and gas. It stops at the first instruction
after each fragment or at an empty revert. It does not model arbitrary EVM code.
-/
namespace CurveLowering

private def runtime : String := include_str "runtime.hex"

private def nibble (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- Parse offsets in the hex file in bytes, ignoring the leading 0x. -/
elab "runtimeAt" start:num length:num : term => do
  unless runtime.startsWith "0x" do throwError "expected 0x prefix"
  let bytes ← (List.range length.getNat).mapM fun i => do
    let p := 2 + (start.getNat + i) * 2
    let chars := (String.Pos.Raw.extract runtime ⟨p⟩ ⟨p+2⟩).toList
    let [hi, lo] := chars | throwError "missing byte at offset {p}"
    let some x := nibble hi | throwError "bad hex"
    let some y := nibble lo | throwError "bad hex"
    return (16 * x + y)
  return Lean.toExpr bytes

def addCode : List Nat := runtimeAt 304 9
def subCode : List Nat := runtimeAt 237 9
def divCode : List Nat := runtimeAt 296 8
def mulCode : List Nat := runtimeAt 260 19
def errorCode : List Nat := runtimeAt 18884 4

example : addCode = [0x81,0x01,0x80,0x91,0x11,0x61,0x49,0xc4,0x57] := rfl
example : subCode = [0x80,0x82,0x10,0x61,0x49,0xc4,0x57,0x90,0x03] := rfl
example : divCode = [0x80,0x15,0x61,0x49,0xc4,0x57,0x90,0x04] := rfl
example : mulCode =
  [0x80,0x82,0x02,0x82,0x15,0x82,0x84,0x83,0x04,0x14,0x17,0x15,0x61,0x49,0xc4,0x57,
   0x91,0x50,0x50] := rfl
example : errorCode = [0x5b,0x5f,0x5f,0xfd] := rfl

def modulus : Nat := 2 ^ 256
inductive Outcome
  | ok (stack : List Nat)
  | reverted
  | invalid
  deriving Repr, DecidableEq

/-- The only taken jump permitted here is to JUMPDEST PUSH0 PUSH0 REVERT. -/
def jump (pc : Nat) : Outcome :=
  if pc = 18884 ∧ errorCode = [0x5b,0x5f,0x5f,0xfd] then .reverted else .invalid

theorem jump_fail : jump (0x49 * 256 + 0xc4) = .reverted := by decide

/-- Stack head is TOS. DIV on zero yields zero as in Lean Nat and the EVM. -/
def run : List Nat → List Nat → Outcome
  | [], s => .ok s
  | 0x01::r, x::y::s => run r ((x+y) % modulus :: s)
  | 0x02::r, x::y::s => run r ((x*y) % modulus :: s)
  | 0x03::r, x::y::s => run r ((x+modulus-y) % modulus :: s)
  | 0x04::r, x::y::s => run r ((x/y) :: s)
  | 0x10::r, x::y::s => run r ((if x < y then 1 else 0) :: s)
  | 0x11::r, x::y::s => run r ((if x > y then 1 else 0) :: s)
  | 0x14::r, x::y::s => run r ((if x = y then 1 else 0) :: s)
  | 0x15::r, x::s => run r ((if x = 0 then 1 else 0) :: s)
  | 0x17::r, x::y::s => run r ((x ||| y) :: s)
  | 0x50::r, _::s => run r s
  | 0x57::r, pc::c::s => if c = 0 then run r s else jump pc
  | 0x61::hi::lo::r, s => run r ((hi*256 + lo) :: s)
  | 0x80::r, x::s => run r (x::x::s)
  | 0x81::r, x::y::s => run r (y::x::y::s)
  | 0x82::r, x::y::z::s => run r (z::x::y::z::s)
  | 0x83::r, x::y::z::w::s => run r (w::x::y::z::w::s)
  | 0x84::r, x::y::z::w::v::s => run r (v::x::y::z::w::v::s)
  | 0x90::r, x::y::s => run r (y::x::s)
  | 0x91::r, x::y::z::s => run r (z::y::x::s)
  | _, _ => .invalid

theorem add_checked (a b : Nat) (s : List Nat) (ha : a < modulus) (hb : b < modulus) :
    run addCode (b :: a :: s) =
      if a + b < modulus then .ok ((a+b) :: s) else .reverted := by
  change (if (if a > (a+b)%modulus then (1:Nat) else 0) = 0 then
           Outcome.ok ((a+b)%modulus :: s) else .reverted) = _
  by_cases h : a + b < modulus
  · simp [h, Nat.mod_eq_of_lt h]
  · have hmod : (a+b) % modulus = a+b-modulus := by
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h), Nat.mod_eq_of_lt (by omega)]
    have hlt : a > a+b-modulus := by omega
    simp [h, hmod, hlt]

theorem sub_checked (a b : Nat) (s : List Nat) (ha : a < modulus) :
    run subCode (b :: a :: s) =
      if a < b then .reverted else .ok ((a-b) :: s) := by
  change (if (if a < b then (1:Nat) else 0) = 0 then
           Outcome.ok ((a+modulus-b)%modulus :: s) else .reverted) = _
  by_cases h : a < b
  · simp [h]
  · have heq : a+modulus-b = a-b+modulus := by omega
    have hlt : a-b < modulus := by omega
    simp [h, heq, Nat.mod_eq_of_lt hlt]

theorem div_checked (a b : Nat) (s : List Nat) :
    run divCode (b :: a :: s) =
      if b = 0 then .reverted else .ok (a/b :: s) := by
  change (if (if b = 0 then (1:Nat) else 0) = 0 then Outcome.ok (a/b :: s)
          else .reverted) = _
  by_cases h : b = 0 <;> simp [h]

theorem mul_checked (a b : Nat) (s : List Nat) :
    run mulCode (b :: a :: s) =
      if a * b < modulus then .ok (a*b :: s) else .reverted := by
  change (if (if ((if (a*b%modulus)/a = b then 1 else 0) |||
                    (if a = 0 then (1:Nat) else 0)) = 0 then (1:Nat) else 0) = 0 then
           Outcome.ok (a*b%modulus :: s) else .reverted) = _
  by_cases h0 : a = 0
  · subst a
    have hp : 0 < modulus := by decide
    simp [hp]
  have hp : 0 < a := Nat.pos_of_ne_zero h0
  by_cases h : a*b < modulus
  · simp [h, Nat.mod_eq_of_lt h, Nat.mul_div_cancel_left b hp, h0]
  · have hneq : (a*b % modulus) / a ≠ b := by
      intro heq
      have hle := Nat.div_mul_le_self (a*b % modulus) a
      rw [heq, Nat.mul_comm b a] at hle
      exact h (Nat.lt_of_le_of_lt hle (Nat.mod_lt _ (by decide)))
    simp [h0, h, hneq]

#print axioms add_checked
#print axioms sub_checked
#print axioms div_checked
#print axioms mul_checked

end CurveLowering
