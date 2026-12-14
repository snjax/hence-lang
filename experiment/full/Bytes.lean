import full.Program
namespace Proof.Guard
open AMM Dispatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 150000

-- Direct byte interpreter for the linked fragment. JUMPI checks its destination
-- from the stack. PC 19169 is the only permitted external exit.
def exec (m : Store) : Code → List Nat → Exit
  | [], s => Exit.ok s
  | 95::tail, s => exec m tail (0::s)
  | 96::b::tail, s => exec m tail (b::s)
  | 97::b::c::tail, s => exec m tail ((256*b+c)::s)
  | 1::tail, x::y::s => exec m tail (add x y::s)
  | 2::tail, x::y::s => exec m tail (mul x y::s)
  | 3::tail, x::y::s => exec m tail (sub x y::s)
  | 9::tail, x::y::z::s => exec m tail ((if z = 0 then 0 else (x*y)%z)::s)
  | 16::tail, x::y::s => exec m tail (flag (x < y)::s)
  | 20::tail, x::y::s => exec m tail (flag (x = y)::s)
  | 21::tail, x::s => exec m tail (flag (x = 0)::s)
  | 25::tail, x::s => exec m tail ((M-1-x)::s)
  | 28::tail, x::y::s => exec m tail ((y / 2^x)::s)
  | 80::tail, _::s => exec m tail s
  | 81::tail, x::s => exec m tail (m x::s)
  | 144::tail, x::y::s => exec m tail (y::x::s)
  | 145::tail, x::y::z::s => exec m tail (z::y::x::s)
  | 87::tail, dst::cond::s =>
    if cond = 0 then exec m tail s
    else if dst = 19169 then Exit.revert else Exit.invalid
  | op::tail, s =>
    if 128 ≤ op ∧ op < 144 then
      match s[op-128]? with
      | some v => exec m tail (v::s)
      | none => Exit.invalid
    else Exit.invalid

theorem flat (m : Store) (s : List Nat) : exec m bytes s = run m s := by rfl

theorem bytecode (m : Store) (s : List Nat) :
    exec m bytes s = if valid (read m) then Exit.ok s else .revert := by
  rw [flat,allWords]
end Proof.Guard
