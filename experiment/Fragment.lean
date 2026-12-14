import Lean

/- A block interpreter for the opcodes occurring in the measured fragments.
   The caller checks the PC of each edge. Missing instructions and a stack
   underflow give 'invalid'. Memory is restricted to the two aligned words
   of a mapping key, K(a) denotes keccak256(abi.encode(a,0)).
   As in the local Curve proofs we assume enough gas, stack space, a non-static
   context for writes, and the start of a valid instruction. -/
namespace Fragment

def erc : String := include_str "erc20/runtime.hex"
def plain : String := include_str "erc20/empty.runtime.hex"
def uni : String := include_str "uniswap/runtime.hex"

private def parse (s : String) (lo hi : Nat) : Option (List Nat) := do
  let t := s.trimAscii
  let text := (if t.startsWith "0x" then t.drop 2 else t).toString
  guard (lo < hi && 2*hi ≤ text.utf8ByteSize)
  let digit (c : Char) : Option Nat :=
    if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
    else none
  (List.range (hi - lo)).mapM fun i => do
    let a := 2*(lo+i)
    let [c,d] := (String.Pos.Raw.extract text ⟨a⟩ ⟨a+2⟩).toList | none
    return 16*(← digit c) + (← digit d)

elab "blockAt" contract:ident lo:num hi:num : term => do
  let some data := (match contract.getId.toString with
    | "typed" => some erc
    | "plain" => some plain
    | "uni" => some uni
    | _ => none)
    | throwError "invalid contract"
  let some code := parse data lo.getNat hi.getNat | throwError "invalid byte interval"
  return Lean.toExpr code

abbrev Store := Nat → Nat
def put (b : Store) (k v : Nat) : Store := fun a => if a = k then v else b a
def M : Nat := 2^256
inductive Exit where
  | edge (pc : Nat) (s : List Nat) (b : Store) (mem0 mem32 : Nat)
  | next (s : List Nat) (b : Store) (mem0 mem32 : Nat)
  | invalid
def flag (p : Prop) [Decidable p] : Nat := if p then 1 else 0

def block (k : Nat → Nat) : List Nat → List Nat → Store → Nat → Nat → Exit
  | [], s, b, a, d => .next s b a d
  | 0x01::r, x::y::s, b, a, d => block k r ((x+y)%M :: s) b a d
  | 0x02::r, x::y::s, b, a, d => block k r ((x*y)%M :: s) b a d
  | 0x03::r, x::y::s, b, a, d => block k r ((x+M-y)%M :: s) b a d
  | 0x04::r, x::y::s, b, a, d => block k r ((x/y) :: s) b a d
  | 0x10::r, x::y::s, b, a, d => block k r (flag (x < y)::s) b a d
  | 0x11::r, x::y::s, b, a, d => block k r (flag (x > y)::s) b a d
  | 0x14::r, x::y::s, b, a, d => block k r (flag (x = y)::s) b a d
  | 0x15::r, x::s, b, a, d => block k r (flag (x = 0)::s) b a d
  | 0x16::r, x::y::s, b, a, d => block k r ((x &&& y)::s) b a d
  | 0x18::r, x::y::s, b, a, d => block k r ((x ^^^ y)::s) b a d
  | 0x20::r, 0::64::s, b, a, 0 => block k r (k a :: s) b a 0
  | 0x50::r, _::s, b, a, d => block k r s b a d
  | 0x52::r, 0::x::s, b, _, d => block k r s b x d
  | 0x52::r, 32::x::s, b, a, _ => block k r s b a x
  | 0x54::r, x::s, b, a, d => block k r (b x :: s) b a d
  | 0x55::r, x::y::s, b, a, d => block k r s (put b x y) a d
  | 0x56::_, pc::s, b, a, d => .edge pc s b a d
  | 0x57::r, pc::x::s, b, a, d => if x = 0 then block k r s b a d else .edge pc s b a d
  | 0x5b::r, s, b, a, d => block k r s b a d
  | 0x5f::r, s, b, a, d => block k r (0::s) b a d
  | 0x60::v::r, s, b, a, d => block k r (v::s) b a d
  | 0x61::u::v::r, s, b, a, d => block k r ((u*256+v)::s) b a d
  | 0x80::r, x::s, b, a, d => block k r (x::x::s) b a d
  | 0x81::r, x::y::s, b, a, d => block k r (y::x::y::s) b a d
  | 0x82::r, x::y::z::s, b, a, d => block k r (z::x::y::z::s) b a d
  | 0x83::r, x::y::z::w::s, b, a, d => block k r (w::x::y::z::w::s) b a d
  | 0x84::r, x::y::z::w::v::s, b, a, d => block k r (v::x::y::z::w::v::s) b a d
  | 0x85::r, x::y::z::w::v::u::s, b, a, d => block k r (u::x::y::z::w::v::u::s) b a d
  | 0x86::r, x::y::z::w::v::u::t::s, b, a, d => block k r (t::x::y::z::w::v::u::t::s) b a d
  | 0x90::r, x::y::s, b, a, d => block k r (y::x::s) b a d
  | 0x91::r, x::y::z::s, b, a, d => block k r (z::y::x::s) b a d
  | 0x92::r, x::y::z::w::s, b, a, d => block k r (w::y::z::x::s) b a d
  | 0x93::r, x::y::z::w::v::s, b, a, d => block k r (v::y::z::w::x::s) b a d
  | 0x95::r, x::y::z::w::v::u::t::s, b, a, d => block k r (t::y::z::w::v::u::x::s) b a d
  | _, _, _, _, _ => .invalid
end Fragment
