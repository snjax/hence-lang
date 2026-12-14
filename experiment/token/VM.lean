import dispatch.Instances
import TokenProofs

/- Gas-independent semantics of the fragment used at creation and throughout the runtime.
   Memory has four aligned words. Only the slices actually used by the program
   are supported. An unsupported operation or exhausted step budget gives
   'invalid', distinguished from all specified outcomes. -/
namespace Fixed
open Dispatch (Input flag M)
set_option maxHeartbeats 20000000
set_option maxRecDepth 32000

abbrev Bytes := List Nat
abbrev Store := Nat → Nat
abbrev Hash := Nat → Nat → Nat

def put {α : Type} [DecidableEq α] (st : α → Nat) (p : α) (v : Nat) : α → Nat :=
  fun q => if q = p then v else st q

def word (v : Nat) : Bytes := (List.range 32).map fun i => (v >>> (8*(31-i))) % 256
def selector (v : Nat) := (word v).drop 28

structure Log where
  address : Nat
  topics : List Nat
  data : Bytes

-- Only success commits storage and logs. All other cases discard the frame.
inductive Out where
  | ok (data : Bytes) (logs : List Log) (store : Store)
  | revert (data : Bytes)
  | forbidden
  | invalid

def Out.after (st : Store) : Out → Store
  | .ok _ _ s => s
  | _ => st

structure Env where
  hash : Hash
  self : Nat
  caller : Nat
  input : Input
  static : Bool

structure Mem where
  a : Nat := 0
  b : Nat := 0
  c : Nat := 0
  d : Nat := 0

def runtime := ((blocksFrom "dispatch/erc20.runtime.hex" "all" : Dispatch.Image).head!).2
def creation := ((blocksFrom "dispatch/erc20.creation.hex" "all" : Dispatch.Image).head!).2

def width (op : Nat) := if 0x60 ≤ op ∧ op ≤ 0x7f then op-0x5f else 0

-- Scan from zero, skipping immediate bytes. The cache is checked in the kernel.
def scan (xs : Bytes) : Nat × Nat × List Nat :=
  xs.foldl (fun (pc,skip,ds) op =>
    if skip = 0 then (pc+1, width op, if op = 0x5b then pc::ds else ds)
    else (pc+1,skip-1,ds)) (0,0,[])

structure Program where
  code : Bytes
  targets : List Nat
  checked : (scan code).2.2 = targets

def live : Program := ⟨runtime, [982, 957, 933, 925, 895, 851, 837, 830, 821, 803, 794, 772, 755, 738, 721, 717, 712, 673, 657, 651, 640, 632, 615, 542, 537, 532, 486, 419, 380, 374, 313, 297, 281, 237, 202, 176, 150, 124, 98, 72, 46, 20, 16], by decide +kernel⟩
def init : Program := ⟨creation, [1083, 1058, 1034, 1026, 996, 952, 938, 931, 922, 904, 895, 873, 856, 839, 822, 818, 813, 774, 758, 752, 741, 733, 716, 643, 638, 633, 587, 520, 481, 475, 414, 398, 382, 338, 303, 277, 251, 225, 199, 173, 147, 121, 117, 87], by decide +kernel⟩

theorem copied : (creation.drop 101).take 999 = runtime := by decide +kernel

-- The byte ranges used by the dispatcher come from this very same image.
theorem linked : Dispatch.erc20.im.all (fun (i,xs) =>
    (runtime.drop i).take xs.length == xs) = true := by decide +kernel

def num (xs : Bytes) := xs.foldl (fun n x => n*256+x) 0

abbrev Continuation := Bytes → List Nat → Mem → Store → List Log → Out

def exec (p : Program) (e : Env) : Nat → Continuation
  | 0, _, _, _, _, _ => .invalid
  | f+1, code, stack, m, st, logs =>
    let next := exec p e f
    let jump := fun pc s => if pc ∈ p.targets then next (p.code.drop pc) s m st logs else .invalid
    match code, stack with
    | 0x01::r, x::y::s => next r ((x+y)%M::s) m st logs
    | 0x02::r, x::y::s => next r ((x*y)%M::s) m st logs
    | 0x03::r, x::y::s => next r ((x+M-y)%M::s) m st logs
    | 0x06::r, x::y::s => next r ((if y = 0 then 0 else x%y)::s) m st logs
    | 0x10::r, x::y::s => next r (flag (x < y)::s) m st logs
    | 0x14::r, x::y::s => next r (flag (x = y)::s) m st logs
    | 0x15::r, x::s => next r (flag (x = 0)::s) m st logs
    | 0x18::r, x::y::s => next r ((x ^^^ y)::s) m st logs
    | 0x19::r, x::s => next r ((M-1-x)::s) m st logs
    | 0x1b::r, x::y::s => next r (((y <<< x)%M)::s) m st logs
    | 0x1c::r, x::y::s => next r ((y >>> x)::s) m st logs
    | 0x20::r, 0::64::s => next r (e.hash m.a m.b::s) m st logs
    | 0x33::r, s => next r (e.caller::s) m st logs
    | 0x34::r, s => next r (e.input.value::s) m st logs
    | 0x35::r, x::s => next r (e.input.load x::s) m st logs
    | 0x36::r, s => next r (e.input.size::s) m st logs
    -- CODECOPY immediately followed by PUSH0 RETURN of the copied slice.
    | 0x39::0x5f::0xf3::_, 0::off::n::size::_ =>
      if n = size ∧ off+n ≤ p.code.length then .ok ((p.code.drop off).take n) logs st else .invalid
    | 0x50::r, _::s => next r s m st logs
    | 0x52::r, 0::x::s => next r s {m with a := x} st logs
    | 0x52::r, 32::x::s => next r s {m with b := x} st logs
    | 0x52::r, 64::x::s => next r s {m with c := x} st logs
    | 0x52::r, 96::x::s => next r s {m with d := x} st logs
    | 0x54::r, x::s => next r (st x::s) m st logs
    | 0x55::r, x::y::s => if e.static then .forbidden else next r s m (put st x y) logs
    | 0x56::_, pc::s => jump pc s
    | 0x57::r, pc::x::s => if x = 0 then next r s m st logs else jump pc s
    | 0x5b::r, s => next r s m st logs
    | 0x5f::r, s => next r (0::s) m st logs
    | 0x80::r, x::s => next r (x::x::s) m st logs
    | 0x81::r, x::y::s => next r (y::x::y::s) m st logs
    | 0x82::r, x::y::z::s => next r (z::x::y::z::s) m st logs
    | 0x83::r, a::b::c::v::s => next r (v::a::b::c::v::s) m st logs
    | 0x85::r, a::b::c::d::u::v::s => next r (v::a::b::c::d::u::v::s) m st logs
    | 0x90::r, x::y::s => next r (y::x::s) m st logs
    | 0x91::r, x::y::z::s => next r (z::y::x::s) m st logs
    | 0xa3::r, 0::32::t::x::y::s =>
      if e.static then .forbidden else next r s m st (logs ++ [⟨e.self,[t,x,y],word m.a⟩])
    | 0xf3::_, 0::32::_ => .ok (word m.a) logs st
    | 0xf3::_, 0::96::_ => .ok (word m.a ++ word m.b ++ word m.c) logs st
    | 0xfd::_, 0::0::_ => .revert []
    | 0xfd::_, 28::36::_ => .revert (selector m.a ++ word m.b)
    | 0xfd::_, 28::100::_ => .revert (selector m.a ++ word m.b ++ word m.c ++ word m.d)
    | op::r, s =>
      if width op > 0 then next (r.drop (width op)) (num (r.take (width op))::s) m st logs
      else .invalid
    | _, _ => .invalid

-- The public execution semantics is one uninterrupted run from PC 0.
def run (e : Env) (st : Store) := exec live e 192 runtime [] {} st []

-- Remaining step budgets at proof boundaries. Direct.lean checks these
-- equalities against the uninterrupted run, including the stack and memory.
def remaining : Nat → Nat
  | 343 | 572 => 153
  | 401 | 440 => 159
  | 249 | 293 => 165
  | 214 | 309 => 160
  | 694 => 154
  | _ => 0

def body (e : Env) (st : Store) (pc : Nat) (s : List Nat) :=
  exec live e (remaining pc) (runtime.drop pc) s {} st []

def call (e : Env) (st : Store) : Out :=
  match Dispatch.run Dispatch.erc20.im e.input 4 0 [] with
  | .enter pc s => body e st pc s
  | .revert => .revert []
  | .invalid => .invalid

def deploy (h : Hash) (self sender value : Nat) :=
  exec init ⟨h,self,sender,Dispatch.calldata [] value,false⟩ 64 creation [] {} (fun _ => 0) []

end Fixed
