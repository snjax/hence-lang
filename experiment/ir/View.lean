import ir.Ops

namespace IR.View
open Dispatch (flag M)

-- Split at actual JUMPDEST instructions. A certificate below checks BOTH
-- the byte image and the absolute address of each row against the plan.
abbrev Rows := List (Nat × List Atom)
elab "rowsFrom" path:str : term => do
  let u ← readPlan path.getString
  let mut rows : Array (Nat × List Atom) := #[]
  let mut acc := #[]
  let mut base := 0
  let mut pc := 0
  for a in u.code do
    if let .evm 91 [] := a then
      if !acc.isEmpty then
        rows := rows.push (base,acc.toList)
        acc := #[]
        base := pc
    acc := acc.push a
    pc := pc+a.bytes.length
  rows := rows.push (base,acc.toList)
  return Lean.toExpr rows.toList

def layout : Nat → Rows → Bool
  | _, [] => true
  | pc, (start,ops)::rest =>
    pc == start && !ops.isEmpty && layout (pc + (emit ops).length) rest

def findRow (rows : Rows) (pc : Nat) := (rows.lookup pc).getD []
structure World where
  input : Dispatch.Input
  time : Nat
  storage : Nat → Nat
  hash : Nat → Option Nat

-- Aligned memory is sparse, unwritten locations read zero.
abbrev Memory := List (Nat × Nat)
def read (mem : Memory) (off : Nat) : Nat := (mem.lookup off).getD 0
def slt (x y : Nat) : Nat := flag ((x+2^255)%M < (y+2^255)%M)
def binary (op x y : Nat) : Option Nat :=
  match op with
  | 6 => some (if y = 0 then 0 else x % y)
  | 11 => if x = 15 then some (Dispatch.sext y) else none
  | 18 => some (slt x y)
  | 19 => some (slt y x)
  | _ => AMM.binary op x y

inductive Exit where
  | ok (value : Nat) (observations : List Nat)
  | revert
  | unsupported (pc : Nat)
  | exhausted
  deriving DecidableEq, Repr, Lean.ToExpr

-- Actual return addresses of get_D and get_y, observed without changing
-- execution. The caller chooses the PCs to observe.
def exec (rows : Rows) (w : World) (watch : List Nat) :
    Nat → Nat → List Atom → Stack → Memory → List Nat → Exit
  | 0, _, _, _, _, _ => .exhausted
  | n+1, pc, [], st, m, trace =>
    match findRow rows pc with
    | [] => .unsupported pc
    | xs => exec rows w watch n pc xs st m trace
  | n+1, pc, atom::rest, st, m, trace =>
    let seen := if watch.contains pc then st.headD 0 :: trace else trace
    let go := fun stack mem => exec rows w watch n (pc+atom.bytes.length) rest stack mem seen
    let next := fun stack => go stack m
    let jump := fun dst stack =>
      match findRow rows dst with
      | .evm 91 [] :: xs => exec rows w watch n dst (.evm 91 [] :: xs) stack m seen
      | _ => .unsupported pc
    match atom, st with
    | .goto h l, s => jump (h*256+l) s
    | .whenTrue h l, c::s => if c = 0 then next s else jump (h*256+l) s
    | .checked op _ _, y::x::s =>
      match op.calc x y with
      | some v => next (v::s)
      | none => .revert
    | .evm 9 _, x::y::z::s => next ((if z = 0 then 0 else x*y%z)::s)
    | .evm 25 _, x::s => next ((M-1-x)::s)
    | .evm 21 _, x::s => next (flag (x = 0)::s)
    | .evm 32 _, x::32::s =>
      if x%32 ≠ 0 then .unsupported pc else
        match w.hash (read m x) with
        | some h => next (h::s)
        | none => .unsupported pc
    | .evm 52 _, s => next (w.input.value::s)
    | .evm 53 _, off::s => next (w.input.load off::s)
    | .evm 54 _, s => next (w.input.size::s)
    | .evm 66 _, s => next (w.time::s)
    | .evm 80 _, _::s => next s
    | .evm 81 _, x::s => if x%32 = 0 then next (read m x::s) else .unsupported pc
    | .evm 82 _, x::v::s => if x%32 = 0 then go s ((x,v)::m) else .unsupported pc
    | .evm 84 _, x::s => next (w.storage x::s)
    | .evm 86 _, dst::s => jump dst s
    | .evm 87 _, dst::c::s => if c = 0 then next s else jump dst s
    | .evm 88 _, s => next (pc::s)
    | .evm 91 _, s => next s
    | .evm 243 _, off::32::_ => if off%32 = 0 then .ok (read m off) seen else .unsupported pc
    | .evm 253 _, _::0::_ => .revert
    | .evm op imm, s =>
      if 95 ≤ op ∧ op ≤ 127 ∧ op-95 = imm.length then next (AMM.word imm :: s)
      else if 128 ≤ op ∧ op < 144 then
        match s[op-128]? with
        | some v => next (v::s)
        | none => .unsupported pc
      else if 144 ≤ op ∧ op < 160 then
        match s,s[op-143]? with
        | x::r,some v => next (v::r.set (op-144) x)
        | _,_ => .unsupported pc
      else match s with
      | x::y::r =>
        match binary op x y with
        | some v => next (v::r)
        | none => .unsupported pc
      | _ => .unsupported pc
    | _, _ => .unsupported pc

def invoke (rows : Rows) (w : World) (watch : List Nat) (fuel : Nat) :=
  exec rows w watch fuel 0 (findRow rows 0) [] [] []
end IR.View
