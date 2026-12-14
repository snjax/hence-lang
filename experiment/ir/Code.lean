import Lean

namespace IR
inductive Op | plus | minus | times | div
  deriving Lean.ToExpr, Repr, DecidableEq

-- A checked operation consumes [y,x,...]. Its error edge is explicit.
-- Ordinary single instructions retain their immediate bytes and PUSH width.
inductive Atom
  | evm (opcode : Nat) (immediate : List Nat)
  | goto (hi lo : Nat)
  | whenTrue (hi lo : Nat)
  | checked (op : Op) (hi lo : Nat)
  deriving Lean.ToExpr, Repr

def Atom.bytes : Atom → List Nat
  | .evm b imm => b :: imm
  | .goto h l => [97,h,l,86]
  | .whenTrue h l => [97,h,l,87]
  | .checked .plus h l => [129,1,128,145,17,97,h,l,87]
  | .checked .minus h l => [128,130,16,97,h,l,87,144,3]
  | .checked .times h l => [128,130,2,130,21,130,132,131,4,20,23,21,97,h,l,87,145,80,80]
  | .checked .div h l => [128,21,97,h,l,87,144,4]

def emit : List Atom → List Nat
  | [] => []
  | x::xs => x.bytes ++ emit xs

theorem emit_append (a b : List Atom) : emit (a ++ b) = emit a ++ emit b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [emit, ih]

def parseAtom (s : String) : Except String Atom := do
  let fields := s.splitOn "."
  let values ← fields.tail.mapM fun x => do
    let some n := x.toNat? | throw s!"expected byte in {s}"
    if n > 255 then throw s!"byte out of bounds in {s}"
    pure n
  match fields.head?, values with
  | some "i", b::imm =>
    let n := if 96 ≤ b ∧ b ≤ 127 then b-95 else 0
    if n != imm.length then throw s!"invalid instruction {s}"
    return .evm b imm
  | some "j", [h,l] => return .goto h l
  | some "b", [h,l] => return .whenTrue h l
  | some "add", [h,l] => return .checked .plus h l
  | some "sub", [h,l] => return .checked .minus h l
  | some "mul", [h,l] => return .checked .times h l
  | some "div", [h,l] => return .checked .div h l
  | _, _ => throw s!"invalid block operation {s}"

structure UnitCode where
  code : List Atom
  data : List Nat
  init : List Nat
  trailer : List Nat
  deriving Lean.ToExpr

def UnitCode.runtime (u : UnitCode) := emit u.code ++ u.data
def UnitCode.creation (u : UnitCode) := u.init ++ u.runtime ++ u.trailer

def readPlan (path : String) : IO UnitCode := do
  let mut ops := #[]
  let mut pc := 0
  let mut sections := #[]
  for line in (← IO.FS.lines path) do
    let fields := line.splitOn " "
    if fields.head? == some "bytes" then
      let mut data := #[]
      for b in fields.tail do
        let some n := b.toNat? | throw (IO.userError "bad data")
        if n > 255 then throw (IO.userError "invalid data")
        data := data.push n
      sections := sections.push data.toList
    else
      if !sections.isEmpty || fields.head? != some (toString pc) then
        throw (IO.userError s!"layout mismatch at {pc}")
      for f in fields.tail do
        match parseAtom f with
        | .ok atom =>
          ops := ops.push atom
          pc := pc + atom.bytes.length
        | .error e => throw (IO.userError e)
  let [d,i,t] := sections.toList | throw (IO.userError "missing sections")
  return ⟨ops.toList,d,i,t⟩

elab "irFrom" path:str : term => do
  return Lean.toExpr (← readPlan path.getString)

def hex (bs : List Nat) : String := Id.run do
  let mut s := "0x"
  let alphabet := "0123456789abcdef".toList.toArray
  for b in bs do
    s := (s.push alphabet[b/16]!).push alphabet[b%16]!
  return s ++ "\n"
end IR

def main (args : List String) : IO Unit := do
  for base in args do
    let u ← IR.readPlan (base ++ ".plan")
    IO.FS.writeFile (base ++ ".runtime.hex") (IR.hex u.runtime)
    IO.FS.writeFile (base ++ ".creation.hex") (IR.hex u.creation)
    IO.println s!"{base}: {u.code.length} operations, {u.runtime.length} runtime, {u.creation.length} creation"
