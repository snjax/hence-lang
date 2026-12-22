import Hence.DSL.Source.Factory
import Hence.IR.Auto.ProxyLength

open Lean Hence IR.Auto.ProxyWidths

structure Trial where
  first : String
  second : String
  mode : String
  cells : List Nat
  block : List Nat
  accept : Bool
  deriving FromJson

def contract (path : String) : IO DSL.Contract := do
  let raw := (← IO.FS.readBinFile path).data.toList.map UInt8.toNat
  if let .ok p := DSL.Source.parse raw then return p.contract
  let .ok f := DSL.Source.Factory.parse raw | throw (IO.userError s!"invalid source {path}")
  return f.program.contract

-- Preserve both stack arguments to RETURN. The harness adds 5 gas before
-- the block (PUSH1 32, PUSH0) and 8 after it (PUSH0, MSTORE, RETURN).
def checkedBlock (t : Table) (bytes : EVM.Bytes) : IO EVM.Bytes := do
  let code := [0x60,32,0x5f] ++ bytes ++ [0x5f,0x52,0xf3]
  let (size,fee) := match t.mode with
    | .high => (47,41)
    | _ => (50,47)
  unless bytes.length == size && Block.size t == size && Block.fee t == fee &&
      Block.check t code 3 do
    throw (IO.userError "invalid length block or price")
  let alt : Table := {t with mode := match t.mode with | .high => .low | _ => .high}
  if Block.check alt code 3 || Block.check t code 2 || Block.check t (code.take (3 + size - 1)) 3 then
    throw (IO.userError "accepted wrong mode, displaced or truncated block")
  for k in [:size] do
    let corrupt := code.set (k+3) (code[k+3]! ^^^ 1)
    if Block.check t corrupt 3 then
      throw (IO.userError s!"accepted changed length block byte {k}")
  return code

def runBlock (t : Table) (code data : EVM.Bytes) (n : Nat) : IO Unit := do
  let gas := Block.fee t + 13
  unless EVM.run code ⟨data,0⟩ gas == .done false (EVM.write 32 n) 0 &&
      EVM.run code ⟨data,0⟩ (gas-1) == .exception do
    throw (IO.userError s!"wrong length or price at {data.length} bytes, expected {n}")

def main : IO Unit := do
  let raw ← (← IO.getStdin).readToEnd
  let trials ← IO.ofExcept (Json.parse raw >>= fromJson? (α := List Trial))
  let mut inputs := 0
  for x in trials do
    let mode ← match x.mode with
      | "high" => pure IR.Bucket.Mode.high
      | "low" => pure IR.Bucket.Mode.low
      | "divisor" => pure (IR.Bucket.Mode.divisor 32)
      | _ => throw (IO.userError "unrecognized mode")
    unless (x.cells ++ x.block).all (· < 256) do throw (IO.userError "expected bytes")
    let t : Table := ⟨mode,x.cells.map Nat.toUInt8⟩
    let a ← contract x.first
    let b ← contract x.second
    unless t.check a b == x.accept do
      throw (IO.userError s!"{a.name}/{b.name}, {x.mode}: expected {x.accept}")
    if x.accept then
      let code ← checkedBlock t (x.block.map Nat.toUInt8)
      for m in a.methods ++ b.methods do
        let tag := EVM.write 4 (EVM.methodID m.toSignature.canonical)
        let full := tag ++ List.replicate (32 * m.inputs.length) 0x12
        inputs := inputs + full.length + 2
        for n in [:full.length] do
          runBlock t code (full.take n) n
          unless t.forward (full.take n) == full.take n do
            throw (IO.userError s!"changed short input for {m.name} at {n}")
        let padded := full ++ List.replicate 4096 0xff
        runBlock t code full full.length
        runBlock t code padded full.length
        unless t.forward padded == full do
          throw (IO.userError s!"wrong width for {m.name}")
  let accepted := trials.filter (·.accept)
  IO.println s!"Checked {trials.length} width proposals, {accepted.length} blocks and {inputs} inputs at both gas limits"
