import Hence.DSL.Source.Factory
import Hence.IR.Auto.ProxyWidths

open Lean Hence IR.Auto.ProxyWidths

structure Trial where
  first : String
  second : String
  mode : String
  cells : List Nat
  accept : Bool
  deriving FromJson

def contract (path : String) : IO DSL.Contract := do
  let raw := (← IO.FS.readBinFile path).data.toList.map UInt8.toNat
  if let .ok p := DSL.Source.parse raw then return p.contract
  let .ok f := DSL.Source.Factory.parse raw | throw (IO.userError s!"invalid source {path}")
  return f.program.contract

def main : IO Unit := do
  let raw ← (← IO.getStdin).readToEnd
  let trials ← IO.ofExcept (Json.parse raw >>= fromJson? (α := List Trial))
  for x in trials do
    let mode ← match x.mode with
      | "high" => pure IR.Bucket.Mode.high
      | "low" => pure IR.Bucket.Mode.low
      | "divisor" => pure (IR.Bucket.Mode.divisor 32)
      | _ => throw (IO.userError "unrecognized mode")
    unless x.cells.all (· < 256) do throw (IO.userError "expected bytes")
    let t : Table := ⟨mode,x.cells.map Nat.toUInt8⟩
    let a ← contract x.first
    let b ← contract x.second
    unless t.check a b == x.accept do
      throw (IO.userError s!"{a.name}/{b.name}, {x.mode}: expected {x.accept}")
    if x.accept then
      for m in a.methods ++ b.methods do
        let tag := EVM.write 4 (EVM.methodID m.toSignature.canonical)
        let full := tag ++ List.replicate (32 * m.inputs.length) 0x12
        for n in [:full.length] do
          unless t.forward (full.take n) == full.take n do
            throw (IO.userError s!"changed short input for {m.name} at {n}")
        unless t.forward (full ++ List.replicate 4096 0xff) == full do
          throw (IO.userError s!"wrong width for {m.name}")
  IO.println s!"Checked {trials.length} proxy width tables against parsed sources"
