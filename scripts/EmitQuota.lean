import FormalEVM.Upgrade.Template

/- Private line protocol for quota.py. All package contents are regenerated
   from declarations in the parameterized Lean template. -/
open FormalEVM FormalEVM.Upgrade.Template

private def hex (bs : EVM.Bytes) : String :=
  String.join (bs.map fun b => (if b.toNat < 16 then "0" else "") ++
    String.ofList (Nat.toDigits 16 b.toNat))

private def address (s : String) : IO World.Address := do
  let some n := s.toNat? | throw (IO.userError "Expected an address in decimal")
  if h : n < 2^160 then return ⟨n,h⟩
  throw (IO.userError "Address out of range")

private def row (fields : List String) : IO Unit :=
  IO.println (String.intercalate "\t" fields)

def main (args : List String) : IO Unit := do
  let [mode,owner,dest,one,two] := args |
    throw (IO.userError "Expected schedule, creator, proxy, first, second")
  let schedule : Schedule ← match mode with
    | "spending" => pure .spending
    | "reporting" => pure .reporting
    | _ => throw (IO.userError "Invalid migration schedule")
  let p : Plan := ⟨schedule,← address owner,← address dest,⟨← address one,← address two⟩⟩
  unless p.valid do throw (IO.userError "Invalid deployment")
  for im in p.images do
    row ["image",toString im.destination.val,hex im.init,hex im.runtime,toString im.required]
  for r in p.schedule.entries do
    let info := describe r
    row ["function",info.name,String.intercalate "," info.inputs,
      String.intercalate "," info.outputs,info.mutability,toString info.selector]
  for phase in p.schedule.phases do
    row ("phase" :: phase.map fun r => toString r.id)
  let slots := p.schedule.storage
  row ("storage" :: [slots.route,slots.administrator,slots.grant,slots.debit,slots.stride,
    slots.marker.getD 0,slots.scale.getD 0].map toString)
