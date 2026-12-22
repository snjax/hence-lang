import Hence.DSL.Source.Factory
import Hence.IR.Auto.ProxyPrepare
import Hence.IR.Auto.ProxyGate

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

section
open Proof.Account.Proxy World World.Execution

-- Test only the prefix through DELEGATECALL, with a reachable administrative
-- JUMPDEST. The five-byte case starts after the gate has already run.
def checkedPrefix (t : Table) (bytes : Bytes) (base : Nat) : IO (Config × Bytes × Bytes) := do
  let d : Config := ⟨100,301,302,base != 0⟩
  let old := if base == 0 then d.runtime else d.gatedRuntime
  let pc := Prepare.adminPC base (some t)
  let header := (old.take (base+14)).set (base+12) pc.toUInt8
  let body := [0x60,d.width.toUInt8,0x5f] ++ bytes ++ [0x80,0x5f,0x5f,0x37]
  let c := header ++ body ++ ((old.drop (base+22)).take 50) ++ List.replicate 11 0 ++ [0x5b]
  let check := fun code => Prepare.check d (some t) code base
  unless Prepare.check d none old base && check c do
    throw (IO.userError "prefix rejected")
  if Prepare.check d none c base || check old || check (c.take pc) ||
      Prepare.check d (some t) c (base+1) then
    throw (IO.userError "accepted wrong copy strategy, missing destination or displaced prefix")
  for k in [base:Prepare.delegatePC base (some t)+1] do
    if check (c.set k (c[k]! ^^^ 1)) then
      throw (IO.userError s!"accepted changed proxy prefix byte {k}")
  -- upgrade() with trailing data still jumps before any copy or slot access.
  let raw := EVM.write 4 selector ++ List.replicate 128 0xff
  let j : State := {ledger := {state := {current := fun _ _ => 0}, code := fun _ => c}}
  let mut p := Prepare.entry j ⟨300,300,201,0,raw,30,false⟩ base
  for _ in [:8] do
    let .next q := step p | throw (IO.userError "unexpected upgrade routing halt")
    p := q
  unless p.cpu.pc == pc && p.cpu.memory == [] && p.cpu.stack == [] &&
      p.env.gas == 0 && p.env.data == raw && !(p.journal.warmSlot 300 tag) do
    throw (IO.userError "wrong upgrade destination, charge or state")
  return (d,old,c)

def runPrefix (d : Config) (c : Bytes) (base : Nat) (mode : Prepare.Mode)
    (raw data : Bytes) (warm : Bool) (v : Nat) : IO Unit := do
  let j : State :=
    { ledger := {state := {current := fun _ _ => v}, code := fun _ => c}
      warmSlot := fun _ _ => warm }
  let (offset,extra) := match mode with
    | none => (0,0)
    | some t => match t.mode with | .high => (46,40) | _ => (49,46)
  let cost := 66 + extra + copyFee data + EVM.Storage.sloadCost warm
  let pc := base+71+offset
  for gas in [cost-1,cost,cost+53] do
    let f : Frame := ⟨300,300,201,0,raw,gas,false⟩
    unless Prepare.price j f mode == cost && Prepare.delegatePC base mode == pc do
      throw (IO.userError "incorrect proxy prefix price or destination")
    let mut p := Prepare.entry j f base
    let mut failed := false
    for _ in [:50] do
      if p.cpu.pc == pc then break
      match step p with
      | .halt .exception 0 => failed := true; break
      | .next q => p := q
      | _ => throw (IO.userError "unexpected proxy prefix halt")
    if gas < cost then
      unless failed && p.cpu.pc == pc-1 do throw (IO.userError "incorrect low-gas halt")
    else if failed || p.cpu.pc != pc || p.cpu.stack != [gas-cost,301+v,0,data.length,0,d.width] ||
        p.cpu.memory != data || p.env.gas != gas-cost || p.env.data != raw ||
        !(p.journal.warmSlot 300 tag) then
      throw (IO.userError "incorrect pre-DELEGATECALL state")

def prefixes (t : Table) (bytes : Bytes) (calls : List Bytes) : IO Unit := do
  for base in [0,5] do
    let (d,old,c) ← checkedPrefix t bytes base
    for full in calls do
      for (warm,v) in [(true,0),(false,1)] do
        for raw in [full.take 3,full.take (full.length-1),full,full ++ List.replicate 4096 0xff] do
          runPrefix d old base none raw raw warm v
          runPrefix d c base (some t) raw (raw.take full.length) warm v

end

def main : IO Unit := do
  let raw ← (← IO.getStdin).readToEnd
  let trials ← IO.ofExcept (Json.parse raw >>= fromJson? (α := List Trial))
  let mut inputs := 0
  let mut methods := 0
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
      let mut calls := []
      for m in a.methods ++ b.methods do
        let tag := EVM.write 4 (EVM.methodID m.toSignature.canonical)
        let full := tag ++ List.replicate (32 * m.inputs.length) 0x12
        calls := full :: calls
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
      prefixes t (x.block.map Nat.toUInt8) calls
      methods := methods + calls.length
  let accepted := trials.filter (·.accept)
  IO.println s!"Checked {trials.length} width proposals, {accepted.length} blocks and {inputs} inputs at both gas limits"
  IO.println s!"Checked full/bounded proxy prefixes for {methods} methods at three gas limits"
