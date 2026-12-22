import Hence.DSL.Source.Factory
import Hence.IR.Auto.BoundedMigration
import Hence.IR.Auto.ProxyGate

open Lean Hence IR.Auto.ProxyWidths

structure Relay where
  gated : Bool
  wide : Bool
  migration : Bool
  code : List Nat
  deriving FromJson

structure Trial where
  relays : List Relay
  first : String
  second : String
  mode : String
  cells : List Nat
  block : List Nat
  accept : Bool
  compact : Bool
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
  if size == 50 && Block.check {t with mode := .shift 27} (code.set (3+36) 251) 3 then
    throw (IO.userError "accepted unsupported shift with matching bytecode")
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

open IR.Auto

-- The switch-only migration isolates the one-shot guard and version commit.
def checkedAdmin (t : Table) (d : Config) (c : Bytes) (upgrade : Bool) : IO Unit := do
  let check := Migration.Admin.check d (some t)
  unless check c == upgrade do throw (IO.userError "wrong migration guard classification")
  unless upgrade do return
  let pc := Prepare.adminPC 0 (some t)
  let entry := Migration.Admin.entry (some t)
  if Migration.Admin.check d none c || entry != pc + 44 || check (c.take (entry-1)) then
    throw (IO.userError "accepted displaced or truncated guard")
  -- The delegated typed-error path between pc+36 and pc+40 is skipped.
  for k in List.range 14 ++ List.range' (pc-4) 40 ++ List.range' (pc+40) 4 do
    if check (c.set k (c[k]! ^^^ 1)) then
      throw (IO.userError s!"accepted changed migration guard byte {k}")
  let runSwitch := fun (caller value version : Nat) (static : Bool) (gas : Nat)
      (expected : EVM.Result) (after : Nat) => do
    let i : EVM.Input := ⟨EVM.write 4 selector ++ List.replicate 128 0xff,value⟩
    let e : EVM.Storage.Env := {caller,static,original := fun _ => version}
    let s : EVM.Storage.State := {current := e.original}
    let (outcome,post) := EVM.Storage.run c i e gas s
    unless outcome == expected && post.current tag == after do
      throw (IO.userError s!"wrong version switch result at {gas} gas")
  runSwitch 100 0 0 false 22198 (.done false [] 0) 1
  runSwitch 100 0 0 false 22197 .exception 0
  runSwitch 100 0 1 false 2195 (.done true [] 0) 1
  runSwitch 100 0 1 false 2194 .exception 1
  runSwitch 100 0 0 true 30000 .exception 0
  runSwitch 101 0 0 false 65 (.done true [] 0) 0
  runSwitch 100 1 0 false 65 (.done true [] 0) 0

def checkedRelay (t : Table) (spec : Relay) : IO (Config × Bytes × Bytes) := do
  unless spec.code.all (· < 256) do throw (IO.userError "expected relay bytes")
  let d : Config := ⟨100,301,302,spec.wide⟩
  let base := if spec.gated then 5 else 0
  let old := if spec.gated then d.gatedRuntime else d.runtime
  let pc := Prepare.adminPC base (some t)
  let c := spec.code.map Nat.toUInt8
  checkedAdmin t d c spec.migration
  let check := BoundedRelay.check d t spec.gated
  unless Prepare.check d none old base && check c do
    throw (IO.userError "relay rejected")
  if Prepare.check d none c base || check old || check (c.take pc) ||
      Prepare.check d (some t) c (base+1) then
    throw (IO.userError "accepted wrong copy strategy, missing destination or displaced prefix")
  let stop := BoundedRelay.rejectPC t base
  let fail := BoundedRelay.failurePC d t base
  let gate := if spec.gated && spec.wide then List.range' stop 4 else []
  for k in List.range stop ++ List.range' fail 4 ++ gate do
    if check (c.set k (c[k]! ^^^ 1)) then
      throw (IO.userError s!"accepted changed proxy relay byte {k}")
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

-- Compare a prediction from the unpadded input with both EVM executions.
def compareRelay (t : Table) (d : Config) (gated : Bool) (c full : Bytes) : IO Unit := do
  let state := fun (impl : Bytes) (depth lock version : Nat) =>
    ({ ledger := {state := {current := fun _ k => if k == tag then version else 0,
                             transient := fun _ _ => lock},
                  code := fun a => if a == 300 then c else impl}
       depth } : State)
  let frame : Frame := ⟨300,300,201,0,full,30000,false⟩
  let compare := fun (j : State) (f : Frame) => do
    let some a := BoundedRelay.play d t gated j f | throw (IO.userError "missing prediction")
    for data in [f.data, f.data ++ List.replicate 256 0xff] do
      let some b := run j {f with data} | throw (IO.userError "unsupported relay")
      unless a.exit == b.exit && a.gasLeft == b.gasLeft && a.observed == b.observed &&
          a.pending.ledger.state.current 300 0 == b.pending.ledger.state.current 300 0 &&
          a.pending.warmSlot 300 tag == b.pending.warmSlot 300 tag do
        throw (IO.userError s!"wrong relay prediction with {f.gas} gas")
  let size : Bytes := [0x36,0x5f,0x52,0x60,32,0x5f]
  for impl in [size ++ [0xf3],size ++ [0xfd],[0xfe],[0x60,31,0x5f,0x55,0]] do
    compare (state impl 0 0 1) frame
  -- Child STOP returns all gas. Depth refusal takes one extra gas to revert.
  for depth in [0,1024] do
    let j := state [0] depth 0 0
    let cost := Prepare.price j frame (some t) + fee d j (BoundedRelay.model t frame)
      + (if gated then 115 else 0) + (if depth == 0 then 20 else 21)
    for gas in [cost-1,cost] do compare j {frame with gas}
  let admin := {frame with data := EVM.write 4 selector}
  if (BoundedRelay.play d t gated (state [0] 0 0 0) admin).isSome ||
      (BoundedRelay.play d t gated (state [0x60,101,0x5f,0xf3] 0 0 0) frame).isSome then
    throw (IO.userError "predicted an open upgrade or oversized return data")
  if gated then
    compare (state [0] 0 0 0) {frame with gas := 114}
    for gas in [119,120] do compare (state [0] 0 1 0) {admin with gas}

-- The table alone only restricts input lengths. Check that a change to
-- either approved contract cannot silently widen the returned data.
def checkResponses (t : Table) (a : DSL.Contract) : IO Unit := do
  let some m := a.methods.head? | throw (IO.userError "expected a method")
  let d : Config := ⟨100,301,302,true⟩
  let compact := {d with wide := false}
  let base : DSL.Contract := {name := "Example", methods := [
    {m with output := .uint, mutability := .view, body := [], result := .lit 0}]}
  let inputs := fun cfg => BoundedABI.inputs cfg t []
  unless inputs compact base base do throw (IO.userError "rejected scalar baseline")
  let dynamic := {base with methods := [
    {m with output := .string, mutability := .view, body := [], result := .text "dynamic"}]}
  unless dynamic.valid && t.check base dynamic && !(inputs d base dynamic || inputs d dynamic base) do
    throw (IO.userError "accepted dynamic return")
  for n in [0,3,4] do
    let x := {base with errors := [⟨"Denied",List.replicate n .uint⟩]}
    unless x.valid && t.check x base && !(inputs compact x base || inputs compact base x) &&
        inputs d x base == (n <= 3) && inputs d base x == (n <= 3) do
      throw (IO.userError s!"wrong rejection bound on {n} error arguments")
  if inputs {d with first := 10} base base || inputs {d with second := 10} base base ||
      inputs {d with first := d.admin} base base || inputs {d with second := d.first} base base ||
      BoundedABI.inputs d t (List.replicate 24577 0) base base then
    throw (IO.userError "accepted invalid address or oversized runtime")

def prefixes (t : Table) (specs : List Relay) (calls : List Bytes)
    (a b : DSL.Contract) (compact : Bool) : IO Unit := do
  checkResponses t a
  let some first := calls.head? | throw (IO.userError "no relay calls")
  unless specs.length == 6 do throw (IO.userError "missing relay layout")
  for spec in specs do
    let (d,old,c) ← checkedRelay t spec
    unless BoundedABI.check d t spec.gated c a b == (spec.wide || compact) do
      throw (IO.userError s!"wrong ABI classification on {a.name}/{b.name}")
    if BoundedABI.check d t (!spec.gated) c a b ||
        BoundedABI.check {d with first := 303} t spec.gated c a b then
      throw (IO.userError "accepted displaced gate or changed implementation")
    compareRelay t d spec.gated c first
    if spec.migration || spec.gated != spec.wide then continue
    let base := if spec.gated then 5 else 0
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
    let mode ← match x.mode.splitOn " " with
      | ["high"] => pure Index.high
      | ["low"] => pure Index.low
      | ["shift", k] => do
        let some n := k.toNat? | throw (IO.userError "expected shift")
        pure (Index.shift n)
      | _ => throw (IO.userError "unrecognized mode")
    unless (x.cells ++ x.block).all (· < 256) do throw (IO.userError "expected bytes")
    let t : Table := ⟨mode,x.cells.map Nat.toUInt8⟩
    let a ← contract x.first
    let b ← contract x.second
    unless t.check a b == x.accept do
      throw (IO.userError s!"{a.name}/{b.name}, {x.mode}: expected {x.accept}")
    unless IR.Auto.BoundedABI.inputs ⟨100,301,302,true⟩ t [] a b == x.accept do
      throw (IO.userError s!"invalid binding for {a.name}/{b.name}")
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
      prefixes t x.relays calls a b x.compact
      methods := methods + calls.length
  let accepted := trials.filter (·.accept)
  IO.println s!"Checked {trials.length} width proposals, {accepted.length} blocks and {inputs} inputs at both gas limits"
  IO.println s!"Checked full/bounded proxy prefixes for {methods} methods at three gas limits"
  IO.println s!"Checked ABI binding, byte mutations, routing, delegate results and gas on {accepted.length * 6} relay layouts"
  IO.println s!"Checked one-time admin guards and version switches on {accepted.length * 2} migration layouts"
