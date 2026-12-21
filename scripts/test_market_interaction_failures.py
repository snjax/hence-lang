"""Exercise rejection discovery at PC zero across reads, payments and nested failures."""
import subprocess

import market_replay as replay
from test_market_word_bounds import bounded
from verify_market_entry import INTERACTION_FAILURE


def frames(plan):
    # Select by lowered role, including both add-liquidity branches.
    selectors = replay.market.entries(plan)
    lp = plan["liquidity"]
    issue = lp["issue"]["name"]
    yield 0, [], 5, 20, 0
    yield selectors[issue][0], [1, 9, 1000], 7, 20, 0
    yield selectors[issue][0], [1, 9, 1000], lp["minimum"], 0, 0
    yield selectors[lp["burn"]["name"]][0], [7, 6, 1, 1000], 0, 20, 100
    for row in plan["direct"]:
        to = [600] if row["recipient"] is not None else []
        args, value, other = {
            "ethInput": ([1, 1000], 5, 0),
            "ethOutput": ([1, 1000], 5, 100),  # refund to sender even on Transfer
            "tokenInput": ([5, 1, 1000], 0, 600 if to else 100),
            "tokenOutput": ([2, 9, 1000], 0, 600 if to else 100),
        }[row["path"]]
        yield selectors[row["name"]][0], args + to, value, 20, other
    for row in plan["routes"]:
        to = [600] if row["recipient"] is not None else []
        args = [5, 7, 2, 1000] + to + [700 if row["lookup"] else 500]
        yield selectors[row["name"]][0], args, 0, 20, 500


CHECKS = """
-- Rebase the common gate, hide opcodes in full and truncated PUSH data
-- and place each forbidden instruction exactly after the immediate.
def smallScan (n gap : Nat) (op : UInt8) : Bool :=
  let push := UInt8.ofNat (96 + n)
  let data := List.replicate (n+1) op
  let dst := 5 + (n+2) + 5 + gap
  let gate : Bytes := [95,92,96,UInt8.ofNat dst,87]
  let head := gate ++ (push :: data)
  let good := head ++ [241,21,96,UInt8.ofNat dst,87] ++ List.replicate gap 0 ++ [91,95,95,253]
  let scan := fun bytes => ServiceLocalRefusal.checks bytes dst
  scan good && !ServiceLocalRefusal.checks good (dst+1) &&
    scan head && scan (push :: data.drop 1) &&
    !scan (head ++ [op]) && !scan (head ++ [244,21,96,UInt8.ofNat dst,87]) &&
    !scan (good.set (head.length+1) 80)

def allSites (pcs : List Nat) : Bool :=
  ServiceLocalRefusal.checks code reject &&
    pcs.all fun pc =>
      !ServiceLocalRefusal.checks (code.set (pc+1) 80) reject &&
      !ServiceLocalRefusal.checks (code.set pc 0xf4) reject

-- CALL output length 0 leaves expansion to MLOAD. For length 1 the
-- CALL has already paid. No return address, or an invalid one, is fine
-- on the failure branch. One unit below budget must exhaust all gas.
def booleanEdge (width : UInt8) (extra : Nat) (static : Bool) : Bool :=
  let gate : Bytes := [95,92,96,UInt8.ofNat reject,87]
  let push : Bytes := [96,width,95,95,95]
  let args := push ++ (if static then [] else [95]) ++ [96,50,95,if static then 250 else 241]
  let head := gate ++ List.replicate extra 95 ++ args ++ (code.drop (perform+7)).take 16
  let bytes := head ++ List.replicate (reject-head.length) 0 ++ [91,95,95,253]
  let j : State := {
    ledger := {code := fun a => if a == 200 then bytes else []
               state := {current := fun _ _ => 0, original := fun _ _ => 0}}
    depth := 1024 }
  let pc := gate.length + extra + args.length - 1
  let fee := if width == 0 then 49 else 46
  let test (gas : Nat) (exit : Exit) (left : Nat) :=
    let f : Frame := ⟨200,200,100,0,[],gas,false⟩
    ServiceLocalRefusal.probe reject 100 j f == some (pc,fee) &&
      match run j f with
      | some o => o.exit == exit && o.gasLeft == left && o.observed.isEmpty
      | none => false
  -- Gate, argument pushes, cold call, optional extra word.
  let fixed := 115 + (if static then 14 else 16) + 2600 + 2 * extra
  let cost := fixed + 3 * ((width.toNat+31)/32) + fee
  ServiceLocalRefusal.checks bytes reject && test cost (.reverted []) 0 &&
    test (cost-1) .exception 0 && test (cost+1) (.reverted []) 1

-- Stress each actual continuation with empty and full residual stacks.
-- Include MLOAD = 1 and pre-existing data whose first word is not 1.
def memoryEdge (pc : Nat) : Bool :=
  let j : State := {ledger := {code := fun _ => code
                               state := {current := fun _ _ => 0, original := fun _ _ => 0}}}
  let base := if code[pc+4]? == some 87 then 21
              else if code[pc+7]? == some 95 then 46 else 32
  [[], [1], List.replicate 31 255, EVM.write 32 1, List.replicate 33 255].all fun m =>
    let fee := if base == 46 && m.isEmpty then 49 else base
    [0,1017,1018,1021].all fun tail =>
      let test (gas : Nat) (exit : Exit) (left : Nat) :=
        let f : Frame := ⟨200,200,100,0,[],gas,false⟩
        let q : Process := {start j f with cpu := ⟨pc+1,0::List.replicate tail 0,m⟩}
        ServiceLocalRefusal.check q reject == some fee &&
          match eval j q with
          | some o => o.exit == exit && o.gasLeft == left && o.observed.isEmpty
          | none => false
      test fee (.reverted []) 0 && test (fee-1) .exception 0 && test (fee+1) (.reverted []) 1

def reply (n : UInt8) : Bytes := [96,n,95,82,96,32,95,243]
def dispatch (query pay : Bytes) : Bytes :=
  [0x36,96,36,0x14,96,UInt8.ofNat (7 + pay.length),0x57] ++ pay ++ [0x5b] ++ query

abbrev Case := Nat × List Nat × Nat × Nat × Nat
def stop : Bytes := [95,95,253]
def burn : Bytes := [95,86]

-- Exercise the actual continuation with completed child frames. The
-- pre-call stack and memory vary independently of the compiler. No
-- successful continuation is assumed for the negative controls.
def completedEdge (pc : Nat) : Bool := Id.run do
  let base := if code[pc+4]? == some 87 then 21
              else if code[pc+7]? == some 95 then 46 else 32
  let .some kind := ServiceLocalRefusal.handler code reject pc | return false
  let attemptAt (width stale : Nat) (child : Bytes) (failed short : Bool) (word : Nat) : Bool := Id.run do
    let m := if stale == 1 then EVM.write 32 1 else []
    let j : State := {
      ledger := {code := fun a => if a == 200 then code else child
                 state := {current := fun _ _ => 0, original := fun _ _ => 0}} }
    let f : Frame := ⟨200,200,100,0,[],100000,false⟩
    let args := [30000,50] ++ (if code[pc]? == some 241 then [0] else []) ++ [0,0,0,width]
    let p : Process := {start j f with cpu := ⟨pc,args,m⟩}
    let .enter t := step p | return false
    let .some a := run t.entry t.child | return false
    let q := resume t a
    let expect := failed || (base != 21 && short) || (base == 46 && (if width < 32 then stale else word) != 1)
    let fee := if base == 46 && width == 0 && stale == 0 then 49 else base
    let boundary (gas : Nat) (exit : Exit) (left : Nat) :=
      let r := {q with env := {q.env with gas}}
      match eval j r with
      | some o => o.exit == exit && o.gasLeft == left && o.observed.length == 1
      | none => false
    return failed == (!a.exit.success) && kind.rejects q a.exit == expect && kind.cost q == fee &&
      (!expect || (boundary fee (.reverted []) 0 && boundary (fee-1) .exception 0 &&
        boundary (fee+1) (.reverted []) 1))
  return [0,1,31,32,33].all fun width =>
    [0,1].all fun stale =>
      let attempt := attemptAt width stale
      attempt burn true true 0 && attempt stop true true 0 &&
      ([0,31,32,33] : Bytes).all fun n =>
        let output (v : UInt8) (op : UInt8) := [96,v,95,82,96,n,95,op]
        attempt (output 1 253) true (n < 32) 1 &&
        ([0,1,2] : Bytes).all fun v => attempt (output v 243) false (n < 32) v.toNat

-- The token can catch a failed CALL, a DELEGATECALL inheriting the pool
-- sender, or an attempted callback to the locked pool, then return true.
def caught (target : UInt8) (delegate : Bool) (result : UInt8 := 1) : Bytes :=
  [95,95,95,95] ++ (if delegate then [] else [95]) ++
    [96,target,0x5a,if delegate then 0xf4 else 0xf1,0x50] ++ reply result

structure Fixture where
  read : Bytes := reply 20
  price : Bytes := reply 2
  factory : Option Bytes := none
  transfer : Bytes := reply 1
  peer : Bytes := reply 0
  receiver : Bytes := []
  fuel : Nat := 1200
  want : Nat := 0
  nested : Bool := false
  unsupported : Bool := false
  depth : Nat := 0
  snapshot : Bool := false
  readOnly : Bool := false

def setup (sample : Case) (c : Fixture) (gas : Nat) : State × Frame :=
  let (sel,args,value,supply,_) := sample
  let data := if sel == 0 then [] else EVM.write 4 sel ++ args.flatMap (EVM.write 32)
  let f : Frame := ⟨200,200,100,value,data,gas,c.readOnly⟩
  let slots := fun (a : Address) (k : Nat) =>
    if a != 200 then 0 else if k == 0 then 400 else if k == Exchange.factorySlot then 300 else
    if k == 1 || k == LP.units 100 then supply else 0
  let j : State := {
    ledger := {
      state := {current := slots, original := slots}
      balance := fun a => if a == 200 then value + supply else 0
      code := fun a => if a == 200 then code else
        if a == 300 then c.factory.getD (if supply == 0 then reply 200 else [97,1,244,95,82,96,32,95,243]) else
        if a == 400 then dispatch c.read c.transfer else
        if a == 500 then dispatch c.price c.peer else
        if a == 201 then stop else c.receiver}
    depth := c.depth}
  (j,f)

-- Exercise CALL and DELEGATECALL through every reached external site.
-- A missing instruction carries the actual owner, selected code and PC.
def support (sample : Case) (remote : Bool) : Bool :=
  let (j,f) := setup sample {} 2000000
  let check (outer : Bytes) (depth target pc : Nat) (delegate : Bool) :=
    let table := fun a => if a == 200 then code else if a == 201 then [0x60,0xff,0x41] else outer
    let k := {j with ledger := {j.ledger with code := table}}
    match FrameSupport.inspect k f with
    | .completed a => (!remote || depth == 0) &&
        match run k f with
        | some b => a.exit == b.exit && a.gasLeft == b.gasLeft && a.observed == b.observed
        | none => false
    | .missing x => remote && x.entry.depth == depth && (run k f).isNone &&
        x.frame.codeAt != f.codeAt && (target == 0 || x.frame.codeAt.val == target) &&
        (if delegate then [300,400,500].contains x.frame.owner.val else x.frame.codeAt == x.frame.owner) &&
        match x.before with
        | none => target == 1
        | some p => target != 1 && p.cpu.pc == pc && Execution.opcode p == 0x41
    | .exhausted => false
  check [0,0x5b,0x41] 0 0 0 false &&
    check [0x60,4,0x56,0,0x5b,0x41] 1 0 5 false &&
    [false,true].all fun delegate =>
      check (caught 201 delegate) 2 201 2 delegate && check (caught 1 delegate) 2 1 0 delegate

-- Verify the cutoff against step, including at equality. Unsupported
-- instructions stay inconclusive. Zero gas suffices for STOP.
def threshold (p : Process) : Bool :=
  let demand := FrameAbort.demand p
  let values := match demand with
    | .gas n => [n-1,n,n+1]
    | _ => [0,10000,1000000]
  values.all fun gas =>
    let q := {p with env := {p.env with gas}}
    FrameAbort.demand q == demand && match step q with
    | .halt .exception 0 => demand.fails gas
    | .unsupported => demand == .unsupported
    | _ => !demand.fails gas && demand != .unsupported

-- Check the actual reached stack and memory both before and after calls.
def throughFrame : Nat → Process → Bool
  | 0, _ => false
  | fuel+1,p =>
    threshold p && match step p with
    | .next q => throughFrame fuel q
    | .enter t =>
      match run t.entry t.child with
      | some a => throughFrame fuel (resume t a)
      | none => false
    | .halt _ _ => true
    | .unsupported => false

def frameCuts (sample : Case) : Bool :=
  let (j,f) := setup sample {} 2000000
  let short := {f with gas := 3000}
  throughFrame 1200 (start j f) &&
    match run j short, FrameAbort.probe (short.gas+1) j short with
    | some o, some before =>
      o.exit == .exception && o.gasLeft == 0 && o.observed == before.observations &&
        (FrameAbort.demand before).fails before.env.gas && threshold before
    | some o, none => o.exit != .exception
    | _, _ => false

def blockedCuts : Bool :=
  let (j,f) := setup (0,[],0,20,0) {} 2000000
  let bad := {f with data := [1,2,3]}
  let locked := writeTransient j f.owner 0 1
  let test (j : State) (f : Frame) := Id.run do
    let some full := run j f | return false
    let enough := {f with gas := f.gas - full.gasLeft}
    let low := {f with gas := enough.gas-1}
    let some p := FrameAbort.probe (low.gas+1) j low | return false
    let some out := run j low | return false
    return full.exit == .reverted [] && out.exit == .exception && p.cpu.pc > 0 &&
      out.pending.ledger.state.transient f.owner 0 == j.ledger.state.transient f.owner 0 &&
      (FrameAbort.demand p).fails p.env.gas && (FrameAbort.probe 1 j low).isNone &&
      (FrameAbort.probe (enough.gas+1) j enough).isNone
  test locked f && test j bad

def stepCuts : Bool :=
  let (j,f) := setup (0,[],0,20,0) {} 30000
  let atOp := fun (op : UInt8) (xs : List Nat) (ro : Bool) =>
    let j := {j with ledger := {j.ledger with code := fun _ => [op]}}
    {start j {f with readOnly := ro} with cpu := ⟨0,xs,[]⟩}
  let check := fun op xs want =>
    let p := atOp op xs false
    FrameAbort.demand p == want && threshold p
  check 84 [10] (.gas 2100) && check 85 [10,0] (.gas 2301) && check 85 [10,1] (.gas 22100) &&
    check 81 [1] (.gas 9) && check 243 [1,32] (.gas 6) && check 62 [0,1,0] .fault &&
    check 95 (List.replicate 1024 0) .fault && check 254 [] .fault && check 65 [] .unsupported &&
    FrameAbort.demand (atOp 85 [10,1] true) == .fault &&
    (List.range 256).all fun op =>
      [false,true].all fun ro => [[],[0,1,2,3,4,5,6]].all fun xs =>
        threshold (atOp (UInt8.ofNat op) xs ro)

-- A nested exception can be caught. If the next instruction fails in
-- the parent, the direct receipt must remain in the parent's trace.
def afterChild : Bool :=
  let (j,f) := setup (0,[],0,20,0) {} 30000
  let test (last : UInt8) (addr : World.Address := 200) :=
    let f := {f with codeAt := addr}
    let j := {j with ledger := {j.ledger with code := fun a =>
      if a == addr then [95,95,95,95,96,50,90,250,last] else [254]}}
    FrameAbort.probe (f.gas+1) j f
  (test 0).isNone && (test 65).isNone && (test 254 1).isNone &&
    match test 254 with
    | some p => p.cpu.pc == 8 && FrameAbort.demand p == .fault &&
      p.observations.map (·.exit) == [.exception]
    | none => false

-- All entry paths are cut one gas unit before the first external
-- instruction can run. At equality a child can be launched even if
-- little or no gas remains for the continuation.
def firstCost : FrameSearch.Edge → Option (Nat × Nat × Nat)
  | .returned p t _ => some (p.cpu.pc,p.env.gas,Calls.overhead p t.msg)
  | _ => none

def atLaunch (sample : Case) : Bool := Id.run do
  let (j,f) := setup sample {} 2000000
  let .some (pc,gas,fee) := FrameSearch.find firstCost 1200 (start j f) | return false
  let exactGas := f.gas - gas + fee
  let low := {f with gas := exactGas - 1}
  let .some o := run j low | return false
  return fee == 2600 && o.exit == .exception && o.gasLeft == 0 && o.observed.isEmpty &&
    o.pending.ledger.state.transient 200 0 == 0 &&
    CallAbort.probe 1200 j low == some (pc,.gas fee) &&
    (CallAbort.probe 1200 j {f with gas := exactGas}).isNone &&
    (CallAbort.probe 1200 j f).isNone && (CallAbort.probe 1 j low).isNone

-- Empty-stack calls and funded static value transfers are parent
-- faults. The very same value transfer from a writable, unfunded
-- contract only refuses locally. A nested exception can be caught.
def launchControls : Bool :=
  let test (body : Bytes) (gas : Nat) (ro : Bool) (prior : Nat)
      (expected : Option (Nat × CallAbort.Reason)) (child : Bytes := []) :=
    let j : State := {ledger := {
      code := fun a => if a == 200 then body else child
      state := {current := fun _ _ => 0, original := fun _ _ => 0}} }
    let f : Frame := ⟨200,200,100,0,[],gas,ro⟩
    CallAbort.probe 100 j f == expected &&
      match run j f with
      | some o => o.observed.length == prior && if expected.isSome then
          o.exit == .exception && o.gasLeft == 0 else o.exit.success
      | none => false
  let value : Bytes := [95,95,95,95,96,1,96,50,95,241,0]
  let caught : Bytes := [95,95,95,95,96,50,90,250,0]
  let step : Bytes := [95,95,95,95,96,50,95,250]
  let twice := step ++ [80] ++ step ++ [0]
  test value 80000 true 0 (some (9,.staticValue 1)) &&
    test value 80000 false 0 none && test caught 80000 false 1 none value &&
    test twice (13+2600+2+13+99) false 1 (some (16,.gas 100)) &&
    test twice (13+2600+2+13+100) false 2 none &&
    ([241,244,250] : Bytes).all (fun op => test [op] 40000 false 0 (some (0,.underflow)))

-- Separate estimate of dynamic gas at arbitrary call PCs. A zero
-- length ignores the offset. Memory expansion becomes nonlinear.
def launchEdge (code : Bytes) (pc : Nat) : Bool :=
  let tag := code[pc]?.getD 0
  [false,true].all fun warm =>
    [false,true].all fun alive =>
      let j : State := {
        ledger := {code := fun a => if a == 200 then code else if alive then [0] else []
                   state := {current := fun _ _ => 0, original := fun _ _ => 0}}
        warm := fun _ => warm }
      [(0,0),(1,31),(1,32),(32,0),(255,255),(1024,1)].all fun (off,size) =>
        let words := if size == 0 then 0 else (off+size+31)/32
        let memory := 3*words + words*words/512
        let access := if warm then 100 else 2600
        (if tag == 241 then [0,1] else [0]).all fun value =>
          let fee := memory + access + (if value == 0 then 0 else if alive then 9000 else 34000)
          let xs := [0,50] ++ (if tag == 241 then [value] else []) ++ [0,0,off,size]
          let test (gas : Nat) (ro : Bool) (args : List Nat) (expect : Option CallAbort.Reason) :=
            let f : Frame := ⟨200,200,100,0,[],gas,ro⟩
            let p : Process := {start j f with cpu := ⟨pc,args,[]⟩}
            CallAbort.reason p == expect && threshold p &&
              match step p with
              | .halt .exception 0 => expect.isSome
              | .enter _ | .next _ => expect.isNone
              | _ => false
          test (fee-1) false xs (some (.gas fee)) && test fee false xs none &&
            test fee true xs (if value == 0 then none else some (.staticValue value)) &&
            test 0 true xs (some (.gas fee)) && test fee false xs.tail (some .underflow)

def trial (sample : Case) (c : Fixture) (gas : Nat) : Option Observation × Option Outcome :=
  let (j,f) := setup sample c gas
  (probe readSignatures c.snapshot c.fuel j f, run j f)

-- The first read at maximum depth produces a local refusal with no
-- child receipt. One level earlier the token can itself hit this boundary
-- and return successfully. That refusal belongs to the nested frame.
def localDepth (sample : Case) : Bool :=
  let (j,f) := setup sample {depth := 1024} 2000000
  let (k,g) := setup sample {depth := 1023, read := caught 201 false 20} 2000000
  match ServiceLocalRefusal.probe reject 1200 j f, run j f,
        ServiceLocalRefusal.probe reject 1200 k g, run k g with
  | some (pc,32),some o,none,some t =>
    code[pc]? == some 0xfa && o.exit == .reverted [] && o.observed.isEmpty &&
      t.exit.success && !t.observed.isEmpty && (ServiceLocalRefusal.probe reject 1 j f).isNone
  | _,_,_,_ => false

-- The STATICCALL pays no stipend. A one-unit cut after its refusal
-- changes an empty revert into an exception with no remaining gas.
def localEdge (sample : Case) : Bool :=
  let (j,f) := setup sample {depth := 1024} 2000000
  let test (gas : Nat) (exit : Exit) :=
    let frame := {f with gas}
    match ServiceLocalRefusal.probe reject 1200 j frame, run j frame with
    | some (_,32),some o => o.exit == exit && o.gasLeft == 0 && o.observed.isEmpty
    | _,_ => false
  match run j f with
  | some o =>
    let cost := f.gas - o.gasLeft
    test cost (.reverted []) && test (cost - 1) .exception
  | none => false

-- Short independent payments. Keep the same CALL and vary the handler,
-- the cause of refusal and whether a child has already returned.
def payment (prior token guarded : Bool) (depth balance : Nat) : Bool :=
  let gate : Bytes := [95,92,96,UInt8.ofNat reject,87]
  let earlier : Bytes := if prior then [95,95,95,95,95,96,50,95,241,80] else []
  let call : Bytes := [95,95,95,96,1,96,50,95,241]
  let handler : Bytes := if !guarded then [80,0] else if token then
    (code.drop (perform + 7)).take 16 else [21,96,UInt8.ofNat reject,87]
  let pc := gate.length + earlier.length + (if token then 4 else 1) + call.length - 1
  let arguments : Bytes := if token then [96,UInt8.ofNat (pc + 1 + handler.length),96,32] else [95]
  let head := gate ++ earlier ++ arguments ++ call ++ handler ++ [91,0]
  let bytes := head ++ List.replicate (reject-head.length) 0 ++ [91,95,95,253]
  let f : Frame := ⟨200,200,100,0,[],1000000,false⟩
  let j : State := {
    ledger := {
      balance := fun a => if a == 200 then balance else 0
      code := fun a => if a == 200 then bytes else []
      state := {current := fun _ _ => 0, original := fun _ _ => 0}}
    depth }
  let expected : Option (Nat × Nat) := if guarded then some (pc,if token then 46 else 21) else none
  ServiceLocalRefusal.probe reject 80 j f == expected &&
    match run j f with
    | some o => (if guarded then o.exit == .reverted [] else o.exit.success) &&
        o.observed.length == (if prior then 1 else 0)
    | none => false

def payments : Bool :=
  [false,true].all fun token =>
    [false,true].all fun guarded =>
      payment false token guarded 1024 10 &&
      payment false token guarded 1 0 &&
      payment true token guarded 1 0

def dirty : Bytes := [96,1,96,160,27,95,82,96,32,95,243]   -- 1 << 160

def byHandler (sample : Case) (c : Fixture) (gas : Nat) :=
  let (j,f) := setup sample c gas
  ServiceLocalRefusal.childProbe reject c.fuel j f

def check (sample : Case) (c : Fixture) : Bool :=
  let (_,_,value,supply,_) := sample
  let found := byHandler sample c 2000000
  match trial sample c 2000000 with
  | (some v, some o) =>
      -- A successful dirty address is rejected by a later ABI check,
      -- while the immediate word handler only checks length and status.
      let hit := if c.factory == some dirty then found.isNone else
        match found with
        | some (pc,cost,actual) =>
          actual == v && (code[pc]? == some 241 || code[pc]? == some 250) &&
          cost == (if code[pc+4]? == some 87 then 21 else if code[pc+7]? == some 95 then 46 else 32)
        | none => false
      hit && v.frame.codeAt.val == c.want && v.frame.sender == 200 && o.observed.contains v &&
        (!c.snapshot || o.observed.head? == some v) &&
        o.exit == .reverted [] && o.pending.ledger.state.logs.isEmpty &&
        o.pending.ledger.state.transient 200 0 == 0 && o.pending.ledger.state.current 200 1 == supply &&
        o.pending.ledger.balance 200 == value + supply
  | (none, some o) =>
      if !found.isNone || c.unsupported then false
      else if c.fuel == 1 || c.depth == 1024 then o.exit == .reverted []
      else c.want == 0 && o.exit.success &&
        (!c.nested || o.observed.any fun v => !v.exit.success)
  | (none, none) => c.unsupported && found.isNone
  | (_, _) => false

-- Ask this same pool for the same quote. With only 15,000 gas left in
-- the nested call the token reverts, then the outer token returns 20.
-- Both balanceOf calls have the same owner, sender, target and calldata.
def recurse (sel : Nat) : Bytes :=
  let body := [0x63] ++ EVM.write 4 sel ++
    [96,224,27,95,82,96,1,96,4,82,95,95,96,36,95,96,200,97,0x3a,0x98,0xfa,0x50] ++ reply 20
  [97,0x75,0x30,0x5a,0x10,96,UInt8.ofNat (8 + body.length),0x57] ++ body ++ [0x5b] ++ stop

def snapshot (sel : Nat) : Bool :=
  let sample : Case := (sel,[1],0,20,0)
  [true,false].all fun readOnly =>
    let c : Fixture := {snapshot := true, readOnly}
    check sample c &&
      [stop,burn,[0],(reply 1).set 5 31].all (fun x => check sample {c with read := x, want := 400}) &&
      (byHandler sample {c with read := recurse sel} 2000000).isNone &&
      match trial sample {c with read := recurse sel} 2000000 with
      | (none,some o) =>
        o.exit.success && match o.observed with
        | [first,callback,nested] =>
          first.exit.success && !callback.exit.success && !nested.exit.success &&
            first.frame.sender == nested.frame.sender && first.frame.owner == nested.frame.owner &&
            first.frame.codeAt == nested.frame.codeAt && first.frame.data == nested.frame.data &&
            failed readSignatures 200 nested
        | _ => false
      | _ => false

def matrix (row : Case × Bool × Bool) : Bool :=
  let (sample,lookup,quote) := row
  let (_,_,_,supply,other) := sample
  let invalid := [stop,burn,[0],(reply 1).set 5 31]
  check sample {} &&
    check sample {transfer := (reply 1).set 5 33, peer := (reply 2).set 5 33, receiver := reply 2} &&
    (supply == 0 || invalid.all fun x => check sample {read := x, want := 400}) &&
    (!lookup || (dirty :: invalid).all fun x => check sample {factory := x, want := 300}) &&
    (!quote || invalid.all fun x => check sample {price := x, want := 500}) &&
    (reply 0 :: reply 2 :: invalid).all (fun x => check sample {transfer := x, want := 400}) &&
    if other == 500 then invalid.all fun x => check sample {peer := x, want := other}
    else other == 0 || [stop,burn].all fun x => check sample {receiver := x, want := other}

-- A reverting child spends a fixed amount on this path. Use the exact
-- measured cost so the test survives changes to the dispatcher.
def edge (sample : Case) : Bool :=
  let c : Fixture := {transfer := stop, want := 400}
  match trial sample c 2000000 with
  | (some _, some full) =>
    let cost := 2000000 - full.gasLeft
    match trial sample c cost, trial sample c (cost - 1) with
    | (some _, some exactCost), (some _, some short) =>
        (byHandler sample c cost).isSome && (byHandler sample c (cost - 1)).isSome &&
        exactCost.exit == .reverted [] && exactCost.gasLeft == 0 &&
          short.exit == .exception && short.gasLeft == 0 &&
          short.pending.ledger.state.transient 200 0 == 0
    | _, _ => false
  | _ => false

def controls (sample : Case) : Bool :=
  edge sample &&
    check sample {read := caught 200 false 20, nested := true} &&
    check sample {read := caught 201 true 20, nested := true} &&
    check sample {transfer := caught 201 false 0, want := 400} &&
    check sample {transfer := stop, fuel := 1} &&
    check sample {transfer := [0x41], unsupported := true} &&
    check sample {depth := 1024} &&
    [caught 201 false,caught 201 true,caught 200 false].all fun x =>
      check sample {transfer := x, nested := true}
"""


def call_sites(code):
    pc, sites = 0, []
    while pc < len(code):
        opcode = code[pc]
        if opcode in (0xf1, 0xf4, 0xfa):
            sites.append(pc)
        pc += 1 + (opcode - 0x5f if 0x60 <= opcode <= 0x7f else 0)
    return sites


def other_sites():
    # Reuse the very same rule on the checked-in images. No dispatch,
    # handler or Market-specific assumption enters the site test.
    for index, image in enumerate(sorted((replay.ROOT / "backend").glob("*.runtime.hex"))):
        code = bytes.fromhex(image.read_text().strip().removeprefix("0x"))
        pcs = call_sites(code)
        if pcs and image.name != "market.runtime.hex":
            name = f"runtime{index}"
            yield replay.literal(name, "EVM.Bytes", code)
            yield f"example : ({pcs} : List Nat).all (launchEdge {name}) = true := by native_decide"


def exercise(plan, extra):
    rows = list(frames(plan))
    assert len(rows) == 20 and len({r[0] for r in rows}) == 19
    assert sum(r[-1] == 500 for r in rows) == 8 and sum(r[-1] in (100, 600) for r in rows) == 7
    code, labels, _ = replay.market.link_runtime(plan)
    # Independent decoder for negative controls. Each real site must be
    # checked, even if none of the runtime fixtures reaches it.
    sites = call_sites(code)
    assert len(sites) == 9 and sum(b in (0xf1, 0xf4, 0xfa) for b in code) > len(sites)
    ids = replay.market.entries(plan)
    lookup = {ids[r["name"]][0] for r in plan["routes"] if r["lookup"]}
    quotes = {ids[r["name"]][0] for r in plan["routes"] if r["path"] == "Output"}
    views = [ids[r["name"]][0] for r in plan["surface"]["quotes"]]
    frame_cases = rows + [(v, [1], 0, 20, 0) for v in views]
    args = dict(transferFrom=[100, 600, 0], transfer=[600, 1], approve=[600, 2], setup=[400],
                balanceOf=[100], allowance=[100, 600])
    named = {r[0] for r in frame_cases}
    remote_count = len(frame_cases)
    frame_cases.extend((tag, args.get(name, []), 0, 20, 0)
                       for name, (tag, *_) in ids.items() if tag not in named)
    assert len(frame_cases) == 36 and {r[0] for r in frame_cases} == {0} | {item[0] for item in ids.values()}
    assert len(lookup) == len(quotes) == len(set(views)) == 4
    tests = ",\n".join(
        f"({row}, {str(row[3] == 0 or row[0] in lookup).lower()}, {str(row[0] in quotes).lower()})"
        for row in rows)
    text = f"""import {INTERACTION_FAILURE}
import Hence.IR.Auto.FrameSupport
namespace Hence.TestInteractionFailures
open World World.Execution
open IR.Auto
open IR.Auto.ServiceInteractionProbe (probe failed)
open Market.Replay (readSignatures)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
{replay.literal("code", "EVM.Bytes", code)}
def reject : Nat := {labels["reject"]}
def perform : Nat := {labels["perform"]}
{CHECKS}
def samples : List (Case × Bool × Bool) := [{tests}]
example : (([241,244,250] : Bytes).all fun op =>
    (List.range 32).all fun n => [0,7,91].all fun gap => smallScan n gap op) = true := by native_decide
example : allSites {sites} = true := by native_decide
example : ({sites} : List Nat).all (launchEdge code) = true := by native_decide
{extra}
example : (stepCuts && afterChild && blockedCuts) = true := by native_decide
example : ({frame_cases} : List Case).all frameCuts = true := by native_decide
example : ({frame_cases[:remote_count]} : List Case).all (fun s => support s true) = true := by native_decide
example : ({frame_cases[remote_count:]} : List Case).all (fun s => support s false) = true := by native_decide
example : launchControls = true := by native_decide
example : samples.all (fun row => atLaunch row.1) = true := by native_decide
example : ({views} : List Nat).all (fun sel => atLaunch (sel,[1],0,20,0)) = true := by native_decide
example : ({sites} : List Nat).all completedEdge = true := by native_decide
example : ({sites} : List Nat).all memoryEdge = true := by native_decide
example : (([0,1,31,32,33] : Bytes).all fun n =>
    [0,1].all fun r => [true,false].all fun st => booleanEdge n r st) = true := by native_decide
example : ({views} : List Nat).all snapshot = true := by native_decide
example : samples.all matrix = true := by native_decide
example : controls (0,[],5,20,0) = true := by native_decide
example : samples.all (fun row => localDepth row.1) = true := by native_decide
example : ({views} : List Nat).all (fun sel => localDepth (sel,[1],0,20,0)) = true := by native_decide
example : payments = true := by native_decide
example : localEdge (0,[],5,20,0) = true := by native_decide
end Hence.TestInteractionFailures
"""
    try:
        replay.check(text)
    except subprocess.CalledProcessError as exc:
        raise SystemExit(exc.stdout + exc.stderr) from exc


def main():
    source = replay.DEFAULT.read_text()
    changed = bounded(source).replace("addLiquidity", "issueUnits").replace(
        "ethToTokenSwapInput", "buyUnits").replace("tokenToTokenSwapInput", "bridgeInput")
    replay.lake_build.build(INTERACTION_FAILURE, "Hence.IR.Auto.FrameSupport", stdout=subprocess.DEVNULL)
    for index, plan in enumerate(replay.market.trade_plans([source, changed])):
        exercise(plan, "\n".join(other_sites()) if index == 0 else "")
    print("Checked complete frame reports with nested calls, delegation, precompiles and hidden instructions.")
    print("Verified instruction gas thresholds on all 35 Market entries per runtime and 256 single-byte opcodes.")
    print("Market ABI, parent, child and local failures checked at all 9 call sites, 20 gated paths and 4 quotes on each runtime.")


if __name__ == "__main__":
    main()
