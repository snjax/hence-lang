import Hence.World.CodeSuffix

namespace Hence.TestCodeProbe
open World World.Execution World.Execution.Coverage

private def host : Address := 123
private def world (body : Bytes) (peer : Bytes := []) (to : Nat := 66) : State :=
  { ledger := {state := {current := fun _ _ => to},
               code := fun a => if a == host then body else if a == 66 then peer else [0x41]},
    warm := fun _ => true, warmSlot := fun _ _ => true }
private def f : Frame := ⟨host,host,99,0,EVM.write 32 66,1000000,false⟩
private def args (op : UInt8) : Bytes := List.replicate (if op == 0xf1 then 5 else 4) 0x5f
private def dynamic (op : UInt8) (source : UInt8 := 0x54) : Bytes :=
  args op ++ [0x5f,source,0x5a,op]

-- No peer receipt, table or concrete gas cost is required. No execution
-- of the infinite loop is needed when the parent stops after the call.
private def loopCode : Bytes := [0x5b,0x5f,0x56]
example : ∃ a, run (world (dynamic 0xf1) loopCode) f = some a :=
  Probe.total (n:=9) (by native_decide)

#guard ([0xf1,0xf4,0xfa] : Bytes).all fun op =>
  let code := dynamic op
  Probe.checks 9 (world code loopCode) f &&
  Probe.checks 9 (world (dynamic op 0x35 ++ [0]) loopCode 1) f &&
  !Probe.checks 9 (world code [] 1) f &&
  !Probe.checks 9 (world code [0x41]) f &&
  !Probe.checks 0 (world code []) f &&
  Probe.checks 1 (world code [] 1) {f with gas := 0} &&
  !Probe.checks 20 (world (code ++ [0x50]) loopCode) f &&
  !Probe.checks 20 (world (code ++ [0x41]) [0]) f

-- Cover both successors of a conditional on the child's exit. A mutation
-- on either branch forces bounded replay. The loop cannot finish within
-- this search budget. A STOP child can still resolve the reachable path.
private def branch (op : UInt8) : Bytes :=
  let code := dynamic op
  code ++ [0x36,0x50,0x60,UInt8.ofNat (code.length + 8),0x57,0x5f,0x5f,0xfd,0x5b,0x00]

#guard ([0xf1,0xf4,0xfa] : Bytes).all fun op =>
  let code := branch op
  let n := (dynamic op).length
  Suffix.checks n (world code loopCode) f &&
  !Probe.checks (n+20) (world code loopCode) f &&
  !Suffix.checks (n-1) (world code loopCode) f &&
  !Suffix.checks n (world code loopCode 1) f &&
  !Suffix.checks n (world code [0x41]) f &&
  !Suffix.checks n (world (code.set (n+7) 0x41) loopCode) f &&
  Suffix.checks (n+10) (world (code.set (n+7) 0x41) [0]) f &&
  !Suffix.checks n (world (code.set (n+9) 0xf1) loopCode) f

-- Search bounds count the halt and every conditional on one path.
#guard Suffix.scan [0x60,4,0x57,0,0x5b,0] 0 4 1 0 [none]
#guard !Suffix.scan [0x60,4,0x57,0,0x5b,0] 0 3 1 0 [none]
#guard !Suffix.scan [0x60,4,0x57,0,0x5b,0] 0 4 0 0 [none]

-- Two suspended callers, each with a success and a failure continuation.
private def nested (leaf : Bytes) : State :=
  let j := world (branch 0xf1)
  { j with ledger := { j.ledger with code := fun a =>
      if a == 66 then ((branch 0xfa).set 4 0x60).set 5 67
      else if a == 67 then leaf else j.ledger.code a } }

#guard Suffix.checks 17 (nested loopCode) f
#guard !Suffix.checks 17 (nested [0x41]) f
#guard !Probe.checks 40 (nested loopCode) f
example : ∃ a, run (nested loopCode) f = some a := Suffix.total (n:=17) (by native_decide)

-- An early child changes what the next SLOAD targets via DELEGATECALL.
-- A reverted write must leave the original target installed.
private def twice : Bytes := dynamic 0xf4 ++ dynamic 0xfa
private def set (n : UInt8) : Bytes := [0x60,n,0x5f,0x55]
#guard Probe.checks 30 (world twice (set 66)) f
#guard !Probe.checks 30 (world twice (set 1)) f
#guard !Probe.checks 30 (world twice (set 67)) f
#guard Probe.checks 30 (world twice (set 1 ++ [0x5f,0x5f,0xfd])) f
#guard !Probe.checks 30 (world twice [0x41]) f
#guard !Probe.checks 30 (world [] []) {f with codeAt := 1}
#guard Probe.checks 0 (world loopCode) f
#guard Probe.checks 1 (world [0,0x41]) f

-- A self-call goes through the same check with a diminishing gas grant.
private def recursive : Bytes := args 0xf1 ++ [0x30,0x5a,0xf1]
#guard !Probe.checks 8 (world recursive) {f with gas := 128}
#guard Probe.checks 18 (world recursive) {f with gas := 128}
example {j f n} (h : Probe.checks n j f = true) : Children j f := Probe.children h

-- A final local loop need not complete during the probe. A failure of
-- its input condition must still reject the frame.
#guard Suffix.checkFrames (fun _ => true) 0 (world loopCode) f
#guard !Suffix.checkFrames (fun g => g.codeAt != host) 0 (world loopCode) f
#guard Suffix.checkFrames (fun g => g.codeAt != 68) 17 (nested loopCode) f
#guard !Suffix.checkFrames (fun g => g.codeAt != 67) 17 (nested loopCode) f
#guard !Suffix.checkFrames (fun g => g.codeAt != 66) 17 (nested loopCode) f
#guard !Suffix.checkFrames (fun _ => true) 15 (nested loopCode) f
#guard !Suffix.checkFrames (fun _ => true) 17 (nested [0x41]) f
#guard !Suffix.checkFrames (fun _ => true) 30 (world twice (set 1)) f

-- The first child enters a grandchild and then reverts. Even though
-- the second child is a local loop, the grandchild must be checked.
private def branching : State :=
  let childCode := fun (a : UInt8) => args 0xfa ++ [0x60,a,0x5a,0xfa]
  let j := world (childCode 66 ++ childCode 68)
  { j with ledger := { j.ledger with code := fun a =>
      if a == 66 then (childCode 67 ++ [0x5f,0x5f,0xfd])
      else if a == 67 then [0] else if a == 68 then loopCode else j.ledger.code a } }
#guard Suffix.checkFrames (fun g => g.codeAt != 69) 32 branching f
#guard !Suffix.checkFrames (fun g => g.codeAt != 67) 32 branching f
#guard !Suffix.checkFrames (fun g => g.codeAt != 68) 32 branching f
#guard !Suffix.checkFrames (fun g => g.codeAt != 66) 32 branching f
#guard !Suffix.checkFrames (fun _ => true) 8 branching f

end Hence.TestCodeProbe
