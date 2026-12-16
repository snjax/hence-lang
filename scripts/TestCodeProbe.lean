import FormalEVM.World.CodeProbe

namespace FormalEVM.TestCodeProbe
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
end FormalEVM.TestCodeProbe
