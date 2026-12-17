import FormalEVM.IR.Auto.CheckCreated

namespace TestCheckCreated
open FormalEVM World World.Execution IR.Auto.CheckCreated

private def deny : Bytes := [0x5b,0x5f,0x5f,0xfd]

private def simple (dst : UInt8) : Bytes :=
  [0x80,0x15,0x60,dst,0x57,0x80,0x3b,0x15,0x60,dst,0x57]

private def small : Bytes := simple 12 ++ [0] ++ deny
private def wide : Bytes :=
  [0x80,0x15,0x61,1,0,0x57,0x80,0x3b,0x15,0x60,13,0x57,0] ++
  deny ++ List.replicate 239 0 ++ deny

#guard check small 0 && after small 0 == 11
#guard check wide 0 && after wide 0 == 12
#guard !check (simple 12 ++ [0x63] ++ deny) 0
#guard !check (small.set 1 0x19) 0
#guard !check (small.set 3 11) 0
#guard !check (small.set 6 0x31) 0
#guard !check (small.set 9 13) 0
#guard !check (small.set 10 0x56) 0
#guard !check (wide.set 16 0xf3) 0
#guard !check (wide.set 259 0xf3) 0

private def host : Address := 101
private def child : Address := 102
private def memory : Bytes := List.replicate 64 0 ++ EVM.write 32 42

-- The caller's nonce changes on CREATE. Both rollback paths restore the
-- checkpoint, while the recorded observations survive every exit.
private def agrees (code : Bytes) (addr : Address) (rt : Bytes) (warm : Bool)
    (gas : Nat) (exit : Exit) (left : Nat) : Bool :=
  let entry : State := {ledger := {state := {}, nonce := fun _ => 1}}
  let f : Frame := ⟨host,host,100,0,[],gas,false⟩
  let p : Process := {
    cpu := ⟨0,[addr.val,7],memory⟩
    env := f
    journal := {
      ledger := {
        state := {}, nonce := fun _ => 2
        code := fun x => if x == host then code else rt }
      warm := fun x => x == addr && warm }
    observations := [⟨.staticCall,f,.returned [],0⟩] }
  match LocalCreate.drive entry (gas+1) p with
  | none => false
  | some o =>
    o.exit == exit && o.gasLeft == left && o.observed == p.observations &&
    o.pending.ledger.nonce host == (if exit.success then 2 else 1) &&
    o.pending.warm addr == exit.success

private def boundaries (code : Bytes) : Bool :=
  agrees code 0 [] false 23 .exception 0 &&
  agrees code 0 [] false 24 (.reverted []) 0 &&
  agrees code 0 [0] true 29 (.reverted []) 5 &&
  agrees code child [] true 142 .exception 0 &&
  agrees code child [] true 143 (.reverted []) 0 &&
  agrees code child [] true 149 (.reverted []) 6 &&
  agrees code child [0] true 137 .exception 0 &&
  agrees code child [0] true 138 (.returned []) 0 &&
  agrees code child [0] true 159 (.returned []) 21 &&
  agrees code child [0] false 2637 .exception 0 &&
  agrees code child [0] false 2638 (.returned []) 0

#guard boundaries small
#guard boundaries wide

-- Observe both stack words and the original third memory word on return.
private def reply : Bytes :=
  simple 20 ++ [0x5f,0x52,0x60,32,0x52,0x60,96,0x5f,0xf3] ++ deny
#guard check reply 0
#guard agrees reply child [0] true 153 .exception 0
#guard agrees reply child [0] true 154
  (.returned (EVM.write 32 child.val ++ EVM.write 32 7 ++ EVM.write 32 42)) 0

end TestCheckCreated
