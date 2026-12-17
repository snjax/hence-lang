import FormalEVM.IR.Auto.EmptyReply

namespace TestEmptyReply
open FormalEVM World World.Execution IR.Auto.EmptyReply

private def deny : Bytes := [0x5b,0x5f,0x5f,0xfd]
private def short (dst : UInt8) : Bytes := [0x15,0x3d,0x17,0x60,dst,0x57]
private def small : Bytes := short 7 ++ [0] ++ deny
private def wide : Bytes :=
  [0x15,0x3d,0x17,0x61,1,0,0x57,0] ++ List.replicate 248 0 ++ deny

#guard check small 0 && after small 0 == 6
#guard check wide 0 && after wide 0 == 7
#guard !check (short 7 ++ [0x63] ++ deny) 0
#guard !check (small.set 0 0x19) 0
#guard !check (small.set 1 0x36) 0
#guard !check (small.set 2 0x16) 0
#guard !check (small.set 4 8) 0
#guard !check (small.set 5 0x56) 0
#guard !check (wide.set 259 0xf3) 0

private def host : Address := 101
private def child : Address := 102
private def memory : Bytes := List.replicate 64 0 ++ EVM.write 32 42

private def agrees (code : Bytes) (status : Nat) (data : Bytes) (gas : Nat)
    (exit : Exit) (left : Nat) : Bool :=
  let entry : State := {ledger := {state := {}, nonce := fun _ => 1}}
  let f : Frame := ⟨host,host,100,0,[],gas,false⟩
  let p : Process := {
    cpu := ⟨0,[status,child.val,7],memory⟩
    env := f
    journal := {ledger := {state := {}, nonce := fun _ => 2, code := fun _ => code}}
    returnData := data
    observations := [⟨.staticCall,f,.returned [],0⟩] }
  match LocalCreate.drive entry (gas+1) p with
  | none => false
  | some o =>
    o.exit == exit && o.gasLeft == left && o.observed == p.observations &&
    o.pending.ledger.nonce host == (if exit.success then 2 else 1)

private def boundaries (code : Bytes) : Bool :=
  agrees code 1 [] 20 .exception 0 &&
  agrees code 1 [] 21 (.returned []) 0 &&
  agrees code 1 [] 26 (.returned []) 5 &&
  agrees code 0 [] 25 .exception 0 &&
  agrees code 0 [] 26 (.reverted []) 0 &&
  agrees code 1 [0] 25 .exception 0 &&
  agrees code 1 [0] 26 (.reverted []) 0 &&
  agrees code 0 [1,2] 28 (.reverted []) 2 &&
  agrees code 1 (List.replicate 256 0) 29 (.reverted []) 3

#guard boundaries small
#guard boundaries wide

private def reply : Bytes :=
  short 15 ++ [0x5f,0x52,0x60,32,0x52,0x60,96,0x5f,0xf3] ++ deny
#guard check reply 0
#guard agrees reply 1 [] 36 .exception 0
#guard agrees reply 1 [] 37
  (.returned (EVM.write 32 child.val ++ EVM.write 32 7 ++ EVM.write 32 42)) 0

-- Run a real CALL with no output window. The child stores a word and calls
-- a third account. Even an ignored output byte forces rollback of the word.
private def callerCode (target : UInt8) : Bytes :=
  [0x60,7,0x60,target,0x5f,0x5f,0x5f,0x5f,0x5f,0x85,0x5a,0xf1] ++ short 19 ++ [0] ++ deny
private def writeAndCall : Bytes :=
  [0x60,42,0x5f,0x55,0x5f,0x5f,0x5f,0x5f,0x60,103,0x5a,0xfa,0x50]

private def run (target : UInt8) (suffix : Bytes) : Option Outcome :=
  let j : State := {ledger := {state := {}, code := fun a =>
    if a == host then callerCode target else if a == child then writeAndCall ++ suffix else []}}
  LocalCreate.run j ⟨host,host,100,0,[],100000,false⟩

private def nested (suffix : Bytes) (response result : Exit) : Bool :=
  match run 102 suffix with
  | none => false
  | some o =>
    o.exit == result &&
    o.pending.ledger.state.current child 0 == (if result.success then 42 else 0) &&
    match o.observed with
    | [outer,inner] =>
      outer.frame.owner == child && outer.exit == response &&
      inner.frame.owner == 103 && inner.exit == .returned [] && inner.frame.readOnly
    | _ => false

#guard check (callerCode 102) 12
#guard nested [0] (.returned []) (.returned [])
#guard nested [0x60,1,0x5f,0xf3] (.returned [0]) (.reverted [])
#guard nested [0x5f,0x5f,0xfd] (.reverted []) (.reverted [])
#guard nested [0x60,1,0x5f,0xfd] (.reverted [0]) (.reverted [])
-- Unsupported children cannot be treated as a failed CALL.
#guard (run 1 [0]).isNone

end TestEmptyReply
