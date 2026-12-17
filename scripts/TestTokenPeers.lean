import FormalEVM.IR.Auto.TokenPeers
import FormalEVM.Token.Creation

namespace FormalEVM.TestTokenPeers
open World World.Execution IR.Auto IR.Auto.ServiceReplay

private def caller : Address := 60
private def token : Address := 100
private def accessToken : Bytes :=
  [0x60,0x20,0x5f,0x5f,0x5f,0x5f,0x60,100,0x5a,0xf1,0]
private def world : State :=
  {ledger := {
    state := {current := fun a => if a = token then
      (Token.Creation.installed caller.val token.val {}).current else fun _ => 0}
    code := fun a => if a = token then Token.code else if a = 101 then accessToken else []}}

private def transfer (n : Nat) (keep := true) : Request :=
  {frame := ⟨token,token,caller,0,EVM.write 4 (Token.header .transfer).selector ++
    EVM.write 32 11 ++ EVM.write 32 n,100000,false⟩, keep, opening := some {}}
private def invokePeer : Request := {frame := ⟨101,101,caller,0,[],100000,false⟩, opening := some {}}
private def checked (xs : List Request) (creator := caller) :=
  match driveJournal world xs with
  | none => false
  | some (qs,_) => TokenPeers.deployed creator [token] world qs

#guard checked [transfer 7]
#guard checked [invokePeer]
#guard checked [transfer 7 false,invokePeer,transfer 6]
#guard !checked []
#guard !checked [transfer 1] 61
#guard !checked [{transfer 1 with frame := ⟨token,200,caller,0,[],100000,false⟩}]
#guard !checked [invokePeer] 0

end FormalEVM.TestTokenPeers
