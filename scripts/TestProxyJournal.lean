import FormalEVM.IR.Auto.ProxyJournal

/-! The proxy runs the same calldata on either side of an upgrade. The
    fixture implementations store CALLER at slot zero and return ADDRESS
    followed by their version. No code is installed at the sender. -/
namespace FormalEVM.TestProxyJournal
open World World.Execution IR.Auto IR.Auto.ProxyJournal IR.Auto.ServiceReplay Proof.Account.Proxy

def host : Address := 100
def user : Address := 101
def d : Config := ⟨102,103,104,true⟩
def update := EVM.write 4 selector

def body (v : UInt8) : Bytes :=
  [0x33,0x5f,0x55,0x30,0x5f,0x52,0x60,v,0x60,32,0x52,0x60,64,0x5f,0xf3]

def world (a b : Bytes) : State :=
  {ledger := {state := {}, code := fun x =>
    if x = host then d.runtime else if x = d.first then a else if x = d.second then b else []}}

def call (sender : Address) (data : Bytes := []) (keep := true) (static := false) (gas := 70000) :
    Request := {frame := ⟨host,host,sender,0,data,gas,static⟩, opening := some {}, keep}

def inputs : List Request :=
  [call user, call user update, call d.admin update false, call d.admin update true true,
   call user, call d.admin update, call user, call user [] true false 8]

def passed : Bool := Id.run do
  let some (qs,k) := replay d host (body 1) (body 2) (world (body 1) (body 2)) inputs
    | return false
  let reply := fun v => Exit.returned (EVM.write 32 host.val ++ EVM.write 32 v)
  let routed := qs.flatMap fun q => q.receipt.observed
  return qs.map (fun q => q.receipt.exit) ==
    [reply 1,.reverted [],.returned [],.exception,reply 1,.returned [],reply 2,.exception] &&
    routed.map (fun e => e.frame.codeAt) == [d.first,d.first,d.second] &&
    routed.all (fun e => e.kind == .delegateCall && e.frame.owner == host && e.frame.sender == user) &&
    qs.map (fun q => q.after.current tag) == [0,0,0,0,0,1,1,1] &&
    k.ledger.state.current host 0 == user.val && k.ledger.state.current host tag == 1 &&
    k.ledger.state.current d.first 0 == 0 && k.ledger.state.current d.second 0 == 0

example : passed = true := by native_decide

def accepts (code : Bytes) (i : Request := call user) :=
  (replay d host code (body 2) (world code (body 2)) [i]).isSome

-- A write to the proxy tag must fail the check even on an otherwise
-- successful request whose caller later discards the update.
#guard !accepts [0x60,1,0x5f,0x19,0x55,0] (call user [] false)
#guard !accepts [0x60,101,0x5f,0xf3]
#guard !accepts [0] {call user with frame := {(call user).frame with codeAt := d.first}}
#guard !(replay d host [0] [0] (world (body 1) [0]) []).isSome
#guard (replay d host [0] [0] (world [0] [0]) []).isSome

end FormalEVM.TestProxyJournal
