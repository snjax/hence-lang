import FormalEVM.Market.Peer
import FormalEVM.Market.QueryReturn
import FormalEVM.Market.FindReturn
import FormalEVM.Market.Token.Call
import FormalEVM.Exchange.Payment

/-! Frame-level ABI observations. The child and its input are those of the
    concrete machine. None of the following lemmas assume the child succeeds. -/
namespace FormalEVM.Market.Request
open World World.Execution DSL.Service
set_option maxRecDepth 20000
set_option maxHeartbeats 700000

def Binds (p : Process) (call : DSL.Service.Invocation) (f : World.Frame) : Prop :=
  IR.ServiceRoute.message call = some (Pure.input f) ∧ call.target = f.codeAt.val ∧
    call.static p.env.readOnly = f.readOnly ∧ f.owner = f.codeAt ∧ f.sender = p.env.owner

def read (token owner : Address) : DSL.Service.Invocation :=
  .abi token.val 0 DSL.Exchange.balanceOf [owner.val] .abi .closed

def write (token : Address) (r : Transfer.Request) : DSL.Service.Invocation :=
  .abi token.val 0 r.signature r.args .abi .closed

set_option maxHeartbeats 1800000 in
theorem balanceSelector : EVM.methodID DSL.Exchange.balanceOf.canonical = 0x70a08231 := by
  decide +kernel

theorem balanceMessage (token owner : Address) :
    IR.ServiceRoute.message (read token owner) = some ⟨Balance.query owner,0⟩ := by
  have arg : Wire.arguments DSL.Exchange.balanceOf.inputs [owner.val] =
      some (EVM.write 32 owner.val) := by
    simp [DSL.Exchange.balanceOf,Wire.arguments,Wire.pack,DSL.Ty.fits,owner.isLt]
  simp only [read,IR.ServiceRoute.message,arg,balanceSelector]
  rfl

theorem transferMessage (token : Address) {r : Transfer.Request} (fit : r.amount < 2^256) :
    IR.ServiceRoute.message (write token r) = some ⟨r.bytes,0⟩ := by
  simp only [write,IR.ServiceRoute.message,Transfer.Request.wire fit,Transfer.Request.selector]
  rfl

theorem balance (p : Process) (token : Address) :
    Binds p (read token p.env.owner) (Query.child p token) :=
  ⟨balanceMessage _ _,rfl,by cases p.env.readOnly <;> rfl,rfl,rfl⟩

theorem transfer (p : Process) (token : Address) {r : Transfer.Request} (fit : r.amount < 2^256) :
    Binds p (write token r) (Transfer.child p token r) :=
  ⟨transferMessage _ fit,rfl,by change _ = p.env.readOnly; cases r <;> cases p.env.readOnly <;> rfl,
    rfl,rfl⟩

theorem token (p : Process) (target : Address) {r : Transfer.Request}
    (fit : r.amount < 2^256) (ret : Nat) (tail : List Nat) :
    Binds p (write target r) (Transfer.child (Market.Token.ready p target r ret tail) target r) :=
  transfer p target fit

theorem factory (p : Process) (target asset : Address) :
    Binds p (Exchange.Factory.request target asset)
      (StaticRead.child p target (Exchange.Factory.query asset)) :=
  Exchange.Factory.child p target asset

theorem find (p : Process) (target asset : Address) (ret : Nat) (tail : List Nat) :
    Binds p (Exchange.Factory.request target asset)
      (StaticRead.child (Find.ready p asset ret tail) target (Exchange.Factory.query asset)) :=
  factory p target asset

theorem peer (mode : Peer.Mode) (p : Process) (value : Nat) (target recipient : Address) :
    Binds p (mode.request p value target recipient)
      (PeerCall.child p target value (mode.data (Pure.input p.env) recipient)) :=
  mode.child p value target recipient

theorem quote (p : Process) (target : Address) :
    Binds p (Peer.quoteRequest p target)
      (StaticRead.child p target (Peer.quoteData (Pure.input p.env))) :=
  Peer.quoteChild p target

theorem payment (p : Process) (target : Address) (value : Nat) :
    Binds p (Exchange.Payment.request target value) (Send.child p target value) ∧
      (Send.child p target value).gas = Send.grant value := by
  obtain ⟨h,t,s,o,c,g⟩ := Exchange.Payment.child p target value
  exact ⟨⟨h,t,s,o,c⟩,g⟩

end FormalEVM.Market.Request
