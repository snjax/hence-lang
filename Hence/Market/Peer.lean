import Hence.Market.Layout
import Hence.Market.Guards
import Hence.DSL.Exchange.Interfaces
import Hence.IR.ServiceCall

/-! ETH-facing peer calls by the exchange router. The peers are ABI-only.
    The assembly takes raw amounts and deadlines from the original calldata
    and a checked recipient and payment from the stack. -/
namespace Hence.Market.Peer
open World World.Execution DSL.Service
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

inductive Mode where
  | input
  | output (sold : Nat)

def Mode.start : Mode → Nat
  | .input => Layout.riCollected
  | .output _ => Layout.roCollected

def Mode.pc (mode : Mode) := mode.start + 35

def Mode.words : Mode → List Nat
  | .input => []
  | .output sold => [sold]

def Mode.stack (mode : Mode) (value : Nat) (peer recipient : Address) (xs : List Nat) :=
  mode.words ++ value::peer.val::recipient.val::xs

def Mode.signature : Mode → DSL.Signature
  | .input => ⟨"ethToTokenTransferInput",[.uint,.uint,.address],.uint,.nonpayable⟩
  | .output _ => ⟨"ethToTokenTransferOutput",[.uint,.uint,.address],.uint,.nonpayable⟩

def Mode.selector : Mode → Nat
  | .input => 0xad65d76d
  | .output _ => 0x0b573638

def Mode.offset : Mode → Nat
  | .input => 36
  | .output _ => 4

def word (i : EVM.Input) (off : Nat) := EVM.read 32 (i.data.drop off)

def Mode.args (mode : Mode) (p : Process) (recipient : Address) :=
  [word (Pure.input p.env) mode.offset,word (Pure.input p.env) 100,recipient.val]

def Mode.request (mode : Mode) (p : Process) (value : Nat) (peer recipient : Address) :
    DSL.Service.Invocation :=
  .abi peer.val value mode.signature (mode.args p recipient) .abi .closed

def first (id x : Nat) := EVM.write 4 id ++ EVM.write 32 x

def Mode.data (mode : Mode) (i : EVM.Input) (recipient : Address) :=
  first mode.selector (word i mode.offset) ++ EVM.write 32 (word i 100) ++ EVM.write 32 recipient.val

def quoteSig : DSL.Signature := ⟨"getEthToTokenOutputPrice",[.uint],.uint,.view⟩

def quoteRequest (p : Process) (peer : Address) : DSL.Service.Invocation :=
  .abi peer.val 0 quoteSig [word (Pure.input p.env) 4] .abi .closed

def quoteData (i : EVM.Input) := first 0x59e94862 (word i 4)

theorem declared : DSL.Exchange.Full.peerABI.functions =
    [quoteSig,Mode.input.signature,(Mode.output 0).signature] := rfl

theorem Mode.tag (mode : Mode) : EVM.methodID mode.signature.canonical = mode.selector := by
  cases mode with
  | input => decide +kernel
  | output sold => change EVM.methodID (Mode.output 0).signature.canonical = 0x0b573638; decide +kernel

theorem quoteTag : EVM.methodID quoteSig.canonical = 0x59e94862 := by decide +kernel

theorem fits (i : EVM.Input) (off : Nat) : word i off < 2^256 := EVM.read_lt _ _

@[simp] theorem first_length (id x : Nat) : (first id x).length = 36 := by simp [first]

@[simp] theorem Mode.length (mode : Mode) (i : EVM.Input) (recipient : Address) :
    (mode.data i recipient).length = 100 := by simp [Mode.data]

@[simp] theorem quoteLength (i : EVM.Input) : (quoteData i).length = 36 := first_length _ _

theorem Mode.message (mode : Mode) (p : Process) (value : Nat) (peer recipient : Address) :
    IR.ServiceRoute.message (mode.request p value peer recipient) =
      some ⟨mode.data (Pure.input p.env) recipient,value⟩ := by
  have sig : mode.signature.inputs = [.uint,.uint,.address] := by cases mode <;> rfl
  have bound : DSL.Ty.address.fits recipient.val = true := decide_eq_true recipient.isLt
  have valid (off : Nat) : DSL.Ty.uint.fits (word (Pure.input p.env) off) = true :=
    decide_eq_true (fits _ _)
  simp [request,IR.ServiceRoute.message,sig,tag,args,Wire.arguments,bound,valid,Wire.pack,data,first]

theorem quoteMessage (p : Process) (peer : Address) :
    IR.ServiceRoute.message (quoteRequest p peer) = some ⟨quoteData (Pure.input p.env),0⟩ := by
  have sig : quoteSig.inputs = [.uint] := rfl
  have valid : DSL.Ty.uint.fits (word (Pure.input p.env) 4) = true := decide_eq_true (fits _ _)
  simp [quoteRequest,IR.ServiceRoute.message,quoteTag,sig,Wire.arguments,valid,
    Wire.pack,quoteData,first]

theorem Mode.child (mode : Mode) (p : Process) (value : Nat) (peer recipient : Address) :
    let child := PeerCall.child p peer value (mode.data (Pure.input p.env) recipient)
    IR.ServiceRoute.message (mode.request p value peer recipient) = some (Pure.input child) ∧
    (mode.request p value peer recipient).target = child.codeAt.val ∧
    (mode.request p value peer recipient).static p.env.readOnly = child.readOnly ∧
    child.owner = child.codeAt ∧ child.sender = p.env.owner :=
  ⟨mode.message _ _ _ _,rfl,by change _ = p.env.readOnly; cases mode <;> cases p.env.readOnly <;> rfl,rfl,rfl⟩

theorem quoteChild (p : Process) (peer : Address) :
    let child := StaticRead.child p peer (quoteData (Pure.input p.env))
    IR.ServiceRoute.message (quoteRequest p peer) = some (Pure.input child) ∧
    (quoteRequest p peer).target = child.codeAt.val ∧
    (quoteRequest p peer).static p.env.readOnly = child.readOnly ∧
    child.owner = child.codeAt ∧ child.sender = p.env.owner :=
  ⟨quoteMessage _ _,rfl,by cases p.env.readOnly <;> rfl,rfl,rfl⟩

end Hence.Market.Peer
