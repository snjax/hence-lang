import FormalEVM.World.BalanceCall
import FormalEVM.World.WireCall

/-! The two ERC-20 transfer requests used by exchanges. The request constrains
    the caller's ABI and memory. No code, layout, return data or effect of the
    remote contract is assumed. -/
namespace FormalEVM.World.Execution.Transfer
open Calls
set_option maxRecDepth 8000
set_option maxHeartbeats 680000

inductive Request where
  | transfer (dst : Address) (amount : Nat)
  | transferFrom (src dst : Address) (amount : Nat)
  deriving DecidableEq, Repr

namespace Request

def signature : Request → DSL.Signature
  | .transfer .. => ⟨"transfer",[.address,.uint],.bool,.nonpayable⟩
  | .transferFrom .. => ⟨"transferFrom",[.address,.address,.uint],.bool,.nonpayable⟩

def amount : Request → Nat
  | .transfer _ n | .transferFrom _ _ n => n

def args : Request → List Nat
  | .transfer dst n => [dst.val,n]
  | .transferFrom src dst n => [src.val,dst.val,n]

def id : Request → Nat
  | .transfer .. => 0xa9059cbb
  | .transferFrom .. => 0x23b872dd

def size : Request → Nat
  | .transfer .. => 68
  | .transferFrom .. => 100

def payload : Request → Bytes
  | .transfer dst n => EVM.write 32 dst.val ++ EVM.write 32 n
  | .transferFrom src dst n => EVM.write 32 src.val ++ (EVM.write 32 dst.val ++ EVM.write 32 n)

def bytes (r : Request) := EVM.write 4 r.id ++ r.payload

@[simp] theorem bytes_length (r : Request) : r.bytes.length = r.size := by
  cases r <;> simp [size,bytes,payload]

theorem selector (r : Request) : EVM.methodID r.signature.canonical = r.id := by
  cases r <;> simp only [signature,id] <;> decide +kernel

theorem wire {r : Request} (fit : r.amount < 2^256) :
    Wire.arguments r.signature.inputs r.args = some r.payload := by
  cases r with
  | transfer dst n =>
    change n < 2^256 at fit
    simp [signature,args,Wire.arguments,DSL.Ty.fits,dst.isLt,fit,Wire.pack,payload]
  | transferFrom src dst n =>
    change n < 2^256 at fit
    simp [signature,args,Wire.arguments,DSL.Ty.fits,src.isLt,dst.isLt,fit,Wire.pack,payload]

/-- The target and evaluated arguments come from the exchange's DSL.
    The selectors here are proved against the canonical signatures. -/
theorem encoded {r : Request} {token : Address} {i : DSL.Interaction} {ctx : DSL.Context}
    (fit : r.amount < 2^256) (method : i.method = r.signature)
    (target : i.target.eval ctx = some token.val)
    (args : DSL.wireArgs ctx i.method.inputs i.args = some r.args) :
    Wire.request Wire.ethereum i ctx = some ⟨token,r.bytes,.call 0⟩ := by
  rw [method] at args
  have mode : r.signature.mutability = .nonpayable := by cases r <;> rfl
  simp [Wire.request,target,token.isLt,method,args,wire fit,Wire.ethereum,selector,mode,bytes,Wire.pack]

end Request

abbrev fee := Balance.fee
abbrev grant := Balance.grant
abbrev entry := Balance.entry
abbrev stop := Balance.stop
abbrev atCall := Balance.atCall

def child (p : Process) (token : Address) (r : Request) : Frame :=
  ⟨token,token,p.env.owner,0,r.bytes,grant p token,p.env.readOnly⟩

def buffer (p : Process) := EVM.slice p.cpu.memory 0 (32 * EVM.words p.cpu.memory.length)

def memory (p : Process) (e : Exit) : Bytes :=
  EVM.put (buffer p) 0 ((data e).take 32)

def finish (p : Process) (token : Address) (r : Request) (rest : List Nat) (a : Outcome) : Process :=
  { env := {p.env with gas := p.env.gas - fee p token - grant p token + a.gasLeft}
    cpu := ⟨p.cpu.pc+2,(if a.exit.success then 1 else 0)::rest,memory p a.exit⟩
    journal := {a.finish (p.journal.touch token) with depth := p.journal.depth}
    returnData := data a.exit
    observations := p.observations ++ (⟨.call 0,child p token r,a.exit,a.gasLeft⟩ :: a.observed) }

def declined (p : Process) (token : Address) (r : Request) (rest : List Nat) : Process :=
  {finish p token r rest (stop p token) with observations := p.observations}

structure Site (p : Process) (token : Address) (r : Request) (rest : List Nat) : Prop where
  op : opcode p = 0x5a
  call : (image p)[p.cpu.pc+1]? = some 0xf1
  stack : p.cpu.stack = token.val::0::0::r.size::0::32::rest
  memory : ∃ tail, p.cpu.memory = r.bytes ++ tail
  width : rest.length ≤ 1017
  fit : r.amount < 2^256

/-- A CALL success bit alone is insufficient to satisfy require token.transfer(...). -/
def accepted (q : Process) : Prop :=
  q.cpu.stack.head? = some 1 ∧ 32 ≤ q.returnData.length ∧ EVM.read 32 q.cpu.memory = 1

variable {p : Process} {token : Address} {r : Request} {rest : List Nat} {a : Outcome}

theorem children (p : Process) (token : Address) (r : Request) :
    p.env.child (.call 0) token r.bytes (grant p token) = some (child p token r) := by
  simp [Frame.child,child]

end FormalEVM.World.Execution.Transfer
