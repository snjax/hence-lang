import FormalEVM.DSL.Exchange.Interfaces
import FormalEVM.IR.ServiceCall
import FormalEVM.World.StaticAddress
import FormalEVM.World.Boundary

/-! Factory.getExchange(address). ABI-only calls, no assumptions about
    code or replies at the factory address. Registration, target != zero
    and target != self are caller checks, separate from ABI decoding. -/
namespace FormalEVM.Exchange.Factory
open World World.Execution DSL.Service
set_option maxRecDepth 9000

def signature : DSL.Signature := ⟨"getExchange",[.address],.address,.view⟩

theorem declared : DSL.Exchange.Full.factoryABI.functions = [signature] := rfl

set_option maxHeartbeats 1600000 in
theorem selector : EVM.methodID signature.canonical = 0x06f2bf62 := by decide +kernel

def query (asset : Address) : Bytes :=
  EVM.write 4 0x06f2bf62 ++ EVM.write 32 asset.val

@[simp] theorem length (asset : Address) : (query asset).length = 36 := by simp [query]

def request (target asset : Address) : Invocation :=
  .abi target.val 0 signature [asset.val] .abi .closed

def reply (ex : Exit) : Answer := .abi (Wire.decode .address ex).reply

theorem message (target asset : Address) :
    IR.ServiceRoute.message (request target asset) = some ⟨query asset,0⟩ := by
  have arg : Wire.arguments signature.inputs [asset.val] = some (EVM.write 32 asset.val) := by
    simp [signature,Wire.arguments,Wire.pack,DSL.Ty.fits,asset.isLt]
  simp only [request,IR.ServiceRoute.message,arg,selector]
  rfl

theorem child (p : Process) (target asset : Address) :
    let child := StaticRead.child p target (query asset)
    IR.ServiceRoute.message (request target asset) = some (Pure.input child) ∧
    (request target asset).target = child.codeAt.val ∧
    (request target asset).static p.env.readOnly = child.readOnly ∧
    child.owner = child.codeAt ∧ child.sender = p.env.owner :=
  ⟨message _ _,rfl,by cases p.env.readOnly <;> rfl,rfl,rfl⟩

def resume (before : DSL.Service.Execution) (target asset : Address) (ex : Exit) :
    DSL.Service.Execution :=
  let seen := {before with trace := before.trace ++ [Effect.call (request target asset) (reply ex)]}
  match StaticRead.answer ex with
  | some x => {seen with frame := {before.frame with responses := before.frame.responses ++ [x]}}
  | none => seen.fail

theorem replay (before : DSL.Service.Execution) (target asset : Address) (ex : Exit) (ro : Bool) :
    ({before with pending := reply ex :: before.pending} : DSL.Service.Execution).invoke ro
      (request target asset) = some (resume before target asset ex) := by
  unfold resume reply StaticRead.answer
  cases dec : Wire.decode .address ex with
  | value x =>
    have ok : DSL.Ty.address.fits x = true := Wire.reply_fits (ty:=.address) (e:=ex)
      (by rw [dec];rfl)
    cases ro <;> simp [DSL.Service.Execution.invoke,request,Invocation.amount,Wire.Decoded.reply,StaticRead.value,
      show signature.output = .address from rfl,ok]
  | _ => cases ro <;> rfl

abbrev Site (p : Process) (target asset : Address) (rest : List Nat) :=
  StaticRead.Site p target (query asset) rest

theorem checked {p : Process} {target asset : Address} {rest : List Nat} {reject : Nat}
    (h : Site p target asset rest) (g : StaticRead.Guard (image p) (p.cpu.pc+2) reject) (j : State) :
    eval j p = if p.env.gas < StaticRead.fee p target then some ⟨j,.exception,0,p.observations⟩
      else if p.journal.depth+1 > 1024 then
        StaticRead.settle j (StaticRead.declined p target rest) rest .refused
      else (run (StaticRead.entry p target) (StaticRead.child p target (query asset))).bind
        (fun a => StaticRead.settle j (StaticRead.finish p target (query asset) rest a) rest a.exit) :=
  h.checked g j

end FormalEVM.Exchange.Factory
