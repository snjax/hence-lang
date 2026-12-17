import FormalEVM.IR.Auto.ServicePaymentReturn
import FormalEVM.IR.Auto.ServicePayout
import FormalEVM.IR.Auto.ServiceCharge

namespace FormalEVM.IR.Auto.ServiceReceipt
open EVM World.Execution ServiceCharge
open World hiding Bytes
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

variable {code : Bytes} {reject collect perform gas ret : Nat} {p : Process}
  {token : Address} {tail : List Nat} {m : Bytes} {r : Transfer.Request}
  {raw : List Nat} {deps : DSL.Service.Imports} {issued removed done reply : Nat}

def tokenResult (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes)
    (j : State) (p : Process) (token to : Address) (perform gas tokenPaid x y z : Nat) :=
  if p.env.gas < 70 then some ⟨j,.exception,0,p.observations⟩
      else finishWith j (ServicePayout.packed p perform tokenPaid x y z to)
        gas token (.transfer to x) tokenPaid [x,y,z,to.val]
        (ServiceCompletion.tokenResult raw deps code tokenPaid x y z j)

theorem payout {queryAt exit locks sites out tokenPaid ethPaid x y z} {to : Address}
    (h : ServicePayout.Certificate code queryAt reject exit locks sites out perform gas tokenPaid)
    (logs : ServiceCompletion.Certificate raw deps code tokenPaid ethPaid done reply)
    (img : image p = code) (cpu : p.cpu = ⟨out.payToken,[x,y,z,to.val],m⟩)
    (len : m.length = 64) (fit : x < 2^256)
    (slot : (project p.journal p.env.owner).current 0 = token.val)
    (rw : p.env.readOnly = false) (j : State) :
    eval j p = tokenResult raw deps code j p token to perform gas tokenPaid x y z := by
  unfold tokenResult
  rw [h.checked img cpu len fit slot j]
  apply ite_congr rfl (fun _ => rfl)
  intro _
  refine link (p := ServicePayout.packed p perform tokenPaid x y z to) (r := .transfer to x)
    (tail := [x,y,z,to.val]) (ret := tokenPaid) h.shared img rfl fit slot (by simp) rw ?_
  exact fun _ b => logs.token b.img b.cpu (by simp) b.space b.rw j

def refundResult (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes)
    (j : State) (p : Process) (token to : Address) (payToken perform gas tokenPaid x : Nat) :=
  ServicePayout.refundThen j p to payToken x fun r n =>
    tokenResult raw deps code j r token to perform gas tokenPaid n x x

theorem refund {queryAt exit locks sites out tokenPaid ethPaid x} {to : Address}
    (h : ServicePayout.Certificate code queryAt reject exit locks sites out perform gas tokenPaid)
    (logs : ServiceCompletion.Certificate raw deps code tokenPaid ethPaid done reply)
    (img : image p = code) (owner : p.env.codeAt = p.env.owner)
    (busy : Gate.locked p.journal p.env.owner)
    (cpu : p.cpu = ⟨out.refund,[0,p.env.sender.val,p.env.value-x,0,0,0,0,x,to.val],m⟩)
    (len : m.length = 64) (excess : x < p.env.value)
    (slot : (project p.journal p.env.owner).current 0 = token.val)
    (rw : p.env.readOnly = false) (j : State) :
    eval j p = refundResult raw deps code j p token to out.payToken perform gas tokenPaid x :=
  h.refundThenChecked img owner busy cpu len excess slot j _
    (fun _ _ imageR stack fit asset mode _ =>
      payout h logs imageR stack len fit asset (mode.trans rw) j)

end FormalEVM.IR.Auto.ServiceReceipt
