import FormalEVM.IR.Auto.ServiceReceipt

/-! Direct token-to-ETH completion. The bytecode pays the saved recipient
    first. Only a successful send can charge the caller, and only a funded
    true receipt can record the purchase, release the gate and return. -/
namespace FormalEVM.IR.Auto.ServiceDirectEth
open EVM World.Execution
open World hiding Bytes
open ServicePayEth
set_option maxRecDepth 10000
set_option maxHeartbeats 600000

structure Certificate (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes)
    (queryAt reject exit : Nat) (locks : ServiceReserve.Sites) (sites : ServicePriceInputs.Sites)
    (out : ServicePriceLimits.Targets)
    (perform gas sendEth collect ethPaid tokenPaid done reply : Nat) : Prop where
  pay : ServicePayEth.Certificate code queryAt reject exit locks sites out perform gas sendEth collect ethPaid
  charge : ServiceCharge.Certificate code reject collect perform gas
  logs : ServiceCompletion.Certificate raw deps code tokenPaid ethPaid done reply

open ServiceCompletion in
def receipt (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes)
    (ethPaid sold eth result : Nat) (j : State) (p : Process) :=
  let ev := ServiceCompletion.event raw deps "EthPurchase"
  Gate.finalResult j p (3 + (ServiceEmit.block code (ethPaid+2) ev).fee + 11 + 127)
    (settled p ev sold eth) (.returned (write 32 result))

def collectThen (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes)
    (perform gas collect ethPaid sold eth result : Nat) (j : State) (token to : Address)
    (p : Process) :=
  let rest := saved sold eth result to
  let q := next p 17 ⟨collect,sold::ethPaid::rest,p.cpu.memory⟩ p.journal
  if p.env.gas < 17 then some (⟨j,.exception,0,p.observations⟩ : Outcome)
  else ServiceCharge.outcome j q perform gas ethPaid sold token rest
    (receipt raw deps code ethPaid sold eth result j)

def outcome (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes)
    (perform gas sendEth collect ethPaid sold eth result : Nat) (j : State) (token to : Address)
    (p : Process) :=
  payThen j p to sendEth sold eth result
    (collectThen raw deps code perform gas collect ethPaid sold eth result j token to)

variable {raw : List Nat} {deps : DSL.Service.Imports} {code : Bytes}
  {queryAt reject exit : Nat} {locks sites out}
  {perform gas sendEth collect ethPaid tokenPaid done reply : Nat}
  {p : Process} {token to : Address} {sold eth result : Nat} {m : Bytes}

variable (h : Certificate raw deps code queryAt reject exit locks sites out
  perform gas sendEth collect ethPaid tokenPaid done reply)
include h

/-- The continuation accepts any saved stack after the purchase result.
    Its event payload fits because transferFrom provided a 100-byte request. -/
theorem Certificate.collected {xs : List Nat} (img : image p = code)
    (cpu : p.cpu = ⟨collect,sold::ethPaid::sold::eth::result::xs,m⟩)
    (mem : m.length = 64) (fit : sold < 2^256) (room : xs.length ≤ 1013)
    (slot : (project p.journal p.env.owner).current 0 = token.val)
    (rw : p.env.readOnly = false) (j : State) :
    eval j p = ServiceCharge.outcome j p perform gas ethPaid sold token (sold::eth::result::xs)
      (receipt raw deps code ethPaid sold eth result j) := by
  let rest := sold::eth::result::xs
  have width : (ethPaid::rest).length ≤ 1017 := by simp [rest]; omega
  refine h.charge.eval img cpu mem fit slot width h.logs.destinations.2 j _ ?_
  intro b accepted
  have back := ServiceReceipt.frameOfReturned (p:=ServiceCharge.packed p perform ethPaid sold rest)
    (r:=ServiceCharge.request p sold) h.charge.shared img rfl fit slot width rw accepted
  exact h.logs.eth (xs:=xs) (sold:=sold) (bought:=eth) (v:=result)
    back.img back.cpu (by omega) back.space back.rw j

theorem Certificate.afterSend (img : image p = code)
    (cpu : p.cpu = ⟨sendEth+5,saved sold eth result to,m⟩)
    (mem : m.length = 64) (fit : sold < 2^256)
    (slot : (project p.journal p.env.owner).current 0 = token.val)
    (rw : p.env.readOnly = false) (j : State) :
    eval j p = collectThen raw deps code perform gas collect ethPaid sold eth result j token to p := by
  have path := h.pay.toCollect img cpu
  unfold collectThen
  dsimp only
  rw [show p.cpu.memory = m by rw [cpu]]
  split
  · exact path.low (by assumption) j
  next enough =>
    rw [path.paid (Nat.le_of_not_lt enough) j]
    exact h.collected (p:=next p 17 ⟨collect,sold::ethPaid::saved sold eth result to,m⟩ p.journal)
      (eth:=eth) (result:=result) (xs:=[to.val]) img rfl mem fit (by simp) slot rw j

/-- All gas budgets and both actual child runs, including incomplete ones.
    The token address is carried across the recipient's stipend-limited run. -/
theorem Certificate.run (img : image p = code)
    (cpu : p.cpu = ⟨out.payEth,saved sold eth result to,m⟩)
    (mem : m.length = 64) (fit : sold < 2^256)
    (slot : (project p.journal p.env.owner).current 0 = token.val)
    (rw : p.env.readOnly = false) (j : State) :
    eval j p = outcome raw deps code perform gas sendEth collect ethPaid sold eth result j token to p := by
  refine h.pay.payThenChecked img cpu mem slot j _ ?_
  exact fun _ same back size keep flag => h.afterSend same back size fit keep (flag.trans rw) j

end FormalEVM.IR.Auto.ServiceDirectEth
