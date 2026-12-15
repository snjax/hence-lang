import FormalEVM.IR.Auto.ServiceDirectEth
import FormalEVM.IR.Auto.ServiceQuoteResult

/-! Interpret the economic decision once for all direct calls, including
    receive. Control flow comes from the checked price guard. Its success
    continuations only use the actual child runs and the shared receipt. -/
namespace FormalEVM.IR.Auto.ServiceSettlement
open EVM World.Execution ServicePriceLimits
open World hiding Bytes
open DSL.Exchange (Direction Exact)
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

structure Certificate (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes)
    (queryAt reject exit : Nat) (locks : ServiceReserve.Sites) (sites : ServicePriceInputs.Sites)
    (out : Targets) (perform gas sendEth collect ethPaid tokenPaid done reply : Nat) : Prop where
  tokens : ServicePayout.Certificate code queryAt reject exit locks sites out perform gas tokenPaid
  ether : ServiceDirectEth.Certificate raw deps code queryAt reject exit locks sites out
    perform gas sendEth collect ethPaid tokenPaid done reply

def settle (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes)
    (reject : Nat) (out : Targets) (perform gas sendEth collect ethPaid tokenPaid : Nat)
    (j : State) (p : Process) (token to : Address) (x cost : Nat) (d : Decision) : Option Outcome :=
  let cpu := d.frame out reject (Pure.input p.env) p.env.sender.val x to.val p.cpu.memory
  let q := next p cost cpu p.journal
  match d with
  | .denied => Gate.rejected j p (cost+5)
  | .token a b z => Market.Exact.low j p cost
      (ServiceReceipt.tokenResult raw deps code j q token to perform gas tokenPaid a b z)
  | .refund n => Market.Exact.low j p cost
      (ServiceReceipt.refundResult raw deps code j q token to out.payToken perform gas tokenPaid n)
  | .eth a b z => Market.Exact.low j p cost
      (ServiceDirectEth.outcome raw deps code perform gas sendEth collect ethPaid a b z j token to q)

def outcome (raw : List Nat) (deps : DSL.Service.Imports) (code : Bytes)
    (reject : Nat) (out : Targets) (perform gas sendEth collect ethPaid tokenPaid : Nat)
    (j : State) (token to : Address) (dir : Direction) (e : Exact) (limit : Nat)
    (p : Process) (x : Nat) : Option Outcome :=
  let r := choose (Pure.input p.env) x limit dir e (out.strict (Pure.input p.env) dir e)
  settle raw deps code reject out perform gas sendEth collect ethPaid tokenPaid j p token to x ((out.rules dir e).extra + r.1) r.2

variable {raw : List Nat} {deps : DSL.Service.Imports} {code : Bytes}
  {queryAt reject exit : Nat} {locks sites out}
  {perform gas sendEth collect ethPaid tokenPaid done reply : Nat}
  {p : Process} {token to : Address} {x cost : Nat}

variable (h : Certificate raw deps code queryAt reject exit locks sites out
  perform gas sendEth collect ethPaid tokenPaid done reply)
include h

theorem Certificate.finish {d : Decision} (img : image p = code)
    (owner : p.env.codeAt = p.env.owner) (busy : Gate.locked p.journal p.env.owner)
    (len : p.cpu.memory.length = 64) (slot : (project p.journal p.env.owner).current 0 = token.val)
    (rw : p.env.readOnly = false) (deny : Gate.Deny code reject)
    (valid : d.valid (Pure.input p.env))
    (path : Gate.Linear p cost (next p cost
      (d.frame out reject (Pure.input p.env) p.env.sender.val x to.val p.cpu.memory) p.journal))
    (j : State) :
    eval j p = settle raw deps code reject out perform gas sendEth collect ethPaid tokenPaid
      j p token to x cost d := by
  let target (kind : Decision) := next p cost
    (kind.frame out reject (Pure.input p.env) p.env.sender.val x to.val p.cpu.memory) p.journal
  cases d with
  | denied =>
    subst code
    exact Gate.Deny.linear (q:=target .denied) (s:=[x,to.val]) (m:=p.cpu.memory) deny path rfl (by simp) j
  | token a b z =>
    refine Market.Exact.adv path ?_
    exact ServiceReceipt.payout (p:=target (.token a b z)) (x:=a) (y:=b) (z:=z) (to:=to)
      h.tokens h.ether.logs img rfl len valid slot rw j
  | refund n =>
    refine Market.Exact.adv path ?_
    exact ServiceReceipt.refund (p:=target (.refund n)) (x:=n) (to:=to)
      h.tokens h.ether.logs img owner busy rfl len valid slot rw j
  | eth a b z =>
    refine Market.Exact.adv path ?_
    exact h.ether.run (p:=target (.eth a b z)) (sold:=a) (eth:=b) (result:=z) (to:=to) img rfl len valid slot rw j

theorem Certificate.run (dir : Direction) (e : Exact) (limit : Nat)
    (img : image p = code) (owner : p.env.codeAt = p.env.owner)
    (busy : Gate.locked p.journal p.env.owner)
    (cpu : p.cpu = ⟨(sites dir e).resume,x::saved dir e limit to.val,p.cpu.memory⟩)
    (len : p.cpu.memory.length = 64) (fit : x < modulus) (value : p.env.value < modulus)
    (slot : (project p.journal p.env.owner).current 0 = token.val)
    (rw : p.env.readOnly = false) (j : State) :
    eval j p = outcome raw deps code reject out perform gas sendEth collect ethPaid tokenPaid
      j token to dir e limit p x := by
  have limits := h.tokens.limits
  have path := limits.read (d:=snapshot p) (dir:=dir) (k:=e) (l:=limit) (t:=to.val)
    (x:=x) (m:=p.cpu.memory) value p img rfl cpu
  exact h.finish (x:=x) (to:=to) img owner busy len slot rw
    (limits.inputs.reader.site dir e).gate.deny (validChoice _ x limit dir e fit (out.strict (Pure.input p.env) dir e)) path j

/-- Start at the lock. The continuation is determined before balanceOf.
    All normal, refused, interrupted and underfunded branches are included. -/
theorem Certificate.trade {head : Nat} {xs : List Nat} (dir : Direction) (e : Exact) (limit : Nat)
    (img : image p = code) (owner : p.env.codeAt = p.env.owner)
    (cpu : p.cpu = ⟨(locks dir e).acquire,head::xs,[]⟩)
    (args : head::xs = saved dir e limit to.val)
    (asset : (project p.journal p.env.owner).current 0 = token.val)
    (bound : (snapshot p).balance < modulus)
    (paid : (snapshot p).input.value ≤ (snapshot p).balance)
    (free : dir = .tokenToEth → (snapshot p).input.value = 0)
    (pos : 0 < ServicePriceInputs.amount (snapshot p) dir e)
    (j : State) :
    eval j p = ServiceQuoteResult.outcome j p token queryAt reject exit (locks dir e)
      (sites dir e).resume dir e head xs
      (outcome raw deps code reject out perform gas sendEth collect ethPaid tokenPaid
        j token to dir e limit) := by
  have width : xs.length ≤ 1016 := by
    have le := congrArg List.length args
    unfold saved at le
    split at le <;> simp only [List.length_cons, List.length_nil] at le <;> omega
  refine h.tokens.limits.inputs.direct dir e img cpu asset width bound paid free pos j _ ?_
  intro b x ready
  have cpuB := ready.cpu
  rw [args] at cpuB
  exact h.run dir e limit ready.img (by rw [ready.frame]; exact owner)
    ready.busy cpuB ready.size ready.fit
    (by rw [ready.frame]; exact Nat.lt_of_le_of_lt paid bound) ready.slot ready.rw j

end FormalEVM.IR.Auto.ServiceSettlement
