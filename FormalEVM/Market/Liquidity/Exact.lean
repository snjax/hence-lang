import FormalEVM.Market.Liquidity
import FormalEVM.Market.Liquidity.ExactOpen

/-! Exact run equations for both liquidity selectors. No assumptions on
    calldata length, value, gas or world replies. Unsupported execution is
    propagated by Option.bind directly from the dispatched child frames. -/
namespace FormalEVM.Market.Liquidity
open World World.Execution
open IR.Region (sig)
open DSL.Exchange (token factory)
set_option maxHeartbeats 500000
set_option maxRecDepth 48000

variable {j : State} {f : Frame} {keys : LP.Scope} {s : DSL.State}

def routeResult (j : State) (f : Frame) (pc : Nat) (k : Process → Option Outcome) :=
  if j.ledger.state.transient f.owner 0 = 0 then
    if f.gas < IR.GatedBucket.fee plan f then some ⟨j,.exception,0,[]⟩
    else k (entered j f pc)
  else some (Gate.refusal j f.gas)

theorem routed (j : State) (f : Frame) (pc : Nat) (k : Process → Option Outcome)
    (path : eval j (entered j f pc) = k (entered j f pc)) :
    continueAt j f pc = routeResult j f pc k := by
  unfold continueAt routeResult
  rw [path]

theorem Setup.deposit (h : Setup j f keys s) (sel fee : Nat) :
    let p := next (World.Execution.start j f) fee ⟨1501,[sel],[]⟩ j
    eval j p = addResult j s p ⟨factory s,h.valid.metadata.factory⟩
      ⟨token s,h.valid.metadata.token⟩ :=
  addExact (sel:=sel) (h.step ⟨1501,[sel],[]⟩ fee) rfl rfl rfl

theorem Setup.redeem (h : Setup j f keys s) (sel fee : Nat) :
    let p := next (World.Execution.start j f) fee ⟨1774,[sel],[]⟩ j
    eval j p = removeResult j s p ⟨token s,h.valid.metadata.token⟩ :=
  removeExact (sel:=sel) (h.step ⟨1774,[sel],[]⟩ fee) rfl rfl

theorem addLiquidity_exact (h : Setup j f keys s)
    (tag : sig (Pure.input f) = IR.ServiceRoute.tag (endpoint true)) :
    run j f = routeResult j f 1501 (fun p =>
      addResult j s p ⟨factory s,h.valid.metadata.factory⟩ ⟨token s,h.valid.metadata.token⟩) := by
  have go : run j f = continueAt j f 1501 := h.choose true tag
  rw [go]
  apply routed
  exact h.deposit (sig (Pure.input f)) (IR.GatedBucket.fee plan f)

theorem removeLiquidity_exact (h : Setup j f keys s)
    (tag : sig (Pure.input f) = IR.ServiceRoute.tag (endpoint false)) :
    run j f = routeResult j f 1774 (fun p =>
      removeResult j s p ⟨token s,h.valid.metadata.token⟩) := by
  have go : run j f = continueAt j f 1774 := h.choose false tag
  rw [go]
  apply routed
  exact h.redeem (sig (Pure.input f)) (IR.GatedBucket.fee plan f)

end FormalEVM.Market.Liquidity
