import FormalEVM.Market.Selector
import FormalEVM.Market.Liquidity.Receipt
import FormalEVM.Market.Liquidity.Short

/-! Proof roots for the two liquidity selectors in the full market image. -/
namespace FormalEVM.Market.Liquidity
open World World.Execution
open IR.Region (sig)
set_option maxHeartbeats 550000
set_option maxRecDepth 48000

def origin (j : State) (f : Frame) (keys : LP.Scope) (s : DSL.State) : Origin :=
  ⟨j,f.owner,keys,s⟩

structure Setup (j : State) (f : Frame) (keys : LP.Scope) (s : DSL.State) : Prop where
  image : j.ledger.code f.codeAt = code
  native : Calls.precompile f.codeAt = false
  direct : f.codeAt = f.owner
  rep : Exchange.Represents keys (project j f.owner) s
  valid : DSL.Exchange.Valid s
  funds : (Exchange.ambient j f).Valid
  clean : DSL.Ambient.Clean s

def isLocked (j : State) (f : Frame) := decide (j.ledger.state.transient f.owner 0 ≠ 0)

variable {j : State} {f : Frame} {keys : LP.Scope} {s : DSL.State}

theorem Setup.step (h : Setup j f keys s) (cpu : EVM.Frame) (gas : Nat) :
    Start (origin j f keys s) (next (World.Execution.start j f) gas cpu j) := by
  constructor
  · exact h.image
  · rfl
  · exact h.direct
  · exact h.rep
  · exact h.valid
  · exact h.funds

theorem Setup.start (h : Setup j f keys s) (pc : Nat) :
    Start (origin j f keys s) (entered j f pc) :=
  h.step ⟨pc,[sig (Pure.input f)],[]⟩ (IR.GatedBucket.fee plan f)

theorem Setup.choose (h : Setup j f keys s) (d : Bool)
    (tag : sig (Pure.input f) = IR.ServiceRoute.tag (endpoint d)) :
    run j f = continueAt j f (if d then 1501 else 1774) := by
  have hit : Operation.Hit (.liquidity d) (Pure.input f) := by
    apply Operation.hit
    simp only [Operation.row,Operation.endpoint]
    exact tag
  exact hit.execution h.native h.image

def dispatchResult (o : Origin) (p : Process) (lock : Bool) (gas fee : Nat) :=
  if lock then some (Gate.refusal o.entry gas) else
    if gas < fee then some ⟨o.entry,.exception,0,[]⟩ else eval o.entry p

theorem dispatchResult_eq (j : State) (f : Frame) (keys : LP.Scope) (s : DSL.State) (pc : Nat) :
    continueAt j f pc = dispatchResult (origin j f keys s) (entered j f pc) (isLocked j f)
      f.gas (IR.GatedBucket.fee plan f) := by
  unfold continueAt dispatchResult
  simp only [isLocked,decide_eq_true_eq,ite_not];rfl

theorem Checks.fromDispatch {o : Origin} {p : Process} (m : Bool → Model)
    (obs : p.observations = []) (unlocked : Checks o p [] (m false))
    (locked : m true [] = some (⟨.failure .empty,[]⟩,o.source)) (lock : Bool) (gas fee : Nat) :
    Handles o [] [] (m lock) (dispatchResult o p lock gas fee) := by
  unfold dispatchResult
  cases lock
  · simp only [Bool.false_eq_true,↓reduceIte]
    split
    · exact .fault
    rw [← obs];exact unlocked
  · simp only [↓reduceIte,Gate.refusal]
    split
    · exact .fault
    exact .revert locked

theorem Start.addResult {o : Origin} {p : Process} {sel : Nat} (h : Start o p)
    (obs : p.observations = []) (cpu : p.cpu = ⟨1501,[sel],[]⟩)
    (clean : DSL.Ambient.Clean o.source) (size : 100 ≤ p.env.data.length)
    (lock : Bool) (gas fee : Nat) :
    Conforms o (supplyService o p lock) (dispatchResult o p lock gas fee) :=
  h.issue clean (Checks.fromDispatch (addSpec o p) obs (adding h cpu size) rfl lock gas fee)

theorem Setup.addAt (h : Setup j f keys s) (size : 100 ≤ f.data.length)
    (lock : Bool) (sel fee : Nat) :
    let p := next (World.Execution.start j f) fee ⟨1501,[sel],[]⟩ j
    Conforms (origin j f keys s) (supplyService (origin j f keys s) p lock)
      (dispatchResult (origin j f keys s) p lock f.gas fee) :=
  (h.step ⟨1501,[sel],[]⟩ fee).addResult (sel:=sel) rfl rfl h.clean size lock f.gas fee

theorem addLiquidity (h : Setup j f keys s)
    (tag : sig (Pure.input f) = IR.ServiceRoute.tag (endpoint true)) (size : 100 ≤ f.data.length) :
    Conforms (origin j f keys s)
      (supplyService (origin j f keys s) (entered j f 1501) (isLocked j f)) (run j f) := by
  have go : run j f = continueAt j f 1501 := h.choose true tag
  rw [go,dispatchResult_eq j f keys s]
  exact h.addAt size (isLocked j f) (sig (Pure.input f)) (IR.GatedBucket.fee plan f)

theorem Start.removeResult {o : Origin} {p : Process} {sel : Nat} (h : Start o p)
    (obs : p.observations = []) (cpu : p.cpu = ⟨1774,[sel],[]⟩)
    (clean : DSL.Ambient.Clean o.source) (size : 132 ≤ p.env.data.length)
    (lock : Bool) (gas fee : Nat) :
    Conforms o (redeemService o p lock) (dispatchResult o p lock gas fee) :=
  h.burn clean (Checks.fromDispatch (removeSpec o p) obs (removing h cpu size) rfl lock gas fee)

theorem Setup.removeAt (h : Setup j f keys s) (size : 132 ≤ f.data.length)
    (lock : Bool) (sel fee : Nat) :
    let p := next (World.Execution.start j f) fee ⟨1774,[sel],[]⟩ j
    Conforms (origin j f keys s) (redeemService (origin j f keys s) p lock)
      (dispatchResult (origin j f keys s) p lock f.gas fee) :=
  (h.step ⟨1774,[sel],[]⟩ fee).removeResult (sel:=sel) rfl rfl h.clean size lock f.gas fee

theorem removeLiquidity (h : Setup j f keys s)
    (tag : sig (Pure.input f) = IR.ServiceRoute.tag (endpoint false)) (size : 132 ≤ f.data.length) :
    Conforms (origin j f keys s)
      (redeemService (origin j f keys s) (entered j f 1774) (isLocked j f)) (run j f) := by
  have go : run j f = continueAt j f 1774 := h.choose false tag
  rw [go,dispatchResult_eq j f keys s]
  exact h.removeAt size (isLocked j f) (sig (Pure.input f)) (IR.GatedBucket.fee plan f)

end FormalEVM.Market.Liquidity
