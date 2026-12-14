import FormalEVM.Market.Liquidity.Condition
import FormalEVM.Market.Liquidity.Entry
import FormalEVM.Exchange.Observation

namespace FormalEVM.Market.Liquidity
open World World.Execution
open FormalEVM.Token (arg)
open DSL.Exchange.Full.Liquidity (addActive removeActive)

set_option maxRecDepth 20000
set_option maxHeartbeats 450000

variable {p : Process} {s : DSL.State} {live : LP.Scope}
  {t : Checkpoint} {hit : EVM.Frame} {active : Bool} {sig : Nat}

def addReady (p : Process) (s : DSL.State) :=
  decide (100 ≤ (input p).data.length) &&
    addActive (Exchange.ambient p.journal p.env) s (arg (input p) 4) (arg (input p) 36)
      (arg (input p) 68)

def removeReady (p : Process) (s : DSL.State) :=
  decide (132 ≤ (input p).data.length) &&
    removeActive (Exchange.ambient p.journal p.env) s (arg (input p) 4) (arg (input p) 36)
      (arg (input p) 68) (arg (input p) 100)

private theorem shift {s : EVM.Storage.State}
    (h : Classified t s active hit) (g : Nat) :
    Classified (Checkpoint.shift g t) s active hit :=
  ⟨h.current,h.room,h.granted,h.denied⟩

theorem depositClass (rep : Exchange.Represents live (localState p) s) :
    Classified (deposit p) (localState p) (addReady p s) (depositHit (DSL.LP.supply s)) := by
  have h := addClass (a := Exchange.ambient p.journal p.env) (i := input p) rep rfl
  exact shift h _

theorem withdrawClass (rep : Exchange.Represents live (localState p) s) :
    Classified (withdraw p) (localState p) (removeReady p s) ⟨1817,[DSL.LP.supply s],[]⟩ := by
  unfold withdraw
  split
  next ok =>
    have h := removeClass (a := Exchange.ambient p.journal p.env) (i := input p) rep rfl ok
    exact shift h _
  next bad =>
    refine ⟨rfl,Nat.zero_le _,?_,fun _ => rfl⟩
    intro yes
    simp only [removeReady,Bool.and_eq_true,decide_eq_true_eq,removeActive] at yes
    exact (bad ⟨yes.1,yes.2.1⟩).elim

def marked (p : Process) (t : Checkpoint) := Gate.acquire (t.after p)

def admit (j : State) (p : Process) (t : Checkpoint) (active : Bool) : Option Outcome :=
  if active then
    if p.env.readOnly = true ∨ p.env.gas < t.gas + 105 then some ⟨j,.exception,0,p.observations⟩
    else eval j (marked p t)
  else Gate.rejected j p (t.gas+5)

theorem opening (img : image p = code) (pre : Prefix p t)
    (c : Classified t (localState p) active hit)
    (op : Gate.Acquire code hit.pc) (j : State) :
    eval j p = admit j p t active := by
  have width := Nat.le_trans c.room (show 1 ≤ 1022 by decide)
  unfold admit
  cases active
  · exact rejected img pre (c.denied rfl) width j
  · rw [ite_eq_left rfl]
    rw [← c.granted rfl] at op
    cases ro : p.env.readOnly
    · have path := checkedGuard img pre op width ro
      split
      next h => exact path.low (h.resolve_left (by decide)) j
      next h => exact path.paid (Nat.le_of_not_lt (fun low => h (.inr low))) j
    · rw [ite_eq_left (Or.inl rfl)]
      exact deniedStatic img pre op width ro j

theorem depositOpen (img : image p = code) (cpu : p.cpu = ⟨1501,[sig],[]⟩)
    (rep : Exchange.Represents live (localState p) s) (j : State) :
    eval j p = admit j p (deposit p) (addReady p s) := by
  apply opening img (depositEntry img cpu) (depositClass rep)
  unfold depositHit
  split <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem withdrawOpen (img : image p = code) (cpu : p.cpu = ⟨1774,[sig],[]⟩)
    (rep : Exchange.Represents live (localState p) s) (j : State) :
    eval j p = admit j p (withdraw p) (removeReady p s) :=
  opening img (withdrawEntry img cpu) (withdrawClass rep) ⟨rfl,rfl,rfl,rfl⟩ j

theorem marked_cpu (c : Classified t (localState p) active hit) (go : active = true) :
    (marked p t).cpu = {hit with pc := hit.pc + 4} := by
  change {t.cpu with pc := t.cpu.pc + 4} = _
  rw [c.granted go]

theorem marked_rep (c : Classified t (localState p) active hit) :
    (localState (marked p t)).current = (localState p).current := by
  change (project (patch p.journal p.env.owner t.ledger) p.env.owner).current = _
  rw [project_patch,c.current]

theorem marked_locked (p : Process) (t : Checkpoint) :
    Gate.locked (marked p t).journal p.env.owner :=
  Gate.acquired (t.after p)

end FormalEVM.Market.Liquidity
