import FormalEVM.Market.Layout
import FormalEVM.Market.Direct.Plan
import FormalEVM.World.GateWrites
import FormalEVM.Market.QueryReturn

namespace FormalEVM.Market.Direct
open EVM World.Execution DSL.Exchange DSL.Exchange.Full.Trade

set_option maxRecDepth 48000
set_option maxHeartbeats 720000
attribute [local irreducible] arg Arm.trade

namespace Arm

def top (d : Snapshot) (k : Arm) : Nat := (k.stack d).headD 0
def rest (d : Snapshot) (k : Arm) := (k.stack d).tail
def query (d : Snapshot) (k : Arm) : Frame := ⟨Layout.query,k.top d::k.reserve::k.rest d,[]⟩

theorem stack_eq (d : Snapshot) (k : Arm) : k.stack d = k.top d::k.rest d := by
  have nz : k.stack d ≠ [] := by
    cases k <;> (try cases ‹Exact›) <;> simp only [stack] <;> exact List.cons_ne_nil _ _
  unfold top rest
  generalize k.stack d = xs at nz ⊢
  cases xs with
  | nil => contradiction
  | cons => rfl

theorem short (d : Snapshot) (k : Arm) : (k.rest d).length ≤ 1 := by
  cases k <;> (try cases ‹Exact›) <;> simp [rest,stack]

theorem valid (k : Arm) : k.reserve ∈ jumpdests code := by
  rw [destinations]
  cases k <;> (try cases ‹Exact›) <;> simp only [reserve] <;> decide

theorem locks (k : Arm) : Gate.Acquire code k.acquire := by
  cases k <;> (try cases ‹Exact›)
  all_goals simp only [acquire]
  all_goals constructor <;> decide +kernel

theorem toQuery (d : Snapshot) (k : Arm) :
    ReadPath code d ⟨k.acquire+4,k.stack d,[]⟩ 17 (k.query d) := by
  rw [stack_eq]
  have small := k.short d
  unfold query
  generalize k.top d = x
  generalize k.rest d = xs at small ⊢
  cases k <;> (try cases ‹Exact›)
  all_goals simp only [acquire,reserve]
  · walk push2 2240,swap,push2 Layout.query,jump
    exact .refl _
  · walk push2 2303,swap,push2 Layout.query,jump
    exact .refl _
  · walk push2 2447,swap,push2 Layout.query,jump
    exact .refl _
  · walk push2 2504,swap,push2 Layout.query,jump
    exact .refl _
  · walk push2 2240,swap,push2 Layout.query,jump
    exact .refl _

end Arm

variable {k : Arm} {d : Snapshot} {p : Process}

theorem lockReady (img : image p = code) (cpu : p.cpu = ⟨k.acquire,k.stack d,[]⟩) :
    Gate.Acquire (image p) p.cpu.pc ∧ p.cpu.stack.length ≤ 1022 := by
  rw [img,cpu]
  refine ⟨k.locks,?_⟩
  have len := k.short d
  change (k.stack d).length ≤ 1022
  rw [k.stack_eq d,List.length_cons]
  omega

def atQuery (d : Snapshot) (k : Arm) (p : Process) :=
  next (Gate.acquire p) 17 (k.query d) (Gate.acquire p).journal

theorem lock (img : image p = code) (cpu : p.cpu = ⟨k.acquire,k.stack d,[]⟩)
    (snap : snapshot p = d) (rw : p.env.readOnly = false) :
    Gate.Linear p 122 (atQuery d k p) := by
  obtain ⟨held,width⟩ := lockReady img cpu
  refine (held.path_rw width rw).trans (more:=17) ?_
  apply k.toQuery d (Gate.acquire p) img snap
  change {p.cpu with pc := p.cpu.pc+4} = _
  rw [cpu]

theorem queryCall {token : World.Address} (img : image p = code)
    (slot : (project p.journal p.env.owner).current 0 = token.val)
    (d : Snapshot) (k : Arm) (j : State) :
    let q := atQuery d k p
    eval j q = if q.env.gas < Query.fee q then some ⟨j,.exception,0,p.observations⟩
      else Query.invoke j q token (k.top d) k.reserve (k.rest d) := by
  have len := k.short d
  exact Query.checked (p:=atQuery d k p) img rfl rfl slot (show (k.rest d).length ≤ 1016 by omega) k.valid j

end FormalEVM.Market.Direct
