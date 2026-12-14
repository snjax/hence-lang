import FormalEVM.Flash.ClientCall
import FormalEVM.V1.CheckedCall

namespace FormalEVM.Flash.Client.Route
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

variable (c : Route) (p : Process)

private theorem call_step {q : Process} (op : opcode q = 0xf1 ∨ opcode q = 0xfa) :
    step q = match beginCall q with
      | .exception => .halt .exception 0
      | .refused r => .next r
      | .entered t => .enter t
      | .unsupported => .unsupported := by
  unfold opcode at op
  rcases op with h | h <;> (
    rw [step,EVM.Storage.step,EVM.step]
    dsimp only
    rw [h]
    change extra q = _
    rw [extra]
    dsimp only
    rw [h]
    rfl)

theorem startCall (installed : image p = code) :
    V1.Abort (c.atCall p) ∨
    (p.journal.depth+1 > 1024 ∧ Path (c.atCall p) (c.refused p)) ∨
    (p.journal.depth+1 ≤ 1024 ∧ beginCall (c.atCall p) = .entered (c.ticket p)) := by
  have st := call_step (q := c.atCall p) (by rw [c.tag p installed]; split <;> simp)
  have enter := c.begin p installed
  by_cases low : p.env.gas < c.fee p
  · rw [enter,ite_eq_left low] at st
    exact .inl (.exception (fun j => halt st j))
  rw [ite_eq_right low] at enter
  by_cases deep : p.journal.depth+1 > 1024
  · rw [ite_eq_left deep] at enter
    rw [enter] at st
    have path : Path (c.atCall p) (c.refused p) := by
      apply Path.one st
      change c.budget p - c.offer p + c.offer p < p.env.gas
      have fee : 0 < c.fee p := by unfold fee; split <;> decide
      unfold offer forwarded budget
      omega
    exact .inr (.inl ⟨deep,path⟩)
  exact .inr (.inr ⟨by omega,by rw [enter,ite_eq_right deep]⟩)

def after : Route → Nat | .probe => 52 | .principal _ => 81 | .premium _ => 110
def charge : Route → Nat | .probe => 13 | _ => 16
def proceed := next p c.charge ⟨c.after,[],c.memory⟩ p.journal

theorem branchStraight (installed : image p = code)
    (cpu : p.cpu = ⟨c.pc+1,[if c.pays then 1 else 0],c.memory⟩) :
    Straight p c.charge (c.proceed p) := by
  apply Straight.unchanged
  rw [cpu,installed]
  cases c
  · exact Block.probeAfter _ _ _ 0 _
  · exact Block.principalAfter _ _ _ 1 _
  · exact Block.feeAfter _ _ _ 1 _

theorem branch (installed : image p = code)
    (cpu : p.cpu = ⟨c.pc+1,[if c.pays then 1 else 0],c.memory⟩) :
    V1.Abort p ∨ Path p (c.proceed p) :=
  V1.aborted (c.branchStraight p installed cpu)

theorem revertEmpty {p : Process} {mem : Bytes} (installed : image p = code)
    (cpu : p.cpu = ⟨118,[],mem⟩) : V1.Abort p := by
  let q := next p 5 ⟨121,[0,0],mem⟩ p.journal
  have a : Straight p 5 q := Straight.unchanged (by
    rw [installed,cpu]; exact Block.deny _ _ _ _)
  rcases V1.aborted a with abort|path
  · exact abort
  have stop := halt_pure (p := q) (revert := true) (cost := 0) (data := []) (by
    rw [show image q = code from installed]
    change EVM.Action.halt 0 true (EVM.slice mem 0 0) = _
    simp [EVM.slice]) (Nat.zero_le _)
  exact ⟨.reverted [],q.env.gas,q.observations,.inr rfl,fun entry =>
    path entry _ (halt stop entry)⟩


theorem fail (pay : c.pays = true) (installed : image p = code)
    (cpu : p.cpu = ⟨c.pc+1,[0],c.memory⟩) : V1.Abort p := by
  let q := next p 16 ⟨118,[],c.memory⟩ p.journal
  have h : Straight p 16 q := Straight.unchanged (by
    rw [cpu,installed]
    cases c
    · contradiction
    · exact Block.principalAfter _ _ _ 0 _
    · exact Block.feeAfter _ _ _ 0 _)
  rcases V1.aborted h with stop|path
  · exact stop
  exact (revertEmpty (p := q) installed rfl).prev path

theorem resumed (a : Outcome) :
    (resume (c.ticket p) a).cpu = ⟨c.pc+1,[if a.exit.success then 1 else 0],c.memory⟩ := rfl

theorem stopped (a : Outcome) (no : a.exit.success = false) :
    (resume (c.ticket p) a).journal = p.journal.touch c.target := by
  change {a.finish (p.journal.touch c.target) with depth := p.journal.depth} = _
  rw [Attempt.finish,ite_eq_right (by simp [no])]
  rfl

theorem passed (a : Outcome) (yes : a.exit.success = true) :
    (resume (c.ticket p) a).journal = {a.pending with depth := p.journal.depth} := by
  change {a.finish (p.journal.touch c.target) with depth := p.journal.depth} = _
  rw [Attempt.finish,ite_eq_left yes]

end FormalEVM.Flash.Client.Route
