import FormalEVM.Flash.Replies

namespace FormalEVM.Flash.Outbound
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

variable (c : Outbound) (p : Process) (a : Outcome)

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
    V1.Abort (c.atCall p) ∨ beginCall (c.atCall p) = .entered (c.ticket p) := by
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
    let r := c.refused p
    have h := Site.inspect c.site (show image r = code from installed) (show r.cpu = ⟨c.site.pc+1,[0],c.memory⟩ from rfl)
      (by rw [c.length]; omega)
    rw [ite_eq_right (fun valid => valid.1 rfl)] at h
    rcases V1.aborted h with abort|post
    · exact .inl (abort.prev path)
    exact .inl ((revertEmpty (p := next r c.site.charge ⟨72,[],c.memory⟩ r.journal)
      installed rfl).prev (path.trans post))
  exact .inr (by rw [enter,ite_eq_right deep])

def value := EVM.read 32 (data a.exit)
def after := next (resume (c.ticket p) a) c.site.charge
  ⟨c.site.after,[],c.output (value a)⟩ (resume (c.ticket p) a).journal

theorem journal (ok : c.Accepted a.exit) :
    (c.after p a).journal = {a.pending with depth := p.journal.depth} := by
  change {a.finish (p.journal.touch c.target) with depth := p.journal.depth} = _
  rw [Attempt.finish,ite_eq_left ok.1]

theorem answer (installed : image (resume (c.ticket p) a) = code) :
    let q := resume (c.ticket p) a
    V1.Abort q ∨ c.Accepted a.exit ∧ Path q (c.after p a) := by
  let q := resume (c.ticket p) a
  have st := Site.inspect c.site installed
    (show q.cpu = ⟨c.site.pc+1,[if a.exit.success then 1 else 0],c.copy (data a.exit)⟩
      from rfl) (c.space _)
  rw [show (resume (c.ticket p) a).returnData = data a.exit from rfl] at st
  by_cases ok : c.Accepted a.exit
  · rw [ite_eq_left ((c.charge_iff _).mpr ok), c.copied ok.2.1] at st
    exact (V1.aborted st).imp_right (fun h => ⟨ok,h⟩)
  rw [ite_eq_right (fun valid => ok ((c.charge_iff _).mp valid))] at st
  rcases V1.aborted st with abort|path
  · exact .inl abort
  exact .inl ((revertEmpty (p := next q c.site.charge ⟨72,[],c.copy (data a.exit)⟩ q.journal)
    installed rfl).prev path)

theorem executed (installed : image p = code)
    (entered : beginCall (c.atCall p) = .entered (c.ticket p))
    (child : run (c.ticket p).entry (c.child p) = some a)
    (metered : a.gasLeft ≤ (c.child p).gas)
    (kept : a.exit.success = true → a.pending.ledger.code p.env.codeAt = code) :
    V1.Abort (c.atCall p) ∨ c.Accepted a.exit ∧ Path (c.atCall p) (c.after p a) := by
  have path := Path.enter entered child metered
  have imageAfter : image (resume (c.ticket p) a) = code := by
    change (a.finish (p.journal.touch c.target)).ledger.code p.env.codeAt = code
    rw [Attempt.finish]
    split
    next success => exact kept success
    next => exact installed
  rcases c.answer p a imageAfter with stop|⟨ok,tail⟩
  · exact .inl (stop.prev path)
  exact .inr ⟨ok,path.trans tail⟩

end FormalEVM.Flash.Outbound
