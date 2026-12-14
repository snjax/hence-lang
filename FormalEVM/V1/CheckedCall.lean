import FormalEVM.V1.Response
import FormalEVM.V1.Revert

namespace FormalEVM.V1
open World World.Execution World.Calls
set_option maxRecDepth 12000

/-- The original checkpoint is restored even if the first transfer committed.
    Consumed gas and the ordered call observations are not rolled back. -/
def Abort (p : Process) : Prop :=
  ∃ e left seen, ((e = Exit.exception ∧ left = 0) ∨ e = .reverted []) ∧
    ∀ entry, eval entry p = some ⟨entry,e,left,seen⟩

theorem Abort.prev {p q : Process} (h : Abort q) (path : Path p q) : Abort p := by
  obtain ⟨e,g,obs,reason,exec⟩ := h
  exact ⟨e,g,obs,reason,fun j => path j _ (exec j)⟩

theorem Abort.exception {p : Process}
    (rule : ∀ entry, eval entry p = some ⟨entry,.exception,0,p.observations⟩) : Abort p :=
  ⟨_,_,_,.inl ⟨rfl,rfl⟩,rule⟩

theorem aborted {p : Process} {q : Process} {cost : Nat} (seg : Straight p cost q) :
    Abort p ∨ Path p q := by
  by_cases low : p.env.gas < cost
  · exact .inl (.exception (seg.low low))
  · exact .inr (seg.path (Nat.le_of_not_gt low))

private theorem rejectTail {p : Process} (installed : image p = code)
    (pc : p.cpu.pc = 58) (bound : p.cpu.stack.length ≤ 6) : Abort p := by
  have done := revertEmpty installed
    (show p.cpu = ⟨58,p.cpu.stack,p.cpu.memory⟩ by rw [←pc]) (by omega)
  by_cases low : p.env.gas < 5
  · exact .exception (fun entry => by rw [done,ite_eq_left low])
  · exact ⟨.reverted [],p.env.gas-5,p.observations,.inr rfl,
      fun entry => by rw [done,ite_eq_right low]⟩

namespace Site
variable {c : Site} {p : Process} {keys : Token.Scope} {s : DSL.State} {a : Outcome}

/-- Either every enclosing checkpoint is restored or the caller reaches
    the instruction after the ABI check with a verified token transition. -/
theorem checkedCall (pos : Position c.pc) (bound : c.rest.length ≤ 6)
    (installed : image p = code) (cert : c.Enabled keys s p) :
    Abort (c.atCall p) ∨ ∃ a, c.Result keys s p a ∧ a.exit.success = true ∧
      Path (c.atCall p) (c.ok (resume (c.ticket p) a)) := by
  have tag : opcode (c.atCall p) = 0xf1 := by
    change ((image p)[c.pc]?.getD 0).toNat = 0xf1
    rw [installed]; exact pos.callOp
  by_cases low : p.env.gas < c.fee p
  · exact .inl (.exception (unaffordable tag low))
  have paid := Nat.le_of_not_gt low
  by_cases deep : p.journal.depth+1 > 1024
  · refine .inl (Abort.prev ?_ (too_deep tag paid deep))
    rcases aborted (checkRefused installed pos bound) with fail|path
    · exact fail
    · exact Abort.prev (rejectTail (p := c.fail (c.refused p)) installed rfl bound) path
  obtain ⟨a,result,path⟩ := executed tag paid (by omega) cert
  rcases aborted (result.checked installed pos bound) with failed|tail
  · exact .inl (failed.prev path)
  · split at tail
    next yes => exact .inr ⟨a,result,yes,path.trans tail⟩
    next no =>
      have last := rejectTail (p := c.fail (resume (c.ticket p) a))
        (result.image_kept.trans installed) rfl bound
      exact .inl (last.prev (path.trans tail))

def after (c : Site) (p : Process) (a : Outcome) := c.ok (resume (c.ticket p) a)

theorem Result.noninterference (result : c.Result keys s p a) (yes : a.exit.success = true) :
    let q := c.after p a
    q.journal.ledger.code = p.journal.ledger.code ∧
    q.journal.ledger.state.transient = p.journal.ledger.state.transient ∧
    q.journal.ledger.state.original = p.journal.ledger.state.original ∧
    q.journal.depth = p.journal.depth ∧
    ∀ other, other ≠ c.target →
      q.journal.ledger.state.current other = p.journal.ledger.state.current other ∧
      q.journal.warmSlot other = p.journal.warmSlot other := by
  obtain ⟨codeEq,lockEq,origEq,_,other⟩ := result.unchanged
  have state : (c.after p a).journal = {a.pending with depth := p.journal.depth} := by
    change {a.finish (p.journal.touch c.target) with depth := p.journal.depth} = _
    rw [Attempt.finish,ite_eq_left yes]
  dsimp only
  rw [state]
  exact ⟨codeEq,lockEq,origEq,rfl,other⟩

end Site
end FormalEVM.V1
