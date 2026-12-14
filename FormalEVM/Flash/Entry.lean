import FormalEVM.Flash.Implements

namespace FormalEVM.Flash
open World World.Execution World.Calls

variable {creation runtime borrowerInit borrowerCode : EVM.Bytes}
  {j : State} {f : Frame} {r : Outcome}
  (cert : Implements creation runtime borrowerInit borrowerCode)

theorem Refused.rollback (h : Refused j f) : RolledBack j f := by
  rcases h with fail|⟨_,_,fail⟩ <;> exact ⟨_,fail,rfl,rfl⟩

theorem RolledBack.failed (h : RolledBack j f) (ran : run j f = some r) :
    r.pending = j ∧ r.exit.success = false := by
  obtain ⟨out,actual,rolled⟩ := h
  obtain rfl := Option.some.inj (ran.symm.trans actual)
  exact rolled

def Active (j : State) (f : Frame) :=
  f.readOnly = false ∧ j.ledger.state.transient 256 0 = 20

/-- Exhaustive classification, including arbitrary calldata, static frames
    and unauthorized callers. No token premises are used for rejected entries. -/
inductive Entry (j : State) (f : Frame) : Prop
  | blocked (no : ¬ Client.Authorized f) (denied : Refused j f)
  | inactive (auth : Client.Authorized f) (closed : ¬ Active j f) (failure : RolledBack j f)
  | callback (auth : Client.Authorized f) (phase : Active j f)
      (checked : ∀ {k : Token.Scope} {s : DSL.State}, Loan.Asset k s j → Client.Layout k →
        HookSpec k s j f (arg (Pure.input f) 4) (arg (Pure.input f) 36))

include cert

theorem Implements.borrowerEntry (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = borrowerCode)
    (lender : j.ledger.code 256 = runtime) (owner : f.owner = 20) : Entry j f := by
  by_cases auth : Client.Authorized f
  · by_cases phase : Active j f
    · exact .callback auth phase fun asset keys =>
        cert.hook native installed lender owner phase.1 phase.2 asset keys auth
    exact .inactive auth phase (cert.inactive native installed lender owner phase)
  exact .blocked auth (cert.blocked native installed auth)

theorem Implements.borrowerSuccess (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = borrowerCode)
    (lender : j.ledger.code 256 = runtime) (owner : f.owner = 20)
    (ran : run j f = some r) (ok : r.exit.success = true) : Client.Authorized f ∧ Active j f := by
  have reject (h : RolledBack j f) : False :=
    Bool.false_ne_true ((h.failed ran).2.symm.trans ok)
  cases cert.borrowerEntry native installed lender owner with
  | blocked _ no => exact (reject no.rollback).elim
  | inactive _ _ no => exact (reject no).elim
  | callback auth phase _ => exact ⟨auth,phase⟩

theorem Implements.lenderSuccess (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = runtime)
    (ran : run j f = some r) (ok : r.exit.success = true) :
    ∃ m, Allowed (phaseWord j f) f m ∧ ∀ n, Allowed (phaseWord j f) f n → n = m := by
  by_cases valid : ∃ m, Allowed (phaseWord j f) f m
  · obtain ⟨m,admitted⟩ := valid
    exact ⟨m,admitted,fun _ other => cert.unique other.1 admitted.1⟩
  have no := cert.denied native installed (fun m h => valid ⟨m,h⟩)
  exact (Bool.false_ne_true ((no.rollback.failed ran).2.symm.trans ok)).elim

end FormalEVM.Flash
