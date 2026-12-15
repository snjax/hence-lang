import FormalEVM.World.ExecutionHistory
import FormalEVM.World.Metered

/-! Rollback of any completed runtime frame. Unsupported execution (`none`)
    and a refused call that never entered a child are not frame exits. -/
namespace FormalEVM.IR.Auto.Rollback
open World World.Calls World.Execution

/-- Equality of the whole journal includes persistent and transient storage,
    balances, code, nonce, logs, refund, depth and both warm sets. Trace,
    return data and unused gas are outside the journal. -/
structure Restored (j : State) (gas : Nat) (o : Outcome) : Prop where
  pending : o.pending = j
  metered : o.gasLeft ≤ gas
  reason : o.exit = .reverted (data o.exit) ∨
    o.exit = .exception ∧ o.gasLeft = 0 ∧ data o.exit = []

variable {j : State} {f : Frame} {p : Process} {o : Outcome}

/-- Only an explicit REVERT can carry data or unused gas out of a failed frame. -/
private def Classified : Action → Prop
  | .halt .exception n => n = 0
  | .halt .refused _ => False
  | _ => True

private theorem classified (p : Process) : Classified (step p) := by
  have move (cost guard cpu s) : Classified (advance p cost guard cpu s) := by
    unfold advance
    split <;> first | rfl | trivial
  unfold step
  split
  · apply move
  · split
    · rfl
    split <;> trivial
  · rfl
  unfold extra
  dsimp only
  split <;> repeat' first | apply move | trivial | rfl | unfold copy; dsimp only | split

private theorem terminal {fuel : Nat} (ran : drive j fuel p = some o) :
    ∃ q e left, step q = .halt e left ∧ o = close j q e left := by
  induction fuel generalizing p with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at ran
    cases act : step p <;> rw [act] at ran <;> dsimp only at ran
    case unsupported => contradiction
    case next => exact ih ran
    case halt e left => exact ⟨p,e,left,act,(Option.some.inj ran).symm⟩
    case enter t =>
      split at ran
      · contradiction
      obtain ⟨a,_,tail⟩ := Option.bind_eq_some_iff.mp ran
      exact ih (p := resume t a) tail

/-- Also applies to a suffix evaluated from a changed journal, with the
    original checkpoint `j`, and to arbitrary child recursion budgets. -/
theorem ofDrive {fuel : Nat} (ran : drive j fuel p = some o) (failed : o.exit.success = false) :
    Restored j p.env.gas o := by
  obtain ⟨q,e,left,stop,rfl⟩ := terminal ran
  change e.success = false at failed
  refine ⟨by simp [close,failed],drive_metered ran,?_⟩
  have ok := classified q
  rw [stop] at ok
  cases e <;> first | contradiction | exact .inl rfl | exact .inr ⟨rfl,ok,rfl⟩

theorem ofRun (ran : run j f = some o) (failed : o.exit.success = false) :
    Restored j f.gas o := by
  unfold run at ran
  split at ran
  · contradiction
  exact ofDrive ran failed

def OnFailure (j : State) (f : Frame) (o : Outcome) : Prop :=
  o.exit.success = false → Restored j f.gas o

/-- A single generator obligation for the root and every entered descendant,
    including those whose parents handle the failure and continue. -/
theorem tree (ran : run j f = some o) :
    OnFailure j f o ∧ Watched OnFailure j (start j f) o := by
  have each : ∀ {s : State} {g a}, s.ledger.code = j.ledger.code →
      Executed s g a → OnFailure s g a := by
    intro s g a _ child failed
    obtain ⟨_,body⟩ := child.ran
    exact ofDrive body failed
  exact ⟨ofRun ran,(watchRun each rfl ran).2.1⟩

/-- The parent rolls back the provisional value transfer too. Its own
    access to the target stays warm, and its trace records the failed call. -/
theorem afterChild {t : Call} (hit : Entered p t) (failed : o.exit.success = false) :
    (resume t o).journal = p.journal.touch t.msg.target ∧
    (resume t o).env.gas = t.suspended.env.gas + o.gasLeft ∧
    (resume t o).cpu.stack = 0 :: t.suspended.cpu.stack ∧
    (resume t o).returnData = data o.exit ∧
    (resume t o).cpu.memory = EVM.put t.suspended.cpu.memory t.msg.outOffset
      ((data o.exit).take t.msg.outSize) ∧
    (resume t o).observations = p.observations ++
      (⟨t.msg.kind,t.child,o.exit,o.gasLeft⟩ :: o.observed) := by
  simp [resume,finishCall,Attempt.finish,failed,hit.touch,hit.history]

end FormalEVM.IR.Auto.Rollback
