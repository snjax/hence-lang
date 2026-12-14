import FormalEVM.Liquidity.ChangeChecks

namespace FormalEVM.Liquidity.Change
open World World.Execution World.Calls DSL.Examples.Liquidity

set_option maxRecDepth 16000

variable {s : DSL.State} {j : State} {f : Frame}

theorem prepared_ledger (d : Side) (j : State) (f : Frame) (s : DSL.State) :
    (prepared d j f s).journal.ledger = j.ledger := by
  have untouched := congrArg (fun t : State => t.ledger) (patch_project j f.owner)
  cases d <;> exact untouched

theorem prepared_env (d : Side) (j : State) (f : Frame) (s : DSL.State) :
    (prepared d j f s).env = {f with gas := f.gas - cost d j f} := rfl

theorem prepared_state (d : Side) (j : State) (f : Frame) (s : DSL.State) :
    project (prepared d j f s).journal f.owner = warmed d f (project j f.owner) :=
  project_patch _ _ _

theorem ready (d : Side) (installed : j.ledger.code f.codeAt = code)
    (rep : Represents (project j f.owner) s) (owner : f.owner.val = 256)
    (pre : Valid s) (cap : S s ≤ 10^36) (xBound : X s ≤ 10^24) (yBound : Y s ≤ 10^24)
    (good : Allowed d f s) :
    Straight (beginBody j f (methodOf d)) (bodyCost d f (project j f.owner)) (prepared d j f s) := by
  have decision := complete d installed rep owner pre cap xBound yBound
  rw [Complete,ite_eq_left good] at decision
  exact decision

theorem prepare (d : Side) (installed : j.ledger.code f.codeAt = code)
    (free : Free j f) (ok : Decodes (methodOf d) (Pure.input f))
    (rep : Represents (project j f.owner) s) (owner : f.owner.val = 256)
    (pre : Valid s) (cap : S s ≤ 10^36) (xBound : X s ≤ 10^24) (yBound : Y s ≤ 10^24)
    (good : Allowed d f s) :
    (cost d j f ≤ f.gas → Path (start j f) (prepared d j f s)) ∧
    (f.gas < cost d j f → eval j (start j f) = some ⟨j,.exception,0,[]⟩) := by
  have lead := enter installed free ok
  have tail := ready d installed rep owner pre cap xBound yBound good
  have gas : (beginBody j f (methodOf d)).env.gas = f.gas - entryCost (methodOf d) := rfl
  unfold cost
  by_cases low : f.gas < entryCost (methodOf d)
  · exact ⟨fun _ => by omega,fun _ => lead.2 low⟩
  have paid := lead.1 (Nat.le_of_not_gt low)
  exact ⟨fun _ => paid.trans (tail.path (by omega)),fun _ => paid j _ (tail.low (by omega) j)⟩

/-- Different checks can return early, before warming all three slots. -/
theorem rejected (d : Side) (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code)
    (free : Free j f) (ok : Decodes (methodOf d) (Pure.input f))
    (rep : Represents (project j f.owner) s) (owner : f.owner.val = 256)
    (pre : Valid s) (cap : S s ≤ 10^36) (xBound : X s ≤ 10^24) (yBound : Y s ≤ 10^24)
    (bad : ¬ Allowed d f s) :
    ∃ fee, run j f = if f.gas < fee then some ⟨j,.exception,0,[]⟩
      else some ⟨j,.reverted [],f.gas-fee,[]⟩ := by
  have decision := complete d installed rep owner pre cap xBound yBound
  rw [Complete,ite_eq_right bad] at decision
  exact rejectedOfTrace native installed free ok decision

theorem static (d : Side) (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code)
    (free : Free j f) (ok : Decodes (methodOf d) (Pure.input f))
    (rep : Represents (project j f.owner) s) (owner : f.owner.val = 256)
    (pre : Valid s) (cap : S s ≤ 10^36) (xBound : X s ≤ 10^24) (yBound : Y s ≤ 10^24)
    (good : Allowed d f s) (ro : f.readOnly = true) :
    run j f = some ⟨j,.exception,0,[]⟩ := by
  have lead := prepare d installed free ok rep owner pre cap xBound yBound good
  by_cases low : f.gas < cost d j f
  · rw [run,native]; exact lead.2 low
  let p := prepared d j f s
  have stop := step_tstore_static (p := p) (k := 0) (v := 1) (stack := p.cpu.stack.drop 2)
    (by rw [opcode,show image p = code from installed]; cases d <;> rfl)
    (by cases d <;> rfl) ro
  exact run_of_path native (lead.1 (Nat.le_of_not_gt low)) (halt stop j)

end FormalEVM.Liquidity.Change
