import Hence.World.LocalCreate
import Hence.World.ExecutionOps

/-! Compose storage and pure blocks with a CREATE site. The outer checkpoint,
    journal and observations can differ from their values at frame opening. -/
namespace Hence.World.Execution.LocalCreate
open Calls

variable [H : EVM.Hash]

private theorem ordinary {p : Process}
    (supported : EVM.Storage.step (image p) (Pure.input p.env)
      (context p.journal p.env) p.cpu (project p.journal p.env.owner) ≠ .unsupported) :
    step p = Execution.step p := by
  rw [step, ite_eq_right]
  intro op
  apply supported
  rw [EVM.Storage.step, EVM.step]
  dsimp only
  rw [op]
  rfl

variable {code : Bytes} {i : EVM.Input} {e : EVM.Storage.Env} {a b : EVM.Frame}
  {s t : EVM.Storage.State} {cost need fuel last : Nat} {rev : Bool} {data : Bytes}

/-- The guard may exceed the price paid by the prefix, e.g. a warm SSTORE.
    Successful continuation uses the updated access list, slots, logs and
    refund counter. Exhaustion restores the frame checkpoint. -/
theorem drive_storage (path : EVM.Storage.Path code i e a s cost need b t)
    (entry : State) (p : Process) (img : image p = code) (input : Pure.input p.env = i)
    (ctx : context p.journal p.env = e) (cpu : p.cpu = a)
    (st : project p.journal p.env.owner = s) (room : p.env.gas < fuel)
    {result : Option Outcome}
    (tail : need ≤ p.env.gas → ∀ n, p.env.gas - cost < n →
      drive entry n (applyStorage p cost b t) = result) :
    drive entry fuel p =
      if p.env.gas < need then some ⟨entry, .exception, 0, p.observations⟩ else result := by
  induction path generalizing p fuel with
  | refl =>
    simpa [applyStorage, ← cpu, ← st] using tail (Nat.zero_le _) fuel room
  | @cons a b c s t u g guard paid required h bounds _ ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      have act : EVM.Storage.step (image p) (Pure.input p.env)
          (context p.journal p.env) p.cpu (project p.journal p.env.owner) =
          .next g guard b t := by rw [img, input, ctx, cpu, st, h]
      rw [drive, ordinary (p := p) (by rw [act]; simp), step_local rfl act, advance]
      by_cases low : p.env.gas < g ∨ p.env.gas < guard ∨ b.stack.length > 1024
      · rw [ite_eq_left low, ite_eq_left (by omega)]
        rfl
      · rw [ite_eq_right low]
        let q := applyStorage p g b t
        change drive entry n q = _
        have cont : required ≤ q.env.gas → ∀ m, q.env.gas - paid < m →
            drive entry m (applyStorage q paid c u) = result := by
          intro enough m room'
          rw [show applyStorage q paid c u = _ from applyStorage_join p g paid b c t u]
          change required ≤ p.env.gas - g at enough
          change p.env.gas - g - paid < m at room'
          exact tail (by omega) m (by omega)
        rw [ih q img input ctx rfl (project_patch _ _ _) (by change p.env.gas - g < n; omega) cont]
        simp only [q, applyStorage]
        split <;> split <;> first | rfl | omega

private theorem resumeStep {act : EVM.Storage.Action} (h : EVM.Storage.step code i e b t = act)
    (p : Process) (cost : Nat) (img : image p = code) (input : Pure.input p.env = i)
    (ctx : context p.journal p.env = e) :
    let q := applyStorage p cost b t
    EVM.Storage.step (image q) (Pure.input q.env)
      (context q.journal q.env) q.cpu (project q.journal q.env.owner) = act := by
  change EVM.Storage.step (image p) (Pure.input p.env) (context p.journal p.env) b
    (project (patch p.journal p.env.owner t) p.env.owner) = act
  rw [img, input, ctx, project_patch, h]

/-- A real exception (e.g. static SSTORE) at the cut point rolls back even
    when the preceding path is fully funded. Unsupported steps cannot qualify. -/
theorem drive_exception (path : EVM.Storage.Path code i e a s cost need b t)
    (stop : EVM.Storage.step code i e b t = .exception)
    (entry : State) (p : Process) (img : image p = code) (input : Pure.input p.env = i)
    (ctx : context p.journal p.env = e) (cpu : p.cpu = a)
    (st : project p.journal p.env.owner = s) (room : p.env.gas < fuel) :
    drive entry fuel p = some ⟨entry, .exception, 0, p.observations⟩ := by
  refine (drive_storage path entry p img input ctx cpu st room ?_).trans (ite_self _)
  rintro _ (_|n) hn
  · omega
  let q := applyStorage p cost b t
  have act := resumeStep stop p cost img input ctx
  rw [drive, ordinary (p := q) (by rw [act]; simp), Execution.step, act]
  rfl

/-- Includes RETURN and REVERT with memory expansion charged at the halt. -/
theorem drive_terminal (path : EVM.Storage.Path code i e a s cost need b t)
    (stop : EVM.Storage.step code i e b t = .halt last rev data)
    (entry : State) (p : Process) (img : image p = code) (input : Pure.input p.env = i)
    (ctx : context p.journal p.env = e) (cpu : p.cpu = a)
    (st : project p.journal p.env.owner = s) (room : p.env.gas < fuel) :
    drive entry fuel p = some (if p.env.gas < max need (cost + last) then
      ⟨entry, .exception, 0, p.observations⟩ else
      ⟨if rev then entry else patch p.journal p.env.owner t,
       if rev then .reverted data else .returned data, p.env.gas - (cost + last), p.observations⟩) := by
  refine (drive_storage path entry p img input ctx cpu st room (result := some
      (if p.env.gas - cost < last then ⟨entry, .exception, 0, p.observations⟩ else
       ⟨if rev then entry else patch p.journal p.env.owner t,
        if rev then .reverted data else .returned data, p.env.gas - (cost + last), p.observations⟩))
      ?_).trans ?_
  · rintro _ (_|n) hn
    · omega
    let q := applyStorage p cost b t
    have act := resumeStep stop p cost img input ctx
    rw [drive, ordinary (p := q) (by rw [act]; simp), Execution.step, act]
    cases rev <;> by_cases low : p.env.gas - cost < last <;>
      simp [q, applyStorage, low, close, Exit.success, ← Nat.sub_sub]
  · have := path.cost_le_need
    by_cases low : p.env.gas < need
    · rw [ite_eq_left low, ite_eq_left (by omega)]
    · rw [ite_eq_right low]
      by_cases short : p.env.gas - cost < last
      · rw [ite_eq_left short, ite_eq_left (by omega)]
      · rw [ite_eq_right short, ite_eq_right (by omega : ¬ p.env.gas < max need (cost + last))]

variable {j : State} {f : Frame}

theorem run_storage (path : EVM.Storage.Path code (Pure.input f) (context j f) {}
      (project j f.owner) cost need b t)
    (img : j.ledger.code f.codeAt = code) (native : precompile f.codeAt = false)
    {result : Option Outcome}
    (tail : need ≤ f.gas → ∀ n, f.gas - cost < n →
      drive j n (applyStorage (start j f) cost b t) = result) :
    run j f = if f.gas < need then some ⟨j, .exception, 0, []⟩ else result := by
  rw [run, native]
  exact drive_storage path j (start j f) img rfl rfl rfl rfl (Nat.lt_succ_self _) tail

theorem run_exception (path : EVM.Storage.Path code (Pure.input f) (context j f) {}
      (project j f.owner) cost need b t)
    (stop : EVM.Storage.step code (Pure.input f) (context j f) b t = .exception)
    (img : j.ledger.code f.codeAt = code) (native : precompile f.codeAt = false) :
    run j f = some ⟨j, .exception, 0, []⟩ := by
  rw [run, native]
  exact drive_exception path stop j (start j f) img rfl rfl rfl rfl (Nat.lt_succ_self _)

theorem run_terminal (path : EVM.Storage.Path code (Pure.input f) (context j f) {}
      (project j f.owner) cost need b t)
    (stop : EVM.Storage.step code (Pure.input f) (context j f) b t = .halt last rev data)
    (img : j.ledger.code f.codeAt = code) (native : precompile f.codeAt = false) :
    run j f = some (if f.gas < max need (cost + last) then ⟨j, .exception, 0, []⟩ else
      ⟨if rev then j else patch j f.owner t,
       if rev then .reverted data else .returned data, f.gas - (cost + last), []⟩) := by
  rw [run, native]
  exact drive_terminal path stop j (start j f) img rfl rfl rfl rfl (Nat.lt_succ_self _)

theorem run_return (path : EVM.Storage.Path code (Pure.input f) (context j f) {}
      (project j f.owner) cost need b t)
    (stop : EVM.step code (Pure.input f) b = .halt 0 false data)
    (img : j.ledger.code f.codeAt = code) (native : precompile f.codeAt = false) :
    run j f = some (if f.gas < need then ⟨j, .exception, 0, []⟩ else
      ⟨patch j f.owner t, .returned data, f.gas - cost, []⟩) := by
  simpa only [Nat.add_zero, Nat.max_eq_left path.cost_le_need, Bool.false_eq_true, ↓reduceIte]
    using run_terminal path (EVM.Storage.step_halt stop) img native

end Hence.World.Execution.LocalCreate
