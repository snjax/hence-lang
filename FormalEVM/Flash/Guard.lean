import FormalEVM.Flash.Dispatch
import FormalEVM.World.StraightStorage

namespace FormalEVM.Flash
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

def phaseWord (j : State) (f : Frame) := j.ledger.state.transient f.owner 0

def loaded (j : State) (f : Frame) : Process :=
  {env := {f with gas := f.gas-102}, cpu := ⟨2,[phaseWord j f],[]⟩, journal := j}

def before (j : State) (f : Frame) (m : Method) : Process :=
  next (loaded j f) (cost m) (body m) j

def beginBody (j : State) (f : Frame) (m : Method) : Process :=
  if m = .fees then before j f m
  else next (before j f m) 100 ⟨(body m).pc + 1,[],[]⟩ (writeTransient j f.owner 0 closed)

def entryCost (m : Method) := if m = .fees then 102 + cost m else 102 + cost m + 100

variable {j : State} {f : Frame} {m : Method} {g : Nat} {b : EVM.Frame}

private theorem through (installed : j.ledger.code f.codeAt = code)
    (path : EVM.Storage.Plain code (Pure.input f) (context j f) ⟨2,[phaseWord j f],[]⟩
        (project j f.owner) g b (project j f.owner)) :
    Straight (start j f) (102+g) (next (loaded j f) g b j) := by
  let q := next (start j f) 2 ⟨1,[0],[]⟩ j
  have a : Straight (start j f) 2 q :=
    .single (step_pure (by rw [show image (start j f) = code from installed]; rfl))
      (by decide) (by decide)
  have b : Straight q 100 (next q 100 ⟨2,[phaseWord j f],[]⟩ j) := by
    have h := step_tload (p := q) (k := 0) (stack := [])
      (by rw [opcode,show image q = code from installed]; rfl) rfl
    exact .single h (by decide) (by simp)
  have init : Straight (start j f) 102 (loaded j f) := by
    simpa only [next,q,loaded,start,Nat.sub_sub] using a.trans b
  apply init.trans
  apply Straight.unchanged
  rw [show image (loaded j f) = code from installed]
  exact path

private theorem writeOpcode (installed : j.ledger.code f.codeAt = code)
    (action : m ≠ .fees) :
    opcode (before j f m) = 0x5d ∧ (body m).stack = [0,closed] := by
  rw [opcode,show image (before j f m) = code from installed]
  cases m <;> first | contradiction | exact ⟨rfl,rfl⟩

/-- All admitted calls, including arbitrary trailing calldata, either run
    out of gas before the body or reach the exact first instruction with
    the original checkpoint. Both writable entries close the gate first. -/
theorem enter (installed : j.ledger.code f.codeAt = code)
    (ok : Allowed (phaseWord j f) f m) :
    Straight (start j f) (entryCost m) (beginBody j f m) := by
  have valid : Accepts (phaseWord j f) (Pure.input f) (context j f) m := ⟨ok.1,ok.2.1⟩
  have h : Straight (start j f) (102 + cost m) (before j f m) :=
    through installed (matched valid _)
  unfold entryCost beginBody
  split
  · exact h
  next action =>
    obtain ⟨op,st⟩ := writeOpcode installed action
    have store := step_tstore (p := before j f m) (k := 0) (v := closed) (stack := [])
      op st (ok.2.2.resolve_left action)
    cases m <;> exact h.trans (.single store (by decide) (by simp))

theorem lockedBeforeEffects (action : m ≠ .fees) :
    phaseWord (beginBody j f m).journal (beginBody j f m).env = closed := by
  simp [phaseWord,beginBody,action,next,writeTransient,before,loaded]

/-- A failed gate has no child observations, including in static context.
    REVERT preserves the exact remainder. OOG or static TSTORE burns it. -/
def Refused (j : State) (f : Frame) :=
  run j f = some ⟨j,.exception,0,[]⟩ ∨
  ∃ paid ≤ f.gas, run j f = some ⟨j,.reverted [],f.gas-paid,[]⟩

theorem rejected (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code)
    (no : ∀ m, ¬ Allowed (phaseWord j f) f m) : Refused j f := by
  by_cases matchable : ∃ m, Accepts (phaseWord j f) (Pure.input f) (context j f) m
  · obtain ⟨m,ok⟩ := matchable
    have noWrite : ¬(m = .fees ∨ f.readOnly = false) :=
      fun rw => no m ⟨ok.1,ok.2,rw⟩
    have action : m ≠ .fees := fun eq => noWrite (.inl eq)
    have ro : f.readOnly = true := by
      cases h : f.readOnly
      · exact (noWrite (.inr h)).elim
      · rfl
    have path : Straight (start j f) (102+cost m) (before j f m) :=
      through installed (matched ok _)
    left
    by_cases low : f.gas < 102+cost m
    · exact run_of_path native (.refl _) (path.low low j)
    obtain ⟨op,st⟩ := writeOpcode installed action
    have fault := step_tstore_static (p := before j f m) (k := 0) (v := closed)
      (stack := []) op st ro
    exact run_of_path native (path.path (Nat.le_of_not_gt low)) (halt fault j)
  · obtain ⟨paid,denied⟩ := missed (i := Pure.input f) (e := context j f)
      (lock := phaseWord j f) (fun m ok => matchable ⟨m,ok⟩) (project j f.owner)
    have path := through installed denied
    by_cases low : f.gas < 102+paid
    · exact .inl (run_of_path native (.refl _) (path.low low j))
    let p := next (loaded j f) paid ⟨75,[0,0],[]⟩ j
    have stop := halt_pure (p := p) (revert := true) (cost := 0) (data := [])
      (by rw [show image p = code from installed]; rfl) (Nat.zero_le _)
    have done := run_of_path native (path.path (Nat.le_of_not_gt low)) (halt stop j)
    refine .inr ⟨102+paid,Nat.le_of_not_gt low,?_⟩
    simpa only [close,Exit.success,p,next,loaded,Nat.sub_sub,Nat.sub_zero,
      Bool.false_eq_true,↓reduceIte] using done

/-- Every request during the hook is classified. Arbitrary calldata,
    sender, value, static flags and gas are quantified at the bytecode. -/
theorem duringFlash {a : Address} (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code) (loc : f.owner = Examples.Flash.lender)
    (active : phaseWord j f = a.val) (nz : a.val ≠ 0) (amount : Nat)
    (snapshot : Examples.Flash.Book) :
    Refused j f ∨
    (Decodes .repay (Pure.input f) ∧ f.sender = a ∧ f.readOnly = false ∧
     Phase.Permits (Examples.Flash.phase (Examples.Flash.principal a amount) snapshot)
       (query f .repay) "flash" ∧
     Straight (start j f) 284 (beginBody j f .repay) ∧
     phaseWord (beginBody j f .repay).journal f = closed) := by
  by_cases ok : ∃ m, Allowed (phaseWord j f) f m
  · obtain ⟨m,h⟩ := ok
    have valid := h
    rw [active] at valid
    have only : m = .repay := by
      have gate := valid.2.1
      cases m <;> first | rfl | exact (nz gate).elim
    subst m
    exact .inr ⟨h.1,Fin.ext valid.2.1.2,h.2.2.resolve_left (by decide),
      ((active_iff nz loc amount snapshot).mp valid).2,enter installed h,
      lockedBeforeEffects (j := j) (f := f) (m := .repay) (by decide)⟩
  · exact .inl (rejected native installed (fun m ok' => ok ⟨m,ok'⟩))

theorem noRead (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code) (active : phaseWord j f ≠ 0)
    (read : Decodes .fees (Pure.input f)) : Refused j f := by
  apply rejected native installed
  intro m h
  have eq := unique h.1 read
  subst m
  exact active h.2.1

theorem noDirectRepay (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code) (idle : phaseWord j f = 0)
    (repay : Decodes .repay (Pure.input f)) : Refused j f := by
  apply rejected native installed
  intro m h
  have eq := unique h.1 repay
  subst m
  exact h.2.1.1 idle

theorem denyAll (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code) (held : phaseWord j f = closed) : Refused j f :=
  rejected native installed (by rw [held]; exact sealed f)

/-- The active phase always rejects a fees read at exactly the same cost.
    This bound makes the caller's continuation after STATICCALL checkable. -/
theorem noReadFunded (native : precompile f.codeAt = false)
    (installed : j.ledger.code f.codeAt = code) (active : phaseWord j f ≠ 0)
    (read : Decodes .fees (Pure.input f)) (funded : 178 ≤ f.gas) :
    run j f = some ⟨j,.reverted [],f.gas-178,[]⟩ := by
  let i := Pure.input f
  let e := context j f
  let state := project j f.owner
  have a := Entry.phase i e state (phaseWord j f)
  have b := matchActive (phaseWord j f) i e state
  have diff : Flash.id .repay ≠ EVM.read 4 i.data := by
    have sig : Flash.id .fees = EVM.read 4 i.data := ((fees_iff _).mp read).2.2
    rw [←sig]; decide
  rw [ite_eq_right active] at a
  rw [ite_eq_right (fun yes => diff yes.1)] at b
  have path := through installed (EVM.Storage.join (EVM.Storage.join a b) (Entry.deny i e state))
  let p := next (loaded j f) 76 ⟨75,[0,0],[]⟩ j
  have stop := halt_pure (p := p) (revert := true) (cost := 0) (data := [])
    (by rw [show image p = code from installed]; rfl) (Nat.zero_le _)
  have result := run_of_path native (path.path funded) (halt stop j)
  simpa only [close,Exit.success,p,next,loaded,Nat.sub_sub,Nat.sub_zero,
    Bool.false_eq_true,↓reduceIte] using result

end FormalEVM.Flash
