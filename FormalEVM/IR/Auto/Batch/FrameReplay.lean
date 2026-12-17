import FormalEVM.World.ExecutionOps

/-! Preserve exact call boundaries while running the World machine. No
additional semantics for instructions or call effects. Erasing the tree
returns the original execution, including unsupported frames and reverts. -/
namespace FormalEVM.IR.Auto.Batch.FrameReplay
open World World.Execution

inductive Node where
  | frame (entry : State) (env : World.Frame) (outcome : Outcome)
      (children : List (Kind × Node))

structure Run where
  result : Outcome
  children : List (Kind × Node)

/-- Avoid a function update of every account on every arithmetic or stack
instruction. Otherwise a later storage read walks the full instruction
history, including all previous transactions. -/
def advanceFrame (p : Process) : Action :=
  match EVM.step (image p) (Pure.input p.env) p.cpu with
  | .next cost b => advance p cost 0 b p.journal
  | _ => step p

theorem advanceFrame_eq (p : Process) : advanceFrame p = step p := by
  unfold advanceFrame
  cases h : EVM.step (image p) (Pure.input p.env) p.cpu with
  | next => exact (step_pure h).symm
  | halt | exception | unsupported => rfl

def drive (entry : State) : Nat → Process → List (Kind × Node) → Option Run
  | 0, _, _ => none
  | fuel+1, p, cs =>
    match advanceFrame p with
    | .next q => drive entry fuel q cs
    | .enter t =>
      if Calls.precompile t.child.codeAt then none else do
        let a ← drive t.entry fuel (start t.entry t.child) []
        let node := Node.frame t.entry t.child a.result a.children
        drive entry fuel (resume t a.result) ((t.msg.kind,node) :: cs)
    | .halt e left => some ⟨close entry p e left,cs.reverse⟩
    | .unsupported => none

def run (j : State) (f : World.Frame) : Option Run :=
  if Calls.precompile f.codeAt then none else drive j (f.gas+1) (start j f) []

theorem drive_result (j : State) (n : Nat) (p : Process) (cs : List (Kind × Node)) :
    (drive j n p cs).map Run.result = World.Execution.drive j n p := by
  induction n generalizing j p cs with
  | zero => rfl
  | succ fuel ih =>
    rw [drive, advanceFrame_eq, World.Execution.drive]
    cases step p with
    | next q => exact ih j q cs
    | enter t =>
      by_cases h : Calls.precompile t.child.codeAt = true
      · simp [h]
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [← ih t.entry (start t.entry t.child) []]
      cases drive t.entry fuel (start t.entry t.child) [] with
      | none => rfl
      | some a => exact ih j (resume t a.result) _
    | halt | unsupported => rfl

theorem run_result (j : State) (f : World.Frame) :
    (run j f).map Run.result = World.Execution.run j f := by
  unfold run World.Execution.run
  split
  · rfl
  · apply drive_result

end FormalEVM.IR.Auto.Batch.FrameReplay
