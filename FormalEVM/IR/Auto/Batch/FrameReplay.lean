import FormalEVM.World.ExecutionOps

/-! Preserve exact call boundaries while running the World machine. No
additional semantics for instructions or call effects. Erasing the tree
returns the original execution, including unsupported frames and reverts. -/
namespace FormalEVM.IR.Auto.Batch.FrameReplay
open World World.Execution

structure Writes where
  persistent : List Nat := []
  transient : List Nat := []

inductive Node where
  | frame (entry : State) (env : World.Frame) (outcome : Outcome)
      (children : List (Kind × Node)) (writes : Writes)

structure Run where
  result : Outcome
  children : List (Kind × Node)
  writes : Writes

/-- Only non-pure instructions can touch storage. The key comes from the
actual pre-instruction stack. A failed instruction never reaches .next. -/
private def track (p : Process) (w : Writes) : Writes :=
  match ((image p)[p.cpu.pc]?.getD 0).toNat, p.cpu.stack with
  | 0x55, k::_::_ => { w with persistent := k :: w.persistent }
  | 0x5d, k::_::_ => { w with transient := k :: w.transient }
  | _, _ => w

/-- Avoid a function update of every account on every arithmetic or stack
instruction. Otherwise a later storage read walks the full instruction
history, including all previous transactions. -/
def advanceFrame (p : Process) (w : Writes) : Action × Writes :=
  match EVM.step (image p) (Pure.input p.env) p.cpu with
  | .next cost b => (advance p cost 0 b p.journal,w)
  | .unsupported => (step p,track p w)
  | _ => (step p,w)

theorem advanceFrame_eq (p : Process) (w : Writes) : (advanceFrame p w).1 = step p := by
  unfold advanceFrame
  cases h : EVM.step (image p) (Pure.input p.env) p.cpu with
  | next => exact (step_pure h).symm
  | halt | exception | unsupported => rfl

def drive (entry : State) : Nat → Process → List (Kind × Node) → Writes → Option Run
  | 0, _, _, _ => none
  | fuel+1, p, cs, w =>
    let action := advanceFrame p w
    match action.1 with
    | .next q => drive entry fuel q cs action.2
    | .enter t =>
      if Calls.precompile t.child.codeAt then none else do
        let a ← drive t.entry fuel (start t.entry t.child) [] {}
        let node := Node.frame t.entry t.child a.result a.children a.writes
        drive entry fuel (resume t a.result) ((t.msg.kind,node) :: cs) w
    | .halt e left => some ⟨close entry p e left,cs.reverse,w⟩
    | .unsupported => none

def run (j : State) (f : World.Frame) : Option Run :=
  if Calls.precompile f.codeAt then none else drive j (f.gas+1) (start j f) [] {}

theorem drive_result (j : State) (n : Nat) (p : Process) (cs : List (Kind × Node)) (w : Writes) :
    (drive j n p cs w).map Run.result = World.Execution.drive j n p := by
  induction n generalizing j p cs w with
  | zero => rfl
  | succ fuel ih =>
    rw [drive]
    simp only [advanceFrame_eq, World.Execution.drive]
    cases step p with
    | next q => exact ih j q cs _
    | enter t =>
      by_cases h : Calls.precompile t.child.codeAt = true
      · simp [h]
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [← ih t.entry (start t.entry t.child) [] {}]
      cases drive t.entry fuel (start t.entry t.child) [] {} with
      | none => rfl
      | some a => exact ih j (resume t a.result) _ w
    | halt | unsupported => rfl

theorem run_result (j : State) (f : World.Frame) :
    (run j f).map Run.result = World.Execution.run j f := by
  unfold run World.Execution.run
  split
  · rfl
  · apply drive_result

end FormalEVM.IR.Auto.Batch.FrameReplay
