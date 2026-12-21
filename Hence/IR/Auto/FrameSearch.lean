import Hence.World.CodeProbe

/-! Untrusted search for a local step, halt or completed direct child. Search
    skips entire subtrees, preserving them in the returned child outcome.
    Only the reached edge enters the proof. The tail is never inspected. -/
namespace Hence.IR.Auto.FrameSearch
open World World.Execution
attribute [local irreducible] step run

inductive Edge where
  | halted (before : Process) (exit : Exit) (gas : Nat)
  | localStep (before after : Process)
  | returned (before : Process) (ticket : Call) (child : Outcome)

def Edge.reached (root : Process) : Edge → Prop
  | .halted p ex gas => Coverage.Reached root p ∧ step p = .halt ex gas
  | .localStep p q => Coverage.Reached root p ∧ step p = .next q
  | .returned p t a => Coverage.Reached root p ∧ step p = .enter t ∧ run t.entry t.child = some a

variable {α : Type} {n : Nat} {p root : Process} {x : α} {select : Edge → Option α}

def find (select : Edge → Option α) : Nat → Process → Option α
  | 0,_ => none
  | n+1,p => match step p with
    | .next q => select (.localStep p q) <|> find select n q
    | .enter t =>
      if Calls.precompile t.child.codeAt then none
      else match drive t.entry n (start t.entry t.child) with
        | none => none
        | some a => select (.returned p t a) <|> find select n (resume t a)
    | .halt ex gas => select (.halted p ex gas)
    | .unsupported => none

theorem sound (path : Coverage.Reached root p) (found : find select n p = some x) :
    ∃ edge, edge.reached root ∧ select edge = some x := by
  induction n generalizing p with
  | zero => contradiction
  | succ n ih =>
    rw [find] at found
    cases move : step p <;> rw [move] at found
    case next q =>
      dsimp only at found
      cases matchStep : select (.localStep p q) <;> rw [matchStep] at found
      · exact ih (path.next move) found
      exact ⟨.localStep p q,⟨path,move⟩,matchStep.trans found⟩
    case enter t =>
      dsimp only at found
      split at found
      · contradiction
      next ordinary =>
        split at found
        · contradiction
        next a done =>
          have child := Coverage.Probe.completed (Bool.eq_false_iff.mpr ordinary) done
          cases matchCall : select (.returned p t a) <;> rw [matchCall] at found
          · exact ih (path.returned move child) found
          exact ⟨.returned p t a,⟨path,move,child⟩,matchCall.trans found⟩
    case halt ex gas => exact ⟨.halted p ex gas,⟨path,move⟩,found⟩
    case unsupported => contradiction

end Hence.IR.Auto.FrameSearch
