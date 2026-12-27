import Lean

/-! Progress of the prover, for people who look for the cost of a path. -/
namespace Hence.Core.Verify
open Lean Meta

register_option hence.core.progress : String := {
  defValue := ""
  descr := "a file that names the path being proved. Lean shows messages only when a command ends"
}

register_option hence.core.steps : Bool := {
  defValue := false
  descr := "for debugging: the kernel checks every arithmetic step on its own, and slow ones go to the progress file"
}

/-- Off in runs that study where the effort goes: there a path without a proof would only cost three times as much. -/
register_option hence.core.patient : Bool := {
  defValue := true
  descr := "a path or a round that ran out of its effort gets three times as much in a last attempt"
}

/-- Set by the prover itself, for one more attempt at a path that has ended at its budget twice. -/
register_option hence.core.names : Bool := {
  defValue := false
  descr := "a word whose value is a choice keeps its name in all facts, instead of the choice being written out"
}

/-- Set by the prover itself, for one more attempt at a path on which an earlier one met a cap. The better bound sends the
search another way, so a path that needs no such bound can cost twenty times as much with it. -/
register_option hence.core.caps : Bool := {
  defValue := false
  descr := "the arm of a cap `if K < x then K else x` is bounded by the cap"
}

/-- Set by the prover itself, for the last attempt at a condition that nothing else has decided. -/
register_option hence.core.quotients : Bool := {
  defValue := false
  descr := "a word whose value is a quotient by an unknown number keeps its name in all facts"
}

register_option hence.core.questions : Nat := {
  defValue := 0
  descr := "a path stays open after so many hard questions, answered or not, 0 for no limit"
}

/-- What was set back, by thread. -/
initialize forgotten : IO.Ref (List (UInt64 × Nat)) ← IO.mkRef []

/-- Sets the count of heartbeats back to `spent`: the work since then is not taken from the budget. -/
def setBack (spent : Nat) : BaseIO Unit := do
  let (id,now) := (← IO.getTID,← IO.getNumHeartbeats)
  forgotten.modify fun xs => (id,(xs.lookup id).getD 0 + (now-spent)) :: xs.filter (·.1 != id)
  IO.setNumHeartbeats spent

/-- All heartbeats of this thread, those that were set back as well. -/
def work : BaseIO Nat := return (← IO.getNumHeartbeats) + ((← forgotten.get).lookup (← IO.getTID)).getD 0

/-- A report on the side: it has no limit, and its work is not taken from the budget. -/
def aside {α : Type} (x : MetaM α) : MetaM α := do
  let spent ← IO.getNumHeartbeats
  try withTheReader Core.Context ({· with maxHeartbeats := 0}) x finally IO.setNumHeartbeats spent

/-- Whether words keep their names while their values are choices. To ask costs a path nothing. -/
def naming : MetaM Bool := aside (return hence.core.names.get (← getOptions))

/-- The same for words whose values are quotients by an unknown number. -/
def sharing : MetaM Bool := aside (return hence.core.quotients.get (← getOptions))

/-- Progress of a long run. -/
def say (line : MessageData) : MetaM Unit := do
  let file := hence.core.progress.get (← getOptions)
  unless file.isEmpty do aside do (← IO.FS.Handle.mk file .append).putStrLn (← (← addMessageContextFull line).toString)

/-- Reports the time and the heartbeats, in thousands, of a stage that takes long. -/
def stageOf {m : Type → Type} {α : Type} [Monad m] [MonadLiftT MetaM m] [MonadFinally m] (name : MetaM MessageData) (x : m α) :
    m α := do
  let (on,ms,beats) ← (show MetaM _ from do
    return (hence.core.steps.get (← getOptions),← IO.monoMsNow,← work))
  unless on do return ← x
  try x finally
    (show MetaM Unit from do
      let ms := (← IO.monoMsNow) - ms
      let now ← work
      if ms ≥ 50 then aside do say m!"  stage {← name}: {ms} ms, {if beats ≤ now then (now-beats)/1000 else 0} beats")

def stage {m : Type → Type} {α : Type} [Monad m] [MonadLiftT MetaM m] [MonadFinally m] (name : String) (x : m α) : m α :=
  stageOf (pure name) x

/-- A proposition on one line. -/
def brief (p : Expr) : MetaM MessageData := do
  let words := (toString (← ppExpr p)).split fun c => c == '\n' || c == ' '
  let line := " ".intercalate (words.toList.map (·.toString) |>.filter (· != ""))
  let line := (line.replace (toString (2^256)) "M").replace (toString (2^256-1)) "(M-1)"
  return m!"{(line.take 300).toString}"

end Hence.Core.Verify
