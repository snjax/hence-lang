import FormalEVM.DSL.Cell.Committed

namespace FormalEVM.DSL.Cell

/-- Evaluate just the subsequence of successful updates, in order. An
    undefined term or a result outside the wire range poisons the fold. -/
def accumulate (expr : Expr) (a : Option Nat) (y : Nat) : Option Nat := do
  let x ← a
  expr.output .uint {args := [x,y]}

variable {c : Contract} {slot v u : String} {g : Bool} {expr : Expr} {start s t : State}
  {sender y n : Nat} {out : Outcome} {static : Bool} {ys : List Nat}

theorem Shape.effect (shape : Shape c slot v u expr g) (input : y < 2^256)
    (step : c.admits u {args := [y],sender,read := s,static} [] out t)
    (ok : out.result = .success n) :
    expr.output .uint {args := [s (.scalar slot),y]} = some n ∧ t = put s slot n := by
  have ty : Ty.uint.fits y = true := decide_eq_true input
  obtain ⟨rfl,rfl⟩ := (update shape step.2.1 ty).mp step
  unfold after
  rw [ok]
  cases h : expr.output .uint {args := [s (.scalar slot),y]} with
  | none =>
    rcases failure h static g with eq|⟨_,_,_,eq⟩ <;> rw [eq] at ok <;> contradiction
  | some result =>
    rw [success h] at ok
    split at ok <;> cases ok
    exact ⟨rfl,rfl⟩

theorem Committed.fold (history : Committed c u start ys t)
    (shape : Shape c slot v u expr g) :
    ys.foldl (accumulate expr) (some (start (.scalar slot))) = some (t (.scalar slot)) := by
  induction history with
  | nil => rfl
  | write _ input step ok ih =>
    obtain ⟨eq,rfl⟩ := shape.effect input step ok
    rw [List.foldl_append,ih]
    simp [accumulate,eq,put]

theorem Committed.sum (history : Committed c u start ys t)
    (shape : Shape c slot v u (.add (.arg 0) (.arg 1)) g) :
    t (.scalar slot) = start (.scalar slot) + ys.sum := by
  induction history with
  | nil => simp
  | write _ input step ok ih =>
    obtain ⟨eq,rfl⟩ := shape.effect input step ok
    have meaning := (output_iff.mp eq).1
    simp [Expr.eval] at meaning
    simp [put,←meaning,ih,Nat.add_assoc]

end FormalEVM.DSL.Cell
