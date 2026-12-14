import FormalEVM.DSL.Account.Committed

namespace FormalEVM.DSL.Account

variable {c d : Contract} {slot v u : String} {e : Expr} {g h : Bool}
  {sender who y n : Nat} {s t start : State} {out : Outcome} {static : Bool}
  {ys zs : List (Nat × Nat)}

private theorem unguarded (x y : Nat) (e : Expr) (g h : Bool) :
    Cell.outcome x y false e g = Cell.outcome x y false e h := by
  unfold Cell.outcome
  cases e.eval {args := [x,y]} with
  | none => rfl
  | some n =>
    by_cases fits : n < 2^256
    · simp [fits,Nat.not_le_of_lt fits]
    · cases g <;> cases h <;> simp [fits,Nat.le_of_not_lt fits]

/-- Moving a range check changes neither the return value nor the error of
    a non-static update. Static overflow can have a different exit. -/
theorem Shape.writable (old : Shape c slot v u e g) (fresh : Shape d slot v u e h)
    (addr : Ty.address.fits sender = true) :
    c.admits u {args := [y],sender,read := s,static := false} [] out t ↔
    d.admits u {args := [y],sender,read := s,static := false} [] out t := by
  cases fit : Ty.uint.fits y with
  | false => rw [update_bad_argument old addr fit,update_bad_argument fresh addr fit]
  | true =>
    rw [update old addr fit,update fresh addr fit]
    simp only [after,unguarded (s (.field slot sender)) y e g h]

theorem Shape.read_iff (old : Shape c slot v u e g) (fresh : Shape d slot v u e h)
    (addr : Ty.address.fits sender = true) :
    c.admits v {args := [who],sender,read := s,static} [] out t ↔
    d.admits v {args := [who],sender,read := s,static} [] out t := by
  cases hw : Ty.address.fits who with
  | false => rw [read_bad_address old addr hw,read_bad_address fresh addr hw]
  | true =>
    cases fit : Ty.uint.fits (s (.field slot who)) with
    | false => rw [read_unfit old addr hw fit,read_unfit fresh addr hw fit]
    | true => rw [read old addr hw fit,read fresh addr hw fit]

/-- The very same call, outcome and next state are admitted in both
    versions. Any successful call is necessarily non-static. -/
theorem Shape.transferWrite (old : Shape c slot v u e g) (fresh : Shape d slot v u e h)
    (step : c.admits u {args := [y],sender,read := s,static} [] out t)
    (success : out.result = .success n) :
    d.admits u {args := [y],sender,read := s,static} [] out t := by
  cases static
  · exact (old.writable fresh step.2.1).mp step
  · obtain ⟨_,eq,wire,value,_⟩ := old.effect step success
    cases eq
    rw [((update old step.2.1 (decide_eq_true wire)).mp step).1,Cell.success value] at success
    cases success

theorem Committed.transport (history : Committed c u start ys t)
    (old : Shape c slot v u e g) (fresh : Shape d slot v u e h) :
    Committed d u start ys t := by
  induction history with
  | nil => exact .nil
  | write _ input step ok ih => exact ih.write input (old.transferWrite fresh step ok) ok

theorem Committed.append (first : Committed c u start ys s) (rest : Committed c u s zs t) :
    Committed c u start (ys ++ zs) t := by
  induction rest with
  | nil => simpa using first
  | write _ input step ok ih =>
    rw [← List.append_assoc]
    exact ih.write input step ok

end FormalEVM.DSL.Account
