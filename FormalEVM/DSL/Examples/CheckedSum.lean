import FormalEVM.DSL.Cell
import FormalEVM.DSL.Syntax

namespace FormalEVM.DSL.Examples
open scoped FormalEVM.DSL.Syntax

/- Elaborate the same single-contract source that is passed to the CLI.
   The following Shape proof checks the complete resulting AST. -/
open Lean Elab Command in
run_cmd
  let source := include_str "../../../examples/cells/CheckedSum.fem"
  match Parser.runParserCategory (← getEnv) `command source with
  | .ok stx =>
    match stx with
    | `(contract $_:ident { $_:fItem* }) => elabCommand stx
    | _ => throwError "expected one DSL contract"
  | .error why => throwError why

namespace CheckedSum

theorem shape : Cell.Shape CheckedSum "total" "read" "update" (.add (.arg 0) (.arg 1)) true :=
  by decide +kernel

abbrev total (s : State) := s (.scalar "total")
variable {s t : State} {sender y : Nat} {out : Outcome} {static : Bool}

theorem result (user : sender < 2^160) (input : y < 2^256) :
    CheckedSum.admits "update" {args := [y],sender,read := s,static} [] out t ↔
      if total s + y < 2^256 then
        if static then out = {result := .failure .staticViolation} ∧ t = s
        else out = {result := .success (total s+y)} ∧ t = Cell.put s "total" (total s+y)
      else out = {result := .failure .empty} ∧ t = s := by
  have caller : Ty.address.fits sender = true := by simpa [Ty.fits] using user
  have value : Ty.uint.fits y = true := by simpa [Ty.fits] using input
  rw [Cell.update shape caller value]
  unfold total
  have high : 2^256 ≤ s (.scalar "total")+y ↔ ¬ s (.scalar "total")+y < 2^256 := by omega
  cases static <;> by_cases fit : s (.scalar "total")+y < 2^256 <;>
    simp [Cell.after,Cell.outcome,Expr.eval,high,fit,-Nat.reducePow]

/-- The stored sum at every prefix equals exactly the successful inputs.
    A rejected term can never consume capacity needed by a later term. -/
inductive History : List Nat → State → Prop
  | create {caller : Nat} {out : Outcome} {s : State} :
      CheckedSum.initializes caller [] out s → History [] s
  | submit {s t : State} {ys : List Nat} {sender y : Nat} {out : Outcome} {static : Bool} :
      History ys s → y < 2^256 →
      CheckedSum.admits "update" {args := [y],sender,read := s,static} [] out t →
      History (ys ++ match out.result with | .success _ => [y] | _ => []) t

theorem History.exact {ys : List Nat} (h : History ys t) :
    total t = ys.sum ∧ total t < 2^256 := by
  induction h with
  | create init => rw [Contract.default_zero (by rfl) init]; simp [total,empty]
  | submit _ input run ih =>
    have user := run.2.1
    simp [Ty.fits] at user
    rw [result user input] at run
    split at run
    · split at run
      · obtain ⟨rfl,rfl⟩ := run; simpa using ih
      · obtain ⟨rfl,rfl⟩ := run
        change total _ = _ ∧ _
        simpa [total,Cell.put,←ih.1] using ‹total _ + _ < 2^256›
    · obtain ⟨rfl,rfl⟩ := run; simpa using ih

end CheckedSum
end FormalEVM.DSL.Examples
