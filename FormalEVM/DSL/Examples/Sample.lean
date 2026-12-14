import FormalEVM.DSL.Cell.Mean
import FormalEVM.DSL.Syntax

namespace FormalEVM.DSL.Examples
open scoped FormalEVM.DSL.Syntax

/- Elaborate the same single-contract source that is passed to the CLI.
   The following Shape proof checks the complete resulting AST. -/
open Lean Elab Command in
run_cmd
  let source := include_str "../../../examples/cells/Sample.fem"
  match Parser.runParserCategory (← getEnv) `command source with
  | .ok stx =>
    match stx with
    | `(contract $_:ident { $_:fItem* }) => elabCommand stx
    | _ => throwError "expected one DSL contract"
  | .error why => throwError why

namespace Sample
open Cell.Mean

theorem shape : Cell.Shape Sample "total" "read" "update" (formula 2) := by decide +kernel

abbrev total (s : State) := s (.scalar "total")

variable {creator : Nat} {created first second : Outcome}
  {s middle t : State} {ys : List Nat}

/-- Two actual updates. Their final value is one division by four,
    including when a temporary sum would exceed the ABI range. -/
theorem pair {a b caller₁ caller₂ : Nat}
    (firstCall : Sample.admits "update" {args := [a],sender := caller₁,read := s} [] first middle)
    (lastCall : Sample.admits "update" {args := [b],sender := caller₂,read := middle} [] second t)
    (ok : ∃ n, first.result = .success n) (ok' : ∃ n, second.result = .success n) :
    total t = (total s + a + 2*b)/4 ∧ second = {result := .success (total t)} := by
  rw [Nat.mul_comm 2 b]
  exact two shape (by decide) firstCall lastCall ok ok'

/-- After k committed inputs, ideal − stored is exactly r/2^k for some
    0 ≤ r < 2^k. Read-only calls and failures can occur anywhere. -/
theorem history (init : Sample.initializes creator [] created s)
    (run : History Sample "update" s ys t) :
    total t = (reference 2 0 ys).num / 2^ys.length ∧
      ∃ r, (reference 2 0 ys).num = total t * 2^ys.length + r ∧ r < 2^ys.length := by
  rw [Contract.default_zero (by rfl) init] at run
  refine ⟨?_,run.error shape (by decide)⟩
  rw [←denominator 2 0 ys]
  exact (run.tight shape (by decide)).exact

/-- Every legal sequence of inputs is possible from the initialized state. -/
theorem executable (creator : Nat) (valid : creator < 2^160)
    (inputs : ∀ y ∈ ys, y < 2^256) :
    Sample.initializes creator [] {result := .success 0} empty ∧
      ∃ t, History Sample "update" empty ys t := by
  have fits : Ty.address.fits creator = true := by simpa [Ty.fits] using valid
  exact ⟨(Cell.initializes shape fits).mpr ⟨rfl,rfl⟩,
    progress shape (by decide) (by simp [empty]) inputs⟩

/-- The possible errors after k inputs are all the dyadic fractions
    0, 1/2^k, ..., (2^k−1)/2^k, and no others. -/
theorem errors (k r : Nat) :
    (∃ ys t, ys.length = k ∧ History Sample "update" empty ys t ∧
      (reference 2 0 ys).num = total t * 2^k + r) ↔ r < 2^k :=
  spectrum shape (by decide) (by decide) k r

/-- Witnesses against every proposed uniform rational bound a/b < 1. -/
theorem sharpness (a b : Nat) (less : a < b) :
    ∃ ys, History Sample "update" empty ys empty ∧
      a * 2^ys.length < b * (reference 2 0 ys).num := by
  simpa [denominator] using sharp shape (by decide) (by decide) a b less

end Sample
end FormalEVM.DSL.Examples
