import FormalEVM.DSL.Service.Conjunction
import FormalEVM.DSL.Service.Semantics

namespace FormalEVM.DSL.Service.Conjunction

/-- Unconditional checks at entry. Stop before the first effect, guard,
    typed failure or branch selection. -/
def initial : Body → List Action
  | .finish xs _ | .branch xs .. => xs.takeWhile plain

variable {c : Context} {e : Expr}

private theorem prefixFails {xs : List Action}
    (mem : Action.rule ⟨[], .require e none⟩ none ∈ xs.takeWhile plain)
    (bad : e.eval {c with responses := []} ≠ some 1) (rs : List Answer) :
    xs.foldlM (Execution.step c) {pending := rs} = some ({pending := rs} : Execution).fail := by
  let f : Execution := {pending := rs}
  have stopped (ys : List Action) : ys.foldlM (Execution.step c) f.fail = some f.fail := by
    induction ys with
    | nil => rfl
    | cons _ _ ih => exact ih
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases ok : plain a = true
    · simp only [List.takeWhile_cons,ok,↓reduceIte,List.mem_cons] at mem
      rw [List.foldlM_cons]
      unfold plain at ok
      split at ok <;> try contradiction
      · rename_i p
        have tail := ih (mem.resolve_left (by simp))
        cases h : p.eval {c with responses := []} <;>
          simp [Execution.step,Frame.step,Frame.apply,enabled,h] <;> first | exact stopped xs | exact tail
      · rename_i p
        cases h : p.eval {c with responses := []} with
        | none =>
          simp [Execution.step,Frame.step,Frame.apply,enabled,h]
          exact stopped xs
        | some n =>
          match n with
          | 0 | _+2 =>
            simp [Execution.step,Frame.step,Frame.apply,enabled,h]
            exact stopped xs
          | 1 =>
            simp [Execution.step,Frame.step,Frame.apply,enabled,h]
            apply ih
            rcases mem with eq | rest
            · cases eq; contradiction
            · exact rest
    · simp [ok] at mem

/-- A failed untyped demand in the prefix rejects before any interaction.
    As in `reject`, unused answers invalidate a purported execution. -/
theorem fails {b : Body} {e : Expr} {c : Context}
    (mem : Action.rule ⟨[], .require e none⟩ none ∈ initial b)
    (bad : e.eval {c with responses := []} ≠ some 1) (ts : List Ty) (rs : List Answer) :
    b.run ts c {pending := rs} = reject rs := by
  cases b <;> rw [Body.run,prefixFails mem bad rs] <;> cases rs <;> rfl

end FormalEVM.DSL.Service.Conjunction
