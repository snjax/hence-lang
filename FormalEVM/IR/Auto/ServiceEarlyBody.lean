import FormalEVM.IR.Auto.ServicePrefixEquiv

namespace FormalEVM.DSL.Service.Conjunction

/-- Unconditional checks at entry. Stop before the first effect, guard,
    typed failure or branch selection. -/
def initial : Body → List Action
  | .finish xs _ | .branch xs .. => xs.takeWhile plain

/-- Extract checks under the indicated decisions. Keep the tests as part
    of the key so a changed branch is rejected even when the same demand
    occurs in one of its children. No decision can cross an effect. -/
def prefixAt : List (Expr × Bool) → Body → List Action
  | [], b => initial b
  | (test,side) :: rest, .branch xs gate yes no =>
    if gate = test ∧ xs.dropWhile plain = [] then prefixAt rest (if side then yes else no)
    else []
  | _ :: _, .finish .. => []

/-- Branch decisions are evaluated on the initial state, never on
    unconsumed responses supplied by an external contract. -/
def follows (c : Context) (path : List (Expr × Bool)) : Prop :=
  ∀ t ∈ path, t.1.eval {c with responses := []} = some t.2.toNat

variable {c : Context} {e : Expr}

private theorem prefixFails {xs : List Action}
    (mem : Action.rule ⟨[], .require e none⟩ none ∈ xs.takeWhile plain)
    (bad : e.eval {c with responses := []} ≠ some 1) (rs : List Answer) :
    xs.foldlM (Execution.step c) {pending := rs} = some ({pending := rs} : Execution).fail := by
  rw [PrefixEquiv.initial_fold,ite_eq_right]
  intro passes
  exact bad (of_decide_eq_true (List.all_eq_true.mp passes _ mem))

/-- A failed untyped demand in the prefix rejects before any interaction.
    As in `reject`, unused answers invalidate a purported execution. -/
theorem fails {b : Body} {e : Expr} {c : Context}
    (mem : Action.rule ⟨[], .require e none⟩ none ∈ initial b)
    (bad : e.eval {c with responses := []} ≠ some 1) (ts : List Ty) (rs : List Answer) :
    b.run ts c {pending := rs} = reject rs := by
  cases b <;> rw [Body.run,prefixFails mem bad rs] <;> cases rs <;> rfl

/-- Replaying the selected path is unnecessary. Either an earlier
    untyped check has already rejected, or the selected demand rejects. -/
theorem failsOnPath {b : Body} {path : List (Expr × Bool)}
    (mem : Action.rule ⟨[], .require e none⟩ none ∈ prefixAt path b)
    (hits : follows c path) (bad : e.eval {c with responses := []} ≠ some 1)
    (ts : List Ty) (rs : List Answer) :
    b.run ts c {pending := rs} = reject rs := by
  induction path generalizing b with
  | nil => exact fails mem bad ts rs
  | cons a rest ih =>
    cases b with
    | finish => contradiction
    | branch xs gate yes no =>
      obtain ⟨test,side⟩ := a
      rw [prefixAt] at mem
      split at mem
      · rename_i ok
        obtain ⟨rfl,clear⟩ := ok
        have next := ih mem (fun t h => hits t (List.mem_cons_of_mem _ h))
        have chosen : gate.eval {c with responses := []} = some side.toNat :=
          hits _ List.mem_cons_self
        rw [Body.run,PrefixEquiv.initial_fold,clear]
        split
        · cases side <;> simp [chosen] at next ⊢ <;> exact next
        · cases rs <;> rfl
      · contradiction

end FormalEVM.DSL.Service.Conjunction
