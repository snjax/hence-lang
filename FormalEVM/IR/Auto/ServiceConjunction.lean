import FormalEVM.DSL.Service.Conjunction
import FormalEVM.DSL.Exchange.Liquidity.Run

/-! The prefix comparison preserves the entire plan, including failed
    executions, interactions and unused answers. -/
namespace FormalEVM.DSL.Service.Conjunction
open Exchange.Full.Liquidity

private def pass (c : Context) : Action → Bool
  | .rule ⟨[], .check p⟩ none => (p.eval c).isSome
  | .rule ⟨[], .require p none⟩ none => decide (p.eval c = some 1)
  | _ => false

private theorem step {a : Action} (h : plain a = true)
    (c : Context) (rs : List Answer) (xs : List Action) (ts : List Ty) (ys : List Expr) :
    run c (live rs) (a :: xs) ts ys =
      if pass {c with responses := []} a then run c (live rs) xs ts ys else done rs [] [] := by
  unfold plain at h
  split at h <;> try contradiction
  · exact run_check _
  · simp only [pass, decide_eq_true_eq]
    exact run_demand _

private theorem front (xs : List Action) (c : Context) (rs : List Answer)
    (ts : List Ty) (ys : List Expr) :
    run c (live rs) xs ts ys =
      if (xs.takeWhile plain).all (pass {c with responses := []}) then
        run c (live rs) (xs.dropWhile plain) ts ys else done rs [] [] := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ok : plain a = true
    · rw [step ok, ih]
      cases e : pass {c with responses := []} a <;>
        simp [ok, e]
    · simp [ok]

theorem agrees_run {actual : Option Body} {model : Body} (h : agrees actual model = true) :
    ∃ b, actual = some b ∧ ∀ (ts : List Ty) (c : Context) (rs : List Answer),
      b.run ts c {pending := rs} = model.run ts c {pending := rs} := by
  unfold agrees at h
  split at h <;> try contradiction
  rename_i xs ys us vs
  obtain ⟨ab,ba,tail,out⟩ := of_decide_eq_true h
  refine ⟨_,rfl,?_⟩
  intro ts c rs
  change run c (live rs) xs ts ys = run c (live rs) us ts vs
  rw [front, front us, tail, out]
  simp only [List.all_eq_true]
  congr 1
  exact propext ⟨fun f a m => f a (ba m),fun f a m => f a (ab m)⟩

theorem execute {p : Program} {model : Body} (h : agrees p.receive model = true)
    (a : Ambient) (c : Context) (rs : List Answer) :
    p.execute .empty a c rs = ({p with receive := some model}).execute .empty a c rs := by
  obtain ⟨b,eq,sem⟩ := agrees_run h
  simp [Program.execute, eq, sem]

end FormalEVM.DSL.Service.Conjunction
