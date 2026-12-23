import Hence.DSL.Property

/-! Projection and frame lemmas for writes to binary relations in the source model. -/
namespace Hence.DSL.Property
variable {c : Context} {x y : Expr} {i j : Nat} {k : String}
  {us : List Update} {rs : List Rule}

theorem Projects.relation (hx : Projects c x i) (hy : Projects c y j) :
    Projects c (.relation k x y) (c.read (.relation k i j)) := by
  intro v h
  cases a : x.eval c <;> cases b : y.eval c <;> simp [Expr.eval,a,b] at h
  rw [← h,hx _ a,hy _ b]

theorem Writes.relation {eff : Change} {u : Update}
    (hx : Projects {c with responses := []} x i)
    (hy : Projects {c with responses := []} y j)
    (compute : ∀ z, eff.update {c with responses := []} (.relation k i j) = some z → z = u)
    (t : Writes c rs us) : Writes c (⟨[],.write (.relation k x y) eff⟩::rs) (u::us) := by
  apply cons (vs := [u]) _ t
  intro a b ha run hb
  cases ax : x.eval {c with responses := []} <;> cases ay : y.eval {c with responses := []}
  all_goals simp [Frame.step,enabled,Frame.apply,Expr.key,ha,ax,ay] at run
  all_goals repeat' split at run
  all_goals simp only [Option.some.injEq] at run <;> subst b <;> simp_all [Frame.fail,Condition]
  apply compute
  rw [← hx _ ax,← hy _ ay]
  assumption
end Hence.DSL.Property
