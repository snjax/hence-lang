import FormalEVM.IR.Auto.ServicePrefixEquiv
import FormalEVM.DSL.Exchange.Liquidity.Run

/-! Use the same block checker for optional receive handlers. -/
namespace FormalEVM.DSL.Service.Conjunction

theorem agrees_run {actual : Option Body} {model : Body} (h : agrees actual model = true) :
    ∃ b, actual = some b ∧ ∀ (ts : List Ty) (c : Context) (rs : List Answer),
      b.run ts c {pending := rs} = model.run ts c {pending := rs} := by
  unfold agrees at h
  split at h <;> try contradiction
  rename_i xs ys us vs
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨blocks,rfl⟩ := h
  exact ⟨_,rfl,fun ts c _ => PrefixEquiv.finish blocks _ ts c _⟩

theorem execute {p : Program} {model : Body} (h : agrees p.receive model = true)
    (a : Ambient) (c : Context) (rs : List Answer) :
    p.execute .empty a c rs = ({p with receive := some model}).execute .empty a c rs := by
  obtain ⟨b,eq,sem⟩ := agrees_run h
  simp [Program.execute, eq, sem]

end FormalEVM.DSL.Service.Conjunction
