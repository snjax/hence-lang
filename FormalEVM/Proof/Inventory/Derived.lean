import FormalEVM.Proof.Inventory.Project
import FormalEVM.Proof.Inventory.Derived.Boot
import FormalEVM.Proof.Inventory.Derived.Handler

namespace FormalEVM.Proof.Inventory.Derived
open EVM DSL.Inventory

theorem refresh (d : Scheme) (cfg : Config) : Refreshable (rep d cfg) := by
  intro q s st h
  unfold IR.Trace.Request.enter
  cases q.fresh <;> exact h

/-- An optional representation with one omitted coordinate. The same proof
    covers any position of that field in the declaration and any valid
    assignment of the remaining fields to short EVM slot numbers. -/
theorem compact {d : Scheme} {raw : List Nat} {creation runtime : Bytes} {table : Split}
    {cfg : Config} (src : Translation raw d) (valid : Valid d cfg)
    (boot : Boot.checked (physical d cfg) cfg.slot creation runtime = true)
    (methods : table.check d runtime (body d cfg) = true) :
    Certified raw d (rep d cfg) creation runtime :=
  certify src (fun addr access =>
      ⟨Boot.cost (physical d cfg) cfg.slot runtime addr access,
       Boot.post (physical d cfg) cfg.slot addr access,models src.valid valid addr access,
       fun sender value gas => Boot.runFresh boot sender addr value gas access
         (fresh src.valid valid addr access)⟩)
    (Split.compile methods fun m i accepted _ => handler src.valid valid m i accepted)
    (refresh d cfg) (fun _ _ h => h.2.1)

end FormalEVM.Proof.Inventory.Derived
