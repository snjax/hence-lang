import FormalEVM.Proof.Inventory.Routing
import FormalEVM.Proof.Inventory.Certificate
import FormalEVM.Proof.Inventory.Complement.Handler

namespace FormalEVM.Proof.Inventory
open EVM IR.Region DSL.Inventory

def Split.check (r : Split) (d : Scheme) (c : Bytes)
    (body : Bytes → Nat → Nat → Entry → Bool) :=
  r.valid d && r.wiring c &&
    d.methods.all fun m => body c (r.pc m) r.fail m

variable {d : Scheme} {raw : List Nat} {creation runtime : Bytes} {table : Split}

theorem Split.compile {rep : Representation}
    {body : Bytes → Nat → Nat → Entry → Bool} (check : table.check d runtime body = true)
    (handler : ∀ m i, Accepts d i m → ∀ paid, Path runtime i {} paid ⟨table.pc m,[sig i],[]⟩ →
      reject runtime table.fail = true → body runtime (table.pc m) table.fail m = true →
      Handles d rep runtime i m) :
    Refines d rep runtime := by
  obtain ⟨both,all⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨valid,wire⟩ := Bool.and_eq_true_iff.mp both
  exact refines valid wire fun m i accepted fee p =>
    handler m i accepted fee p (parts wire).2.1 (List.all_eq_true.mp all _ accepted.1)

namespace Complement

theorem refresh (d : Scheme) (kept : String) : Refreshable (rep d kept) := by
  intro q s st h
  unfold IR.Trace.Request.enter
  cases q.fresh <;> exact h

theorem compact {kept : String} (src : Translation raw d) (pair : Pair d kept)
    (boot : checked d kept creation runtime = true)
    (methods : table.check d runtime (body d kept) = true) :
    Certified raw d (rep d kept) creation runtime :=
  certify src (fun addr access =>
      ⟨cost d kept runtime addr access,post d kept addr access,models src.valid pair addr access,
        fun sender value gas => run boot sender addr value gas access⟩)
    (Split.compile methods fun m i accepted _ => handler src.valid pair m i accepted)
    (refresh d kept) (fun _ _ h => h.2.1)

end Complement
end FormalEVM.Proof.Inventory
