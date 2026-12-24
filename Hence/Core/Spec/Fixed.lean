import Hence.Core.Spec.Leaves
import Hence.Core.Spec.Property

/-!
Fields that keep their value after the creation. The check only reads which tables the methods
write. An invariant cannot change such a table either, because a commit changes nothing but the
places of its updates.
-/
namespace Hence.Core
namespace Spec

/-- `I` can be any statement about this table alone. -/
theorem Flow.Leaves.keeps {T : String} {I : State → Prop} (back : ∀ s t, I s → Same T s t → I t) :
    ∀ {f : Flow} {s : State}, f.Leaves T s → I s → f.Keeps I (Same T) s
  | .done _, _, h, good => ⟨back _ _ good h,h⟩
  | .fail _, _, _, _ | .stuck, _, _, _ => trivial
  | .call _ none _, _, h, good => fun t a _ => (h t a).keeps back good
  | .call _ (some _) _, _, h, good => ⟨back _ _ good h.1,h.1,fun t a kept _ => (h.2 t a).keeps back kept⟩

end Spec

/-- No method writes the table, and neither does `receive`. The constructor may write it. -/
def Spec.fixed (p : Spec) (T : String) : Bool :=
  p.methods.all (·.body.spares T) && p.receive.all (·.body.spares T)

/-- An entry never changes a fixed table, neither before a call with a window nor at its end. -/
theorem Spec.fixed_leaves {p : Spec} {T : String} (h : p.fixed T = true) (s : Spec.State) (c : Spec.Ctx) (i : Spec.Input) :
    (p.enter s c i).Leaves T s := by
  simp only [Spec.fixed,Bool.and_eq_true,List.all_eq_true] at h
  cases i with
  | invalid => trivial
  | plain =>
    unfold Spec.enter; dsimp only; split
    · next m e => exact Spec.Method.same (by have := h.2; rw [e] at this; exact this) s []
    · trivial
  | method sig args =>
    unfold Spec.enter; dsimp only; split
    · next m e => exact Spec.Method.same (h.1 m (List.mem_of_find?_eq_some e)) s args
    · trivial

/-- `I` can be any statement about this table alone: if the state has it at the start, and others keep
    it during a window, then it holds after every change. -/
theorem Spec.fixed_enter {p : Spec} {T : String} (h : p.fixed T = true) {I : Spec.State → Prop}
    (back : ∀ s t, I s → Spec.Same T s t → I t) {s : Spec.State} (good : I s) (c : Spec.Ctx) (i : Spec.Input) :
    (p.enter s c i).Keeps I (Spec.Same T) s := (Spec.fixed_leaves h s c i).keeps back good

/-- The special case of an entry that ends without a call. -/
theorem Spec.fixed_done {p : Spec} {T : String} (h : p.fixed T = true) {s : Spec.State} {c : Spec.Ctx} {i : Spec.Input}
    {r : Spec.Outcome} (e : p.enter s c i = .done r) (ks : List Nat) : r.state T ks = s T ks := by
  have := Spec.fixed_leaves h s c i
  rw [e] at this
  exact this ks

end Hence.Core
