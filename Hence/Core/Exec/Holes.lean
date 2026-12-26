import Hence.Core.Exec.Placed
import Hence.Core.Spec.Keyed
import Hence.Core.Exec.Code

/-! Fields that stand in the code. No method writes them, so every state of a history has the values that the
constructor put there. -/
namespace Hence.Core
namespace Spec

theorem Flow.Holds.all {ι : Type} {V : ι → State → Prop} : ∀ {f : Flow}, (∀ i, f.Holds (V i)) → f.Holds fun s => ∀ i, V i s
  | .done _, h => h
  | .fail _, _ | .stuck, _ => trivial
  | .call _ none _, h => fun s a => Flow.Holds.all fun i => h i s a
  | .call _ (some _) _, h => ⟨fun i => (h i).1,fun s a v => Flow.Holds.all fun i => (h i).2 s a (v i)⟩

theorem Flow.Holds.both {V W : State → Prop} : ∀ {f : Flow}, f.Holds V → f.Holds W → f.Holds fun s => V s ∧ W s
  | .done _, v, w => ⟨v,w⟩
  | .fail _, _, _ | .stuck, _, _ => trivial
  | .call _ none _, v, w => fun s a => (v s a).both (w s a)
  | .call _ (some _) _, v, w => ⟨⟨v.1,w.1⟩,fun s a x => (v.2 s a x.1).both (w.2 s a x.2)⟩

/-- `I` can be any statement about this table alone. -/
theorem Flow.Leaves.holds {T : String} {I : State → Prop} (back : ∀ s t, I s → Same T s t → I t) :
    ∀ {f : Flow} {s : State}, f.Leaves T s → I s → f.Holds I
  | .done _, _, h, good => back _ _ good h
  | .fail _, _, _, _ | .stuck, _, _, _ => trivial
  | .call _ none _, _, h, good => fun t a => (h t a).holds back good
  | .call _ (some _) _, _, h, good => ⟨back _ _ good h.1,fun t a kept => (h.2 t a).holds back kept⟩

end Spec
open EVM

variable {P : Package} {code : EVM.Bytes} {s : Spec.State}

/-- The runtime as the executor sees it. It knows nothing about the bytes in the holes. -/
def Package.text (P : Package) : Exec.Code := .ofHoles P.runtime (P.holes.map fun h => (h.start,h.bytes))

theorem Package.text_plain (P : Package) : P.text.outside = none ∧ P.text.cuts = [] := by
  unfold Package.text Exec.Code.ofHoles; split <;> exact ⟨rfl,rfl⟩

theorem Package.text_for (h : P.Image code) : P.text.For code :=
  Exec.Code.ofHoles_for ⟨h.1,fun i free => h.2 i fun _ m => free _ (List.mem_map_of_mem m)⟩

/-- The state makes sense, and the fields in the code are those of the state. -/
def Package.Right (P : Package) (code : EVM.Bytes) (s : Spec.State) : Prop := Spec.Proper P.spec s ∧ P.Fixed code s

theorem Package.fixed_flow {f : Spec.Flow} (each : ∀ h ∈ P.holes, f.Leaves h.field s) (fixed : P.Fixed code s) :
    f.Holds (P.Fixed code) := by
  have := Spec.Flow.Holds.all (V := fun (h : {h // h ∈ P.holes}) t => read h.1.bytes (code.drop h.1.start) = h.1.part.of (t h.1.field h.1.keys))
    fun h => (each h.1 h.2).holds (fun s t a same => a.trans (by rw [same h.1.keys])) (fixed h.1 h.2)
  suffices e : (P.Fixed code) = fun t => ∀ h : {h // h ∈ P.holes}, read h.1.bytes (code.drop h.1.start) = h.1.part.of (t h.1.field h.1.keys) by
    rw [e]; exact this
  funext t
  exact propext ⟨fun a h => a h.1 h.2,fun a h m => a ⟨h,m⟩⟩

/-- Every state that an entry commits makes sense and agrees with the code. -/
theorem Package.right_enter (ok : P.housed = true) {c : Spec.Ctx} (real : c.Real) (right : P.Right code s) (i : Spec.Input) :
    (P.spec.enter s c i).Holds (P.Right code) :=
  (Spec.enter_holds (Package.housed_keyed ok) real right.1 i).both
    (P.fixed_flow (fun _ m => Spec.fixed_leaves (Package.housed_engraved ok m) s c i) right.2)

end Hence.Core
