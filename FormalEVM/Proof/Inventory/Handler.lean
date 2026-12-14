import FormalEVM.Proof.Inventory.Meaning
import FormalEVM.IR.Transfer

namespace FormalEVM.Proof.Inventory
open EVM IR.Region DSL.Inventory
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

variable {d : Scheme} {slot : String → Nat} {c : Bytes} {i : Input} {name x y : String}
    {pc paid fail : Nat}

def relative (d phys : Scheme) (slot : String → Nat) : Representation :=
  ⟨Within d phys slot, Keeps phys slot⟩

theorem viewWithin {phys : Scheme} (stored : x ∈ phys.slots) (fmt : Encoding) (ok : d.Valid) (h : (⟨name,.read x⟩ : Entry) ∈ d.methods)
    (run : ∀ e s gas, Storage.run c i e gas s = fmt.viewed s (slot x) paid gas) :
    Handles d (relative d phys slot) c i ⟨name,.read x⟩ := by
  intro e s st good model
  change Within d phys slot s st at model
  let cost := paid + fmt.fee (slot x) + Storage.sloadCost (s.warm (slot x)) + 13
  refine ⟨readOutcome (get st x),st,s.touch (slot x),⟨cost,cost⟩,fun _ _ =>
    DSL.Inventory.read ok h good.1 model.2.1, model,⟨rfl,fun _ _ => rfl⟩,rfl,
    Nat.le_refl _,.inl ⟨_,rfl⟩,?_⟩
  intro gas
  rw [run,Encoding.viewed,model.2.2 x stored]
  rfl

theorem fromViewWith (fmt : Encoding) (ok : d.Valid) (h : (⟨name,.read x⟩ : Entry) ∈ d.methods)
    (run : ∀ e s gas, Storage.run c i e gas s = fmt.viewed s (slot x) paid gas) :
    Handles d (direct d slot) c i ⟨name,.read x⟩ :=
  viewWithin (ok.supported _ h) fmt ok h run

theorem fromView (ok : d.Valid) (h : (⟨name,.read x⟩ : Entry) ∈ d.methods)
    (run : ∀ e s gas, Storage.run c i e gas s = viewed s (slot x) paid gas) :
    Handles d (direct d slot) c i ⟨name,.read x⟩ :=
  fromViewWith Encoding.standard ok h run

theorem readPath (ok : d.Valid) (h : (⟨name,.read x⟩ : Entry) ∈ d.methods)
    (path : Path c i {} paid ⟨pc,[sig i],[]⟩) (bytes : viewCode c pc (slot x) = true) :
    Handles d (direct d slot) c i ⟨name,.read x⟩ :=
  fromView ok h fun _ _ => view bytes (Storage.Path.ofPure path)

private theorem enough (fmt : Encoding) (s : Storage.State) (e : Storage.Env) (base a b n : Nat) :
    (fmt.budget s e base a b n).spent ≤ (fmt.budget s e base a b n).need := by
  dsimp only [Encoding.budget]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) _) (Nat.le_max_right _ _)

theorem moveWithin {phys : Scheme} (hx : x ∈ phys.slots) (hy : y ∈ phys.slots)
    (fmt : Encoding) (ok : d.Valid) (l : Layout phys slot)
    (h : (⟨name,.move x y⟩ : Entry) ∈ d.methods)
    (run : ∀ (e : Storage.Env) (s : Storage.State),
      s.current (slot x) < modulus → slot x ≠ slot y →
      (amount i ≤ s.current (slot x) → s.current (slot y) + amount i < modulus) →
      ∀ gas, Storage.run c i e gas s = fmt.result s e paid (slot x) (slot y) (amount i) gas) :
    Handles d (relative d phys slot) c i ⟨name,.move x y⟩ := by
  intro e s st good model
  change Within d phys slot s st at model
  obtain ⟨xa,ya,sep⟩ := ok.supported _ h
  have same := model.2.2 x hx
  have fits : s.current (slot x) < modulus := by rw [same]; exact model.2.1.fits ok xa
  have room : amount i ≤ s.current (slot x) → s.current (slot y) + amount i < modulus := by
    rw [same,model.2.2 y hy]
    exact model.2.1.room ok xa ya sep
  have exec := run e s fits (fun eq => sep (l.separate _ hx _ hy eq)) room
  have relation : ∀ o t, d.contract.admits name (context i e st ⟨name,.move x y⟩) [] o t ↔
      o = moveOutcome (get st x) (amount i) e.static ∧ t = after st x y (amount i) e.static :=
    fun _ _ => DSL.Inventory.move ok h good.1 model.2.1 (read_lt 32 _)
  by_cases le : amount i ≤ get st x
  · have accept : amount i ≤ s.current (slot x) := same.symm ▸ le
    cases mode : e.static
    · have sound := preserveIn ok l model xa ya hx hy sep le e
      simp only [moveOutcome,le,mode,Bool.false_eq_true,↓reduceIte,after] at relation
      refine ⟨{result := .success 0},DSL.Inventory.put st x y (amount i),
        moved s e (slot x) (slot y) (amount i),fmt.budget s e paid (slot x) (slot y) (amount i),
        relation,sound.1,sound.2,rfl,enough ..,.inl ⟨_,rfl⟩,?_⟩
      intro gas
      rw [exec]
      simp only [Encoding.result,accept,mode,Bool.false_eq_true,↓reduceIte]
      rfl
    · simp only [moveOutcome,le,mode,↓reduceIte,after] at relation
      refine ⟨{result := .failure .staticViolation},st,s,⟨0,0⟩,relation,model,
        ⟨rfl,fun _ _ => rfl⟩,rfl,Nat.le_refl _,.inr ⟨.inr ⟨mode,rfl⟩,rfl,rfl⟩,?_⟩
      intro gas
      simp only [exec,Encoding.result,accept,mode,↓reduceIte,settle,Nat.not_lt_zero]
  · have no : ¬amount i ≤ s.current (slot x) := by rwa [same]
    let fee := fmt.inquiry s paid (slot x) + 5
    simp only [moveOutcome,le,↓reduceIte,after] at relation
    refine ⟨{result := .failure .empty},st,s,⟨fee,fee⟩,relation,model,
      ⟨rfl,fun _ _ => rfl⟩,rfl,Nat.le_refl _,.inr ⟨.inl rfl,rfl,rfl⟩,?_⟩
    intro gas
    rw [exec,Encoding.result,ite_eq_right no]
    rfl

theorem fromMoveWith (fmt : Encoding) (ok : d.Valid) (l : Layout d slot)
    (h : (⟨name,.move x y⟩ : Entry) ∈ d.methods)
    (run : ∀ (e : Storage.Env) (s : Storage.State),
      s.current (slot x) < modulus → slot x ≠ slot y →
      (amount i ≤ s.current (slot x) → s.current (slot y) + amount i < modulus) →
      ∀ gas, Storage.run c i e gas s = fmt.result s e paid (slot x) (slot y) (amount i) gas) :
    Handles d (direct d slot) c i ⟨name,.move x y⟩ :=
  moveWithin (ok.supported _ h).1 (ok.supported _ h).2.1 fmt ok l h run

theorem fromMove (ok : d.Valid) (l : Layout d slot)
    (h : (⟨name,.move x y⟩ : Entry) ∈ d.methods)
    (run : ∀ (e : Storage.Env) (s : Storage.State),
      s.current (slot x) < modulus → slot x ≠ slot y →
      (amount i ≤ s.current (slot x) → s.current (slot y) + amount i < modulus) →
      ∀ gas, Storage.run c i e gas s = result s e paid (slot x) (slot y) (amount i) gas) :
    Handles d (direct d slot) c i ⟨name,.move x y⟩ :=
  fromMoveWith Encoding.standard ok l h run

theorem movePath (ok : d.Valid) (l : Layout d slot)
    (h : (⟨name,.move x y⟩ : Entry) ∈ d.methods) (path : Path c i {} paid ⟨pc,[sig i],[]⟩)
    (bytes : transfer c pc (slot x) (slot y) fail = true) (bad : reject c fail = true) :
    Handles d (direct d slot) c i ⟨name,.move x y⟩ :=
  fromMove (paid := paid) ok l h fun _ _ fits sep room =>
    execute bytes bad fits sep room (Storage.Path.ofPure path)

end FormalEVM.Proof.Inventory
