import Hence.Core.Spec.Meaning

/-! Sums over all objects of some key types.

`Adds tys f n` says of any function what `Total` says of a table. Only finitely many values are not zero, so a sum over
all objects is one over any finite list of objects that has all of these. -/
namespace Hence.Core.Spec

/- ## Finite lists -/

def distinct {α} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => if a ∈ distinct as then distinct as else a :: distinct as

theorem mem_distinct {α} [DecidableEq α] {a : α} : ∀ {as : List α}, a ∈ distinct as ↔ a ∈ as
  | [] => by simp [distinct]
  | b :: as => by
    unfold distinct
    split
    · next h => rw [mem_distinct,List.mem_cons]; exact ⟨.inr,fun e => e.elim (fun e => e ▸ mem_distinct.mp h) id⟩
    · rw [List.mem_cons,List.mem_cons,mem_distinct]

theorem nodup_distinct {α} [DecidableEq α] : ∀ (as : List α), (distinct as).Nodup
  | [] => by simp [distinct]
  | b :: as => by
    unfold distinct
    split
    · exact nodup_distinct as
    · next h => exact List.nodup_cons.mpr ⟨h,nodup_distinct as⟩

theorem sum_filter (f : List Nat → Nat) : ∀ ks : List (List Nat), ((ks.filter (f · ≠ 0)).map f).sum = (ks.map f).sum
  | [] => rfl
  | k :: ks => by
    have := sum_filter f ks
    by_cases z : f k = 0 <;> simp_all

theorem sum_split (f : List Nat → Nat) (xs ks : List (List Nat)) (nd : xs.Nodup) (sub : xs ⊆ ks)
    (nk : ks.Nodup) : (ks.map f).sum = (xs.map f).sum + ((ks.filter (· ∉ xs)).map f).sum := by
  have perm : ks.Perm (xs ++ ks.filter (· ∉ xs)) := by
    refine (List.perm_ext_iff_of_nodup nk ?_).mpr fun a => ?_
    · refine List.nodup_append.mpr ⟨nd,nk.filter _,fun a ha b hb e => ?_⟩
      subst e
      simp only [List.mem_filter,decide_eq_true_eq] at hb
      exact hb.2 ha
    · simp only [List.mem_append,List.mem_filter,decide_eq_true_eq]
      constructor
      · intro h; by_cases m : a ∈ xs
        · exact .inl m
        · exact .inr ⟨h,m⟩
      · rintro (h | h)
        · exact sub h
        · exact h.1
  rw [(perm.map f).sum_nat,List.map_append,List.sum_append]

theorem sum_plus (f g : List Nat → Nat) : ∀ ks : List (List Nat), (ks.map fun k => f k + g k).sum = (ks.map f).sum + (ks.map g).sum
  | [] => rfl
  | k :: ks => by simp only [List.map_cons,List.sum_cons,sum_plus f g ks]; omega

theorem sum_times (c : Nat) (f : List Nat → Nat) : ∀ ks : List (List Nat), (ks.map fun k => c * f k).sum = c * (ks.map f).sum
  | [] => rfl
  | k :: ks => by simp only [List.map_cons,List.sum_cons,sum_times c f ks,Nat.mul_add]

theorem sum_le_each (f g : List Nat → Nat) : ∀ ks : List (List Nat), (∀ k ∈ ks, f k ≤ g k) → (ks.map f).sum ≤ (ks.map g).sum
  | [], _ => Nat.le_refl _
  | k :: ks, h => by
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h k List.mem_cons_self) (sum_le_each f g ks fun x m => h x (List.mem_cons_of_mem _ m))

theorem sum_none_each (f g : List Nat → Nat) : ∀ ks : List (List Nat), (∀ k ∈ ks, g k = 0 → f k = 0) → (ks.map g).sum = 0 →
    (ks.map f).sum = 0
  | [], _, _ => rfl
  | k :: ks, h, z => by
    simp only [List.map_cons,List.sum_cons] at z ⊢
    rw [h k List.mem_cons_self (by omega),sum_none_each f g ks (fun x m => h x (List.mem_cons_of_mem _ m)) (by omega)]

/- ## All objects -/

theorem keysFit_key : ∀ {ts : List Ty} {ks : List Nat}, Object ts ks → keysFit ts ks
  | [], [], _ => trivial
  | t :: ts, k :: ks, h => ⟨by cases t <;> first | rfl | exact h.1,keysFit_key h.2⟩

instance fitting : ∀ (tys : List Ty) (ks : List Nat), Decidable (keysFit tys ks)
  | [], [] => .isTrue trivial
  | t :: ts, k :: ks => have := fitting ts ks; inferInstanceAs (Decidable (t.has k = true ∧ keysFit ts ks))
  | [], _ :: _ | _ :: _, [] => .isFalse id

instance (tys : List Ty) (ks : List Nat) : Decidable (Object tys ks) := fitting _ _

theorem object_nil : Object [] [] := trivial

theorem object_cons {t : Ty} {tys : List Ty} {k : Nat} {ks : List Nat} (here : t.key.has k = true) (rest : Object tys ks) :
    Object (t :: tys) (k :: ks) := ⟨here,rest⟩

theorem has_below {t : Ty} {b k : Nat} (bound : t.bound = some b) (h : k < b) : t.has k = true := by
  simp [Ty.has,bound,h]

theorem objects_nil (tys : List Ty) : ∀ k ∈ ([] : List (List Nat)), Object tys k := by simp

theorem objects_cons {tys : List Ty} {k : List Nat} {ks : List (List Nat)} (here : Object tys k)
    (rest : ∀ k ∈ ks, Object tys k) : ∀ x ∈ k :: ks, Object tys x := List.forall_mem_cons.mpr ⟨here,rest⟩

/-- `n` is the sum of `f` over all objects of these types. -/
def Adds (tys : List Ty) (f : List Nat → Nat) (n : Nat) : Prop :=
  ∃ owners : List (List Nat), owners.Nodup ∧ (∀ k, k ∈ owners ↔ Object tys k ∧ f k ≠ 0) ∧ (owners.map f).sum = n

namespace Adds
variable {tys : List Ty} {f g : List Nat → Nat} {n m : Nat}

/-- Any list of objects that has all values other than zero gives the sum. -/
theorem of (ks : List (List Nat)) (nd : ks.Nodup) (real : ∀ k ∈ ks, Object tys k) (cover : ∀ k, Object tys k → f k ≠ 0 → k ∈ ks) :
    Adds tys f (ks.map f).sum :=
  ⟨ks.filter (f · ≠ 0),nd.filter _,fun k => by
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => ⟨real k h.1,h.2⟩,fun h => ⟨cover k h.1 h.2,h.2⟩⟩,sum_filter f ks⟩

theorem unique (a : Adds tys f n) (b : Adds tys f m) : n = m := by
  obtain ⟨u,nu,hu,rfl⟩ := a
  obtain ⟨v,nv,hv,rfl⟩ := b
  exact (((List.perm_ext_iff_of_nodup nu nv).mpr fun k => (hu k).trans (hv k).symm).map f).sum_nat

/-- Values at keys of no object do not matter. -/
theorem congr (a : Adds tys f n) (same : ∀ k, Object tys k → g k = f k) : Adds tys g n := by
  obtain ⟨u,nd,hu,rfl⟩ := a
  refine ⟨u,nd,fun k => (hu k).trans (and_congr_right fun o => by rw [same k o]),congrArg _ (List.map_congr_left fun k m => ?_)⟩
  exact same k ((hu k).mp m).1

/-- Two sums over one list of objects, which also has those of `xs`. -/
theorem common (a : Adds tys f n) (b : Adds tys g m) (xs : List (List Nat)) (real : ∀ k ∈ xs, Object tys k) :
    ∃ ks : List (List Nat), ks.Nodup ∧ xs ⊆ ks ∧ (∀ k ∈ ks, Object tys k) ∧
      (∀ k, Object tys k → f k ≠ 0 ∨ g k ≠ 0 → k ∈ ks) ∧ (ks.map f).sum = n ∧ (ks.map g).sum = m := by
  have ⟨u,_,hu,_⟩ := a
  have ⟨v,_,hv,_⟩ := b
  have mem (k) : k ∈ distinct (u ++ v ++ xs) ↔ k ∈ u ∨ k ∈ v ∨ k ∈ xs := by simp [mem_distinct]
  have all (k) (h : k ∈ distinct (u ++ v ++ xs)) : Object tys k :=
    ((mem k).mp h).elim (fun h => ((hu k).mp h).1) (·.elim (fun h => ((hv k).mp h).1) (real k))
  have cover (k) (o : Object tys k) (nz : f k ≠ 0 ∨ g k ≠ 0) : k ∈ distinct (u ++ v ++ xs) :=
    (mem k).mpr (nz.elim (fun h => .inl ((hu k).mpr ⟨o,h⟩)) fun h => .inr (.inl ((hv k).mpr ⟨o,h⟩)))
  have nd := nodup_distinct (u ++ v ++ xs)
  exact ⟨_,nd,fun k h => (mem k).mpr (.inr (.inr h)),all,cover,(of _ nd all fun k o h => cover k o (.inl h)).unique a,
    (of _ nd all fun k o h => cover k o (.inr h)).unique b⟩

/-- Both sums over one list of objects, those of `xs` apart from the others. -/
theorem split (a : Adds tys f n) (b : Adds tys g m) (xs : List (List Nat)) (nd : xs.Nodup) (real : ∀ k ∈ xs, Object tys k) :
    ∃ ks : List (List Nat), (∀ k ∈ ks, Object tys k ∧ k ∉ xs) ∧ n = (xs.map f).sum + (ks.map f).sum ∧
      m = (xs.map g).sum + (ks.map g).sum := by
  obtain ⟨ks,nk,sub,all,_,rfl,rfl⟩ := a.common b xs real
  exact ⟨ks.filter (· ∉ xs),fun k h => ⟨all k (List.mem_filter.mp h).1,by simpa using (List.mem_filter.mp h).2⟩,
    sum_split _ xs ks nd sub nk,sum_split _ xs ks nd sub nk⟩

theorem le (h : Adds tys f n) (xs : List (List Nat)) (nd : xs.Nodup) (real : ∀ k ∈ xs, Object tys k) : (xs.map f).sum ≤ n := by
  obtain ⟨ks,_,rfl,_⟩ := h.split h xs nd real
  exact Nat.le_add_right _ _

/-- Two sums differ by the places where the functions differ. -/
theorem diff (a : Adds tys f n) (b : Adds tys g m) (xs : List (List Nat)) (nd : xs.Nodup) (real : ∀ k ∈ xs, Object tys k)
    (same : ∀ k, k ∉ xs → g k = f k) : n + (xs.map g).sum = m + (xs.map f).sum := by
  obtain ⟨ks,others,rfl,rfl⟩ := a.split b xs nd real
  rw [List.map_congr_left fun k m => same k (others k m).2]
  omega

/-- The new sum, given the change at the touched places. -/
theorem move (a : Adds tys f n) (xs : List (List Nat)) (nd : xs.Nodup) (real : ∀ k ∈ xs, Object tys k)
    (same : ∀ k, k ∉ xs → g k = f k) (eq : n + (xs.map g).sum = m + (xs.map f).sum) : Adds tys g m := by
  obtain ⟨ks,nk,sub,all,cover,e,_⟩ := a.common a xs real
  have b : Adds tys g (ks.map g).sum := .of ks nk all fun k o nz => by
    by_cases mem : k ∈ xs
    · exact sub mem
    · exact cover k o (.inl (by rwa [← same k mem]))
  have := a.diff b xs nd real same
  rwa [show m = (ks.map g).sum by omega]

theorem zero (tys : List Ty) : Adds tys (fun _ => 0) 0 := ⟨[],List.nodup_nil,by simp,rfl⟩

theorem plus (a : Adds tys f n) (b : Adds tys g m) : Adds tys (fun k => f k + g k) (n+m) := by
  obtain ⟨ks,nd,_,all,cover,rfl,rfl⟩ := a.common b [] (by simp)
  rw [← sum_plus]
  exact of ks nd all fun k o nz => cover k o (by omega)

theorem times (c : Nat) (a : Adds tys f n) : Adds tys (fun k => c * f k) (c*n) := by
  obtain ⟨u,nd,hu,rfl⟩ := a
  rw [← sum_times]
  exact of u nd (fun k m => ((hu k).mp m).1) fun k o nz => (hu k).mpr ⟨o,fun z => nz (by simp [z])⟩

/-- The factor stands where the rule has it, since linear arithmetic does not know that `c * x` is `x * c`. -/
theorem times' (c : Nat) (a : Adds tys f n) : Adds tys (fun k => f k * c) (n*c) := by
  simpa only [Nat.mul_comm] using a.times c

/-- If each value of the first is at most that of the second, the same holds for what lies outside of the places `xs`. -/
theorem pair (a : Adds tys f n) (b : Adds tys g m) (each : ∀ ks, keysFit tys ks → f ks ≤ g ks) (xs : List (List Nat))
    (nd : xs.Nodup) (real : ∀ k ∈ xs, Object tys k) : n + (xs.map g).sum ≤ m + (xs.map f).sum := by
  obtain ⟨ks,others,rfl,rfl⟩ := a.split b xs nd real
  have := sum_le_each f g ks fun k h => each k (keysFit_key (others k h).1)
  omega

/-- If the first has values only where the second has some, nothing of it lies outside of the places `xs` unless there is
something of the second. -/
theorem none (a : Adds tys f n) (b : Adds tys g m) (each : ∀ ks, keysFit tys ks → g ks = 0 → f ks = 0) (xs : List (List Nat))
    (nd : xs.Nodup) (real : ∀ k ∈ xs, Object tys k) : n = (xs.map f).sum ∨ (xs.map g).sum < m := by
  obtain ⟨ks,others,rfl,rfl⟩ := a.split b xs nd real
  by_cases z : (ks.map g).sum = 0
  · exact .inl (by rw [sum_none_each f g ks (fun k h => each k (keysFit_key (others k h).1)) z,Nat.add_zero])
  · exact .inr (by omega)

end Adds

namespace Total
variable {s t : State} {T : String} {tys : List Ty} {n m : Nat}

theorem adds (h : Total s T tys n) : Adds tys (s T) n := h

theorem le (h : Total s T tys n) (xs : List (List Nat)) (nd : xs.Nodup) (real : ∀ k ∈ xs, Object tys k) : (xs.map (s T)).sum ≤ n :=
  h.adds.le xs nd real

theorem diff (a : Total s T tys n) (b : Total t T tys m) (xs : List (List Nat)) (nd : xs.Nodup) (real : ∀ k ∈ xs, Object tys k)
    (same : ∀ k, k ∉ xs → t T k = s T k) : n + (xs.map (t T)).sum = m + (xs.map (s T)).sum := a.adds.diff b.adds xs nd real same

theorem move (a : Total s T tys n) (xs : List (List Nat)) (nd : xs.Nodup) (real : ∀ k ∈ xs, Object tys k)
    (same : ∀ k, k ∉ xs → t T k = s T k) (eq : n + (xs.map (t T)).sum = m + (xs.map (s T)).sum) : Total t T tys m :=
  a.adds.move xs nd real same eq

theorem empty (T : String) (tys : List Ty) : Total State.empty T tys 0 := Adds.zero tys

end Total
end Hence.Core.Spec
