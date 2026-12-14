import FormalEVM.IR.Bucket

namespace FormalEVM.IR.Bucket
open EVM Region
variable {c : Bytes} {p : Plan} {i : Input} {m : Method}

theorem distinct (ok : check c p = true) :
    (p.methods.map Method.tag).Nodup ∧ (outputs p).Nodup :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2

private theorem hit {ms : List Method} (tags : (ms.map Method.tag).Nodup) (member : m ∈ ms) :
    lookup Method.tag m.tag ms = some m := by
  induction ms with
  | nil => simp at member
  | cons n ns ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp tags
    rcases List.mem_cons.mp member with rfl | there
    · simp [lookup]
    have ne : m.tag ≠ n.tag := fun eq => fresh (List.mem_map.mpr ⟨m,there,eq⟩)
    simpa [lookup,ne] using ih rest there

/-- The exact tag is necessary and sufficient for an installed method.
    Two distinct methods cannot be selected, even if their indices collide. -/
theorem selected (ok : check c p = true) :
    select p i = some m ↔ m ∈ p.methods ∧ sig i = m.tag := by
  constructor
  · intro h
    exact ⟨List.mem_of_find?_eq_some h,of_decide_eq_true (List.find?_some (p := fun n : Method => decide (sig i = n.tag)) h)⟩
  · rintro ⟨member,eq⟩
    rw [select,eq]
    exact hit (distinct ok).1 member

theorem unique {n : Method} (ok : check c p = true)
    (hm : m ∈ p.methods) (hn : n ∈ p.methods) (x : sig i = m.tag) (y : sig i = n.tag) :
    m = n := by
  have u := (selected (i := i) ok).mpr ⟨hm,x⟩
  have v := (selected (i := i) ok).mpr ⟨hn,y⟩
  exact Option.some.inj (u.symm.trans v)

theorem absent_iff : select p i = none ↔ ∀ m ∈ p.methods, sig i ≠ m.tag := by
  simp [select,lookup,List.find?_eq_none]

theorem longEnough (ok : check c p = true) (chosen : select p i = some m) :
    4 ≤ i.data.length := by
  obtain ⟨member,eq⟩ := (selected ok).mp chosen
  apply Compact.fullSelector
  rw [eq]
  exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).2 m member)

/-- Every short input, even one padded to a live bucket, misses all tags. -/
theorem short (ok : check c p = true) (tiny : i.data.length < 4) : select p i = none := by
  cases h : select p i with
  | none => rfl
  | some _ => exact False.elim (Nat.not_le_of_gt tiny (longEnough ok h))

theorem enter (ok : check c p = true) (member : m ∈ p.methods) (eq : sig i = m.tag) :
    Path c i {} (cost p i) ⟨m.pc,[m.tag],[]⟩ := by
  have h := (selected (i := i) ok).mpr ⟨member,eq⟩
  simpa only [target,h,eq,Option.map_some,Option.getD_some] using route i ok

theorem empty {f : Nat} (ok : check c p = true) (enabled : p.fallback = some f)
    (zero : i.data.length = 0) : Path c i {} (cost p i) ⟨f,[sig i],[]⟩ := by
  have h := short (i := i) ok (by omega)
  simpa [target,h,absent,enabled,zero] using route i ok

theorem refused (ok : check c p = true) (unknown : select p i = none)
    (nonempty : i.data.length ≠ 0 ∨ p.fallback = none) :
    Path c i {} (cost p i) ⟨rejectPC p,[sig i],[]⟩ := by
  rcases nonempty with h | h <;> simpa [target,unknown,absent,h] using route i ok

/-- Revert with empty data, or exceptional termination if underfunded.
    Neither case changes the journal projected to this frame. -/
theorem denied (ok : check c p = true) (unknown : select p i = none)
    (nonempty : i.data.length ≠ 0 ∨ p.fallback = none)
    (e : Storage.Env) (s : Storage.State) (gas : Nat) :
    Storage.run c i e gas s = Region.denied s (cost p i + 5) gas := by
  have arm : reject c (rejectPC p) = true := by
    simp only [check,validMiss,Bool.and_eq_true] at ok
    exact ok.1.1.1.2.1.2
  exact abort arm (by simp) (Storage.Path.ofPure (refused ok unknown nonempty)) gas

end FormalEVM.IR.Bucket
