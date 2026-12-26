import Hence.Core.Theory.Deployed

/-! What a reader takes from a theorem about a deployed contract, and what would be false if `Tells` or `Keeps` said less. -/
namespace Hence.Core.Theory.Examples
open EVM (Bytes Hash)
open World hiding Bytes
open World.Execution Storage Sound Open

variable [H : Hash] {asked : List Bytes} {cs : List Child} {P : Package}

/-- The state after a call of a life is the storage at that moment. A theorem can speak about every call, so it is not enough
    that the storage fits at the end. -/
example {h : Spec.Life P.spec} {kept : List Lasted} (told : P.Tells asked h kept) : ∀ c ∈ h.calls, ∃ v inside, .call v inside ∈ kept ∧
    c.ctx = ctx v.world v.frame ∧ P.At asked (account v.frame.owner v.result.pending) (.idle c.result.state) ∧ P.Inside asked c.inside inside := by
  obtain ⟨_,g,rfl,_,counts⟩ := told
  intro c m
  generalize h.calls = calls at counts m
  induction counts with
  | nil => cases m
  | cons one state inside _ ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,_,by simp,one.ctx,state,inside⟩
    · have ⟨v,vs,there,rest⟩ := ih m
      exact ⟨v,vs,by simp only [List.mem_cons] at there ⊢; exact .inr (.inr (there.resolve_left nofun)),rest⟩

/-- Every call that came in while the contract was waiting, and that could change anything, stands inside. Nobody can leave it out. -/
example {xs : List Spec.Entered} {vs : List Open.Visit} (told : P.Inside asked xs vs) : ∀ v ∈ vs, v.frame.readOnly = false →
    ∃ x ∈ xs, P.Records x v ∧ ∃ ms, P.At asked (account v.frame.owner v.result.pending) (.busy (some ⟨x.result.state,ms⟩)) := by
  induction told with
  | nil => exact fun _ m => nomatch m
  | view static _ ih =>
    intro v m writes
    rcases List.mem_cons.mp m with rfl | m
    · exact nomatch static.symm.trans writes
    · exact ih v m writes
  | cons one state _ ih =>
    intro v m writes
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,List.mem_cons_self,one,_,state⟩
    · have ⟨x,there,rest⟩ := ih v m writes
      exact ⟨x,List.mem_cons_of_mem _ there,rest⟩

/-- No call that ended counts without its visit: the life leaves none out. -/
example {h : Spec.Life P.spec} {kept : List Lasted} (told : P.Tells asked h kept) : kept.length = h.calls.length + 1 := by
  obtain ⟨_,g,rfl,_,counts⟩ := told
  have : g.length = h.calls.length := by
    generalize h.calls = calls at counts
    induction counts with
    | nil => rfl
    | cons _ _ _ _ ih => simp only [List.length_cons,ih]
  simp only [List.length_cons,this]

variable {a : Address} {r s : Ours} {j : State} {f : Frame} {l : List Deed} {g : List Lasted} {b : Outcome}

/-- Somebody calls the contract with success and reverts afterwards. Nothing of it counts. -/
example {call : Called cs asked r j f l b s} (kept : call.Keeps a g) (undone : ¬ b.exit.success = true) : g = [] := by
  cases kept <;> exact ite_eq_right undone

/-- Whatever comes in while the contract is running, one call counts, the outer one, and the others stand inside it. -/
example {C : Child} {call : Called cs asked r j f l b s} (kept : call.Keeps a g) (here : (a,C) ∈ r) (mine : f.owner = a)
    (worked : b.exit.success = true) : ∃ v inside, g = [.call v inside] ∧ v.frame = f ∧ v.world = j ∧ v.result = b := by
  cases kept with
  | ours => exact ⟨_,_,(ite_eq_left worked).trans (ite_eq_left mine),rfl,rfl,rfl⟩
  | others out => exact absurd (mine ▸ here) (out C)

end Hence.Core.Theory.Examples
