import Hence.Core.Exec.Rules

/-! A value on the way to the end of a call. Where several values share a word, the code stores one of them, and a later
change of what can be the same entry reads it back under a mask. The invariants say how large a value is after the call, and
nothing about the values before. So a path can owe that such a value fits its bits. Once this is proved it is a fact like
the tests of the path, and what the masks and shifts leave of the word is computed from it. -/
namespace Hence.Core.Exec
open EVM

/-- Each word of the list has at most so many bits, where the words are arguments from `i` on. -/
def fitLaw : Nat → List (W × Nat) → Law
  | _, [] => .yes
  | i, (_,n) :: r => .and (.rel .lt (.arg i) (.lit (2^n))) (fitLaw (i+1) r)

/-- The same as tests of a path. A word that looks at the length of a code is left out: such a test would let the path
excuse a revert by an address without code, see `Leaf.Deserts`. -/
def fitFacts (fs : List (W × Nat)) : List Fact :=
  fs.filterMap fun (w,n) => if n < 256 ∧ w.looks = false then some (.test (.bin .lt w (.lit (2^n))) true) else none

/-- What such a path owes. The code has not come to its end yet, so nothing that it stored matters. -/
def Leaf.owing (l : Leaf) (fs : List (W × Nat)) : Leaf :=
  {l with state := {l.state with writes := [], logs := []}, kind := .fault, data := .parts [], owed := some (.bounds l.state.pc (fitLaw 0 fs) (fs.map (·.1)))}

/-- The path with what it owed as facts. -/
def Leaf.knowing (l : Leaf) (fs : List (W × Nat)) : Leaf := {l with state := {l.state with path := fitFacts fs ++ l.state.path}}

theorem fitLaw_holds [Hash] {σ : Val} : ∀ (fs : List (W × Nat)) (pre : List Nat),
    (fitLaw pre.length fs).holds (pre ++ (fs.map (·.1)).map (W.den σ)) 0 → ∀ f ∈ fs, f.1.den σ < 2^f.2
  | [], _, _, _, m => nomatch m
  | (w,n) :: r, pre, h, f, m => by
    have ⟨first,rest⟩ := h
    rcases List.mem_cons.mp m with rfl | m
    · simpa [Law.holds,Num.den,Rel.holds] using first
    · refine fitLaw_holds r (pre ++ [w.den σ]) ?_ f m
      rw [List.length_append,List.append_assoc]
      exact rest

theorem fitFacts_hold [Hash] {σ : Val} {fs : List (W × Nat)} (h : ∀ f ∈ fs, f.1.den σ < 2^f.2) : ∀ f ∈ fitFacts fs, f.holds σ := by
  intro f m
  obtain ⟨⟨w,n⟩,mem,e⟩ := List.mem_filterMap.mp m
  dsimp only at e
  split at e <;> cases e
  next both =>
  have small := both.1
  have low : 2^n % modulus = 2^n := Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) small)
  change (W.bin .lt w (.lit (2^n))).den σ ≠ 0
  rw [W.den,Bin.eval,W.den,low]
  exact mt (flag_zero _).mp (not_not_intro (h _ mem))

/-- The facts about the fitted words look at no code, so the path excuses the same reverts with them. -/
theorem Leaf.knowing_looks (l : Leaf) (fs : List (W × Nat)) : (l.knowing fs).looks = l.looks := by
  have none_ : ∀ f ∈ fitFacts fs, ∃ w n, f = .test (.bin .lt w (.lit (2^n))) true ∧ w.looks = false := fun f m => by
    obtain ⟨⟨w,n⟩,_,e⟩ := List.mem_filterMap.mp m
    dsimp only at e
    split at e <;> cases e
    next both => exact ⟨w,n,rfl,both.2⟩
  unfold Leaf.looks Leaf.knowing
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_append,Bool.or_eq_true,List.any_eq_true]
  refine ⟨fun h => h.resolve_left ?_,.inr⟩
  rintro ⟨f,m,hf⟩
  obtain ⟨w,n,rfl,nl⟩ := none_ f m
  simp [W.looks,nl] at hf

/-- What the path owes and what follows from it are together what is to be shown about the path. -/
theorem Leaf.proved_knowing {P : Package} {doors : List Nat} {l : Leaf} {fs : List (W × Nat)}
    (owes : (l.owing fs).Owes P doors (.bounds l.state.pc (fitLaw 0 fs) (fs.map (·.1)))) (rest : (l.knowing fs).Proved P doors) :
    l.Proved P doors := by
  have more [Hash] {σ : Val} {s : Spec.State} (h : l.Assumes P σ s) (free : P.Free doors σ s) : (l.knowing fs).Assumes P σ s := by
    have law := owes σ s ⟨⟨h.wf,h.path,h.asks,h.safe,h.stands,h.tick⟩,h.valid,h.keyed,h.real,h.fixed⟩ free
    have facts := fitFacts_hold (fitLaw_holds fs [] law)
    refine ⟨⟨h.wf,fun f m => ?_,h.asks,h.safe,h.stands,h.tick⟩,h.valid,h.keyed,h.real,h.fixed⟩
    exact (List.mem_append.mp m).elim (facts f) (h.path f)
  unfold Leaf.Proved at rest ⊢
  change match l.owed with | none => _ | some g => _ at rest
  split
  · next e =>
    rw [e] at rest; intro H σ s h free answered past sincere
    have obeys := rest σ s (more h free) free answered past sincere
    unfold Leaf.Obeys Leaf.Deserts at obeys ⊢
    rw [Leaf.knowing_looks] at obeys
    exact obeys
  · next g e => rw [e] at rest; intro H σ s h free; exact rest σ s (more h free) free

/-- The values that the path has stored and that need not fit their bits, except in what it stored last. A later change of the
same entry reads them back. -/
def Leaf.loose (P : Package) (R : String → Place → Nat) (l : Leaf) : List (W × Nat) :=
  let es := 0 :: l.epochs
  let cells := l.known P R es (l.terms.flatMap W.parts).eraseDups
  let led := l.placing cells
  let path := l.state.path
  (l.state.writes.drop 1).flatMap (fun (k,v) => match l.spot P R es k with
    | some (_,xs) => (v.pieces led path 64).flatMap fun (s,a) =>
      if a.masks cells led || a.isLit then [] else
        (xs.filter fun x => x.2.shift = s ∧ R x.1 x.2 < 256 ∧ ¬ a.bits cells led path 64 < 2^R x.1 x.2).map fun x => (a,R x.1 x.2)
    | none => []) |>.eraseDups

end Hence.Core.Exec
