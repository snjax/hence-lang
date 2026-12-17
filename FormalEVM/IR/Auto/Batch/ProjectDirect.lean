import FormalEVM.IR.Auto.Batch.ProjectAdmission
import FormalEVM.IR.Auto.Batch.ProjectReceipts
import Std.Data.HashMap.Lemmas

/-! Resolve the allowance checks for arbitrary future Fixed calls, with no
    externally supplied scope. Either all projections satisfy the DSL or
    two distinct pairs at the same address have equal storage slots. -/
namespace FormalEVM.IR.Auto.Batch
namespace PairScope

private theorem lookup (rows : List (Nat × Key)) (m : Std.HashMap Nat Key) (slot : Nat)
    (present : (∃ key, (slot,key) ∈ rows) ∨ (∃ key, m[slot]? = some key)) :
    ∃ key, (rows.foldl (fun (m : Std.HashMap Nat Key) row => m.insert row.1 row.2) m)[slot]? =
      some key ∧ ((slot,key) ∈ rows ∨ m[slot]? = some key) := by
  induction rows generalizing m with
  | nil =>
    simp at present
    simpa using present
  | cons row rest ih =>
    obtain ⟨i,k⟩ := row
    have step := ih (m.insert i k)
    simp only [List.foldl_cons,List.mem_cons,Prod.mk.injEq,Std.HashMap.getElem?_insert,beq_iff_eq]
      at present step ⊢
    by_cases eq : i = slot
    · subst i
      simp at step ⊢
      obtain ⟨v,hit,h⟩ := step
      exact ⟨v,hit,by grind⟩
    · simp [eq,Ne.symm eq] at present step ⊢
      exact step present

theorem conflict {digest : Key → Nat} {entries : List Key}
    (bad : check digest entries = false) :
    ∃ a ∈ entries, ∃ b ∈ entries, digest a = digest b ∧ a ≠ b := by
  unfold check at bad
  dsimp only at bad
  obtain ⟨⟨slot,a⟩,mem,wrong⟩ := List.all_eq_false.mp bad
  obtain ⟨b,hit,inside⟩ := lookup _ {} slot (.inl ⟨a,mem⟩)
  simp only [hit,beq_iff_eq,Option.some.injEq] at wrong
  simp at inside mem
  exact ⟨a,mem.1,b,inside.1,mem.2.trans inside.2.symm,Ne.symm wrong⟩

end PairScope

namespace ProjectReplay.ProjectSymbolic
open World World.Execution Proof ServiceReplay DSL.Fixed ProjectNetwork
attribute [local irreducible] World.Execution.run World.Execution.step Creation.run driveJournal

abbrev Domains := Bundle.Item → List RecordedCall → List (Address × List PairScope.Key)

variable {σ : Type} {ds : List (Endpoint σ)} {r w : List Nat}
    {declared : List (Nat × Address)} {boot rt : Bytes} {others : Images}
    {ps : List Deploy} {c : Deploy} {ctor : Constructor σ} {targets : σ → List Nat}
    {domains : Domains} {a b : Audit}

def clientDomain (ds : List (Endpoint σ)) (r w : List Nat) : Domains :=
  fun item qs => [(item.target,PairNetwork.keys ds r w (ServiceRoots.Checks.footprint item.target qs))]

def providerDomain (x : Address) (ds : List (Endpoint σ)) (r w : List Nat) : Domains :=
  fun _ qs => [(x,PairNetwork.keys ds r w (ServiceRoots.Checks.footprint x qs))]

def merge (l r : Domains) : Domains := fun item qs => l item qs ++ r item qs

abbrev slot (k : PairScope.Key) := LP.limit k.1 k.2

def passes (domains : Domains) : Test :=
  fun item qs => (domains item qs).all (fun row => PairScope.check slot row.2)

variable {p0 : Timed.Plan} {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat}
    {safe : σ → Prop} {p : Bucket.Plan} {events : List Event}
    {gs : List (IR.Auto.Coverage.Group σ)} {i : Nat} {x : Address} {guarded : Bool} {images : Images}

def ResolvesAll (domains : Domains) (a b : Audit) := Resolves (passes domains) a b

theorem clientKeys : ResolvesAll (clientDomain ds r w)
    (main boot rt p0 ctor slots pairs safe p events ds gs r w)
    (clientResult boot rt p0 ctor slots pairs safe p events ds gs r w) := by
  intro j item net xs qs k h proof
  refine resolveClient ?_ proof
  simp only [passes,clientDomain,List.all_cons,List.all_nil,Bool.and_true] at h
  exact h

theorem providerKeys : ResolvesAll (providerDomain x ds r w)
    (provider images (history images ps c) i x boot rt p0 ctor slots pairs safe p events ds gs r w guarded)
    (providerResult images (history images ps c) i x boot rt p0 ctor slots pairs safe p events ds gs r w guarded) := by
  intro j item net xs qs k h proof
  refine resolveProvider ?_ proof
  rw [ProjectNetwork.providerKeys,before_empty]
  simp only [passes,providerDomain,List.all_cons,List.all_nil,Bool.and_true] at h
  exact h

theorem both {l r : Domains} {a' b' : Audit} (left : ResolvesAll l a a') (right : ResolvesAll r b b') :
    ResolvesAll (merge l r) (combine a b) (combine a' b') := by
  intro j item net xs qs k h proof
  apply Resolves.both left right _ proof
  simpa only [join,passes,merge,List.all_append] using h

def Collision (ks : List PairScope.Key) :=
  ∃ a ∈ ks, ∃ b ∈ ks, slot a = slot b ∧ a ≠ b

def Conflict (domains : Domains) (item : Bundle.Item) (qs : List RecordedCall) :=
  ∃ x ks, (x,ks) ∈ domains item qs ∧ Collision ks

theorem conflict {item : Bundle.Item} {qs : List RecordedCall}
    (bad : passes domains item qs = false) : Conflict domains item qs := by
  obtain ⟨⟨x,ks⟩,mem,wrong⟩ := List.all_eq_false.mp bad
  exact ⟨x,ks,mem,PairScope.conflict (Bool.eq_false_iff.mpr wrong)⟩

/-- This predicate does not contain the condition that a key check succeeds.
    The two possible failures exhibit real storage aliases, first among the
    caller-supplied client frames, then among the actual frames per role. -/
def Automatic (boot rt : Bytes) (others : Images) (ctor : Constructor σ)
    (targets : σ → List Nat) (ps : List Deploy) (c : Deploy) (declared : List (Nat × Address))
    (ds : List (Endpoint σ)) (r w : List Nat) (domains : Domains) (result : Audit) : Prop :=
  let images := (boot,rt)::others
  Valid images ps c → roles ps = declared → Selects ctor targets ps c →
  ∀ xs, directCalls c.addr declared xs = true →
    if eligible ds r w c.addr declared xs then
      ∃ d s fee, locate images (history images ps c) = some d ∧
        Creation.run (boot ++ d.tx.input) d.request = .created rt s fee ∧
        let start := Creation.activate d.request.addr rt s d.peers {}
        let root := client d boot rt s fee
        let net := plan images declared start root
        ∃ qs k, driveJournal start xs = some (qs,k) ∧ ServiceNetwork.Observed net qs k ∧
          if passes domains root qs then result start root net xs qs k else Conflict domains root qs
    else Collision (rootKeys ds r w c.addr xs)

theorem automatic
    (admit : StaticAdmission boot rt others ctor targets ps c declared ds r w)
    (prior : Family boot rt others ctor targets ps c declared a)
    (resolved : ResolvesAll domains a b) :
    Automatic boot rt others ctor targets ps c declared ds r w domains b := by
  intro live order selected xs direct
  change (if eligible ds r w c.addr declared xs then _ else _)
  split
  next ok =>
    obtain ⟨d,s,fee,found,made,qs,k,ran,seen,audit⟩ := admit.journal prior live order selected ok
    refine ⟨d,s,fee,found,made,qs,k,ran,seen,?_⟩
    split
    · exact resolved (by assumption) audit
    · exact conflict (Bool.eq_false_iff.mpr (by assumption))
  next bad =>
    simp only [eligible,direct,Bool.true_and] at bad
    exact PairScope.conflict (Bool.eq_false_iff.mpr bad)

/-- Share the two quantified witnesses in the generated proof term. -/
theorem derive {α β γ : Prop} (compose : α → β → γ) (prior : α) (admit : β) : α ∧ β ∧ γ :=
  ⟨prior,admit,compose prior admit⟩

end ProjectReplay.ProjectSymbolic
end FormalEVM.IR.Auto.Batch
