import FormalEVM.IR.Auto.Batch.PairService
import FormalEVM.IR.Auto.Batch.PairScope
import FormalEVM.IR.Auto.Batch.RoleAssets
import FormalEVM.World.CodeObservations

/-! Per-image history composition. A caller can use the same provider at
many addresses. Infer the keys separately at each address from all actual
child frames, including tentative writes in a reverting parent. -/
namespace FormalEVM.IR.Auto.Batch.PairHistory
open EVM DSL.Fixed World.Execution FrameProof Coverage Timed Timed.Calls

variable {guarded : Bool} {σ : Type} {code : Bytes} {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat}
  {safe : σ → Prop} {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
  {gs : List (Group σ)} {r w : List Nat} {P Q : Remote.EffectLaw}
  {caller : World.Address} {images : Remote.Images} {peers : Peers}
  {scope : World.Address → LP.Scope} {j k : State} {book : World.Address → σ}

/-- The verifier composes this property by disjunction over the installed images. -/
def LocalAt (code : Bytes) (law P : Remote.EffectLaw) : Prop :=
  ∀ a req j f o, P a req j f o → World.Execution.run j f = some o →
    Remote.Between f.owner j o.pending ∧ (j.ledger.code f.codeAt = code → law a req j f o)

theorem LocalAt.branch {law : Remote.EffectLaw} (left : LocalAt code law P)
    (right : LocalAt code law Q) :
    LocalAt code law (fun a req j f o => P a req j f o ∨ Q a req j f o) := by
  intro a req j f o h ran
  exact h.elim (fun r => left _ _ _ _ _ r ran) (fun r => right _ _ _ _ _ r ran)

theorem here (leaf : World.Execution.Coverage.localOnly code = true) :
    LocalAt code (RespondsAt guarded code slots pairs safe p events ds gs r w)
      (RespondsAt guarded code slots pairs safe p events ds gs r w) := by
  intro _ _ _ _ _ h ran
  exact ⟨Remote.Between.unobserved ran (World.Execution.Coverage.local_quiet leaf h.1 ran),fun _ => h⟩

theorem elsewhere {other : Bytes} {law : Remote.EffectLaw}
    (leaf : World.Execution.Coverage.localOnly other = true) (different : code ≠ other) :
    LocalAt code law (RespondsAt guarded other slots pairs safe p events ds gs r w) := by
  intro _ _ _ _ _ h ran
  exact ⟨Remote.Between.unobserved ran (World.Execution.Coverage.local_quiet leaf h.1 ran),
    fun eq => False.elim (different (eq.symm.trans h.1))⟩

def AtEntry (guarded : Bool) (code : Bytes) (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop)
    (caller : World.Address) (images : Remote.Images) (peers : Peers)
    (scope : World.Address → LP.Scope) (j : State) (book : World.Address → σ) :=
  ∀ x, peers x → images x = code →
    x ≠ caller ∧ (guarded = false → j.ledger.state.transient x 0 = 0) ∧
      Ready (scope x) slots pairs safe (book x) (project j x)

def ChangeAt (guarded : Bool) (code : Bytes) (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (Group σ)) (r w : List Nat) (v : Calls.Visit) (before after : World.Address → σ) :=
  if v.entry.ledger.code v.frame.codeAt = code then
    ∃ b, ReceiptAt guarded p events slots pairs ds (groups gs r w) v.entry (before v.frame.owner)
      v.frame v.outcome b ∧ after = fun x => if x = v.frame.owner then b else before x
  else after = before

private theorem books (acts : LocalAt code (RespondsAt guarded code slots pairs safe p events ds gs r w) P)
    (separate : ∀ x, images x = code → LP.Separate (scope x)) :
    BookRules P caller images (AtEntry guarded code slots pairs safe caller images peers scope)
      (ChangeAt guarded code slots pairs p events ds gs r w)
      (fun v => peers v.frame.owner ∧ Covers ds r w (scope v.frame.owner) v.frame) := by
  refine ⟨?_,?_⟩
  · intro j k b pre off keep x used eq
    obtain ⟨ne,free,h⟩ := pre x used eq
    exact ⟨ne,fun h => keep x ne (free h),h.same (off x ne)⟩
  intro req j f o b child _ ran h start used
  obtain ⟨off,matchImage⟩ := acts _ _ _ _ _ h ran
  have image : images f.owner = j.ledger.code f.codeAt := by rw [child.imagesEq,child.direct]
  by_cases eq : j.ledger.code f.codeAt = code
  · have hit := image.trans eq
    obtain ⟨_,free,post⟩ := start f.owner used.1 hit
    obtain ⟨z,receipt,ready⟩ := (matchImage eq).2.2.2 _ _ (separate _ hit) used.2 post free
    refine ⟨fun x => if x = f.owner then z else b x,?_,?_⟩
    · simp only [ChangeAt,eq,↓reduceIte]
      exact ⟨z,receipt,rfl⟩
    intro x active same
    obtain ⟨ne,zero,pre⟩ := start x active same
    by_cases equal : x = f.owner
    · subst x
      refine ⟨ne,?_,by simpa using ready⟩
      cases receipt.transition with
      | abort _ rollback => rw [rollback]; exact free
      | commit _ _ _ _ _ _ _ _ _ release => exact fun _ => release
    · refine ⟨ne,fun h => off.free x equal (zero h),?_⟩
      simpa only [equal,↓reduceIte] using pre.same (t := project o.pending x) (off.storage x equal)
  · refine ⟨b,by simp only [ChangeAt,eq,↓reduceIte],?_⟩
    intro x active same
    obtain ⟨ne,zero,pre⟩ := start x active same
    have other : x ≠ f.owner := fun equal => eq (image.symm.trans (equal ▸ same))
    exact ⟨ne,fun h => off.free x other (zero h),pre.same (off.storage x other)⟩

def visitedKeys (ds : List (Endpoint σ)) (r w : List Nat) (chunks : List (List Calls.Visit))
    (extra : World.Address → List PairScope.Key) (x : World.Address) :=
  extra x ++ chunks.flatMap fun vs => vs.flatMap fun v =>
    if v.frame.owner = x then PairScope.keys ds r w v.frame else []

/-- One initial book, including any extra allowance keys the observer wants
to follow. Each committed parent advances it, each reverted parent restores it. -/
def Tracks (code : Bytes) (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (safe : σ → Prop) (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (Group σ)) (r w : List Nat) (P : Remote.EffectLaw) (guarded : Bool := true) :=
  ∀ ⦃caller calls j receipts final chunks⦄, Timeline P caller calls j receipts final chunks →
    ∀ (extra : World.Address → List PairScope.Key) (book : World.Address → σ),
      let keys := fun x => PairScope.scope (visitedKeys ds r w chunks extra x)
      let aligned := AtEntry guarded code slots pairs safe caller j.ledger.code (reached chunks) keys
      (∀ x, j.ledger.code x = code → LP.Separate (keys x)) →
      aligned j book →
      ∃ last, StatementsBy aligned (ChangeAt guarded code slots pairs p events ds gs r w)
        receipts chunks book last ∧ aligned final last

theorem tracks (acts : LocalAt code (RespondsAt guarded code slots pairs safe p events ds gs r w) P) :
    Tracks code slots pairs safe p events ds gs r w P guarded := by
  intro caller calls j receipts final chunks visits extra book keys aligned sep pre
  apply visits.replayBy (books acts sep) pre rfl
  intro vs hv v mem
  refine ⟨⟨vs,hv,v,mem,rfl⟩,PairScope.includes ?_⟩
  intro key member
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨vs,hv,
    List.mem_flatMap.mpr ⟨v,mem,by simpa using member⟩⟩)

end FormalEVM.IR.Auto.Batch.PairHistory
