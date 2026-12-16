import FormalEVM.IR.Auto.FrameLink
import FormalEVM.IR.Auto.ReadTable
import FormalEVM.Proof.Arithmetic

namespace FormalEVM.IR.Auto.FrameProof
open EVM DSL.Fixed
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {σ : Type} {c : Bytes} {p : Bucket.Plan} {hs : List Header} {rows : List FixedEntry.Row}
    {d : Endpoint σ} {ds : List (Endpoint σ)} {labels tags indices : List Nat}
    {α : Type} {ts : List α} {t : α}
    {P : Endpoint σ → α → Prop} {Q : Endpoint σ → Prop}

def pick (xs : List α) (indices : List Nat) : List α := indices.filterMap fun k => xs[k]?

theorem pick_map (xs : List α) (f : α → β) :
    pick (xs.map f) indices = (pick xs indices).map f := by
  simp [pick,List.map_filterMap]

theorem pick_subset (xs : List α) : pick xs indices ⊆ xs := by
  intro x mem
  obtain ⟨k,_,eq⟩ := List.mem_filterMap.mp mem
  exact List.mem_of_getElem? eq

abbrev Validator (α : Type) := Bytes → Bucket.Plan → List Nat → Nat → Nat → α → Bool

/-- Use the actual ABI header for writers with typed return values.
Size-only validators remain available for legacy traces. -/
abbrev HeaderValidator (α : Type) := Bytes → Bucket.Plan → List Nat → Nat → Header → α → Bool

def verifyHeaders (validate : HeaderValidator α) (c : Bytes) (p : Bucket.Plan) (labels : List Nat) :
    List (Endpoint σ) → List Nat → List α → Bool
  | [], [], [] => true
  | d::ds, tag::tags, t::ts =>
    validate c p labels tag d.header t && verifyHeaders validate c p labels ds tags ts
  | _, _, _ => false

abbrev bySize (validate : Validator α) : HeaderValidator α :=
  fun c p labels tag h t => validate c p labels tag h.size t

abbrev verifyWith (validate : Validator α) (c : Bytes) (p : Bucket.Plan) (labels : List Nat)
    (ds : List (Endpoint σ)) := verifyHeaders (bySize validate) c p labels ds

abbrev verify (c : Bytes) (p : Bucket.Plan) (labels : List Nat) (ds : List (Endpoint σ)) :=
  verifyWith check c p labels ds

def obligations (P : Endpoint σ → α → Prop) :
    List (Endpoint σ) → List α → Prop
  | [], [] => True
  | d::ds, t::ts => P d t ∧ obligations P ds ts
  | _, _ => False

theorem addWrite (head : P d t) (tail : obligations P ds ts) :
    obligations P (d::ds) (t::ts) := ⟨head,tail⟩

/-- A single ABI binding for a group of arbitrary methods. Every requested
index must be present. Truncating either manifest is rejected. -/
theorem certifyRows {guarded : Bool} {R : Endpoint σ → α → Prop} (validate : HeaderValidator α)
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows guarded)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (bytes : verifyHeaders validate c p labels (pick ds indices) (pick tags indices) ts = true)
    (proofs : obligations P (pick ds indices) ts)
    (one : ∀ {d : Endpoint σ} {tag : Nat} {t : α},
      FixedEntry.Checked c p (ds.map Endpoint.header) rows guarded →
      d.header ∈ ds.map Endpoint.header → jumpdests c = labels →
      FixedEntry.tag d.header = tag → validate c p labels tag d.header t = true →
      P d t → R d t) :
    obligations R (pick ds indices) ts := by
  rw [← wire,pick_map] at bytes
  have member := pick_subset (indices := indices) ds
  generalize pick ds indices = xs at member bytes proofs ⊢
  induction xs generalizing ts with
  | nil => cases ts <;> simp_all only [obligations]
  | cons d xs ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      simp only [List.map_cons,verifyHeaders,Bool.and_eq_true] at bytes
      obtain ⟨head,tail⟩ := proofs
      exact ⟨one ok (List.mem_map_of_mem (member List.mem_cons_self)) scan rfl bytes.1 head,
        ih (fun _ h => member (List.mem_cons_of_mem _ h)) bytes.2 tail⟩

theorem certifyHeaders {guarded : Bool} (validate : HeaderValidator α)
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows guarded)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (count : (pick ds indices).length = indices.length)
    (bytes : verifyHeaders validate c p labels (pick ds indices) (pick tags indices) ts = true)
    (proofs : obligations P (pick ds indices) ts)
    (one : ∀ {d : Endpoint σ} {tag : Nat} {t : α},
      FixedEntry.Checked c p (ds.map Endpoint.header) rows guarded →
      d.header ∈ ds.map Endpoint.header → jumpdests c = labels →
      FixedEntry.tag d.header = tag → validate c p labels tag d.header t = true →
      P d t → Q d) :
    (pick ds indices).length = indices.length ∧ ∀ d ∈ pick ds indices, Q d := by
  have all := certifyRows (R := fun d _ => Q d) validate ok scan wire bytes proofs one
  refine ⟨count,?_⟩
  clear bytes count proofs
  generalize pick ds indices = xs at all ⊢
  induction xs generalizing ts with
  | nil => simp
  | cons d xs ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      obtain ⟨head,tail⟩ := all
      intro e h
      rcases List.mem_cons.mp h with rfl|later
      · exact head
      exact ih tail _ later

theorem certifyWith (validate : Validator α)
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (count : (pick ds indices).length = indices.length)
    (bytes : verifyWith validate c p labels (pick ds indices) (pick tags indices) ts = true)
    (proofs : obligations P (pick ds indices) ts)
    (one : ∀ {d : Endpoint σ} {tag : Nat} {t : α},
      FixedEntry.Checked c p (ds.map Endpoint.header) rows →
      d.header ∈ ds.map Endpoint.header → jumpdests c = labels →
      FixedEntry.tag d.header = tag → validate c p labels tag d.header.size t = true →
      P d t → Q d) :
    (pick ds indices).length = indices.length ∧ ∀ d ∈ pick ds indices, Q d :=
  certifyHeaders (bySize validate) ok scan wire count bytes proofs one

theorem certify {ts : List FrameProof.Flow} {P : Endpoint σ → FrameProof.Flow → Prop}
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (scan : jumpdests c = labels)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (count : (pick ds indices).length = indices.length)
    (bytes : verify c p labels (pick ds indices) (pick tags indices) ts = true)
    (proofs : obligations P (pick ds indices) ts)
    (one : ∀ {d : Endpoint σ} {tag : Nat} {t : FrameProof.Flow},
      FixedEntry.Checked c p (ds.map Endpoint.header) rows →
      d.header ∈ ds.map Endpoint.header → jumpdests c = labels →
      FixedEntry.tag d.header = tag → check c p labels tag d.header.size t = true →
      P d t → Q d) :
    (pick ds indices).length = indices.length ∧ ∀ d ∈ pick ds indices, Q d :=
  certifyWith check ok scan wire count bytes proofs one

def assign (initial : Nat → Nat) (k v x : Nat) := if x = k then v else initial x

theorem stored (t : Storage.State) (e : Storage.Env) (k v : Nat) :
    (t.store e k v).current = assign t.current k v := rfl

theorem logs (t : Storage.State) (e : Storage.Env) (k v : Nat) :
    (t.store e k v).logs = t.logs := rfl

theorem storeOverlay (xs : List Nat) (base : Nat → Nat) (k v : Nat) (h : k < xs.length) :
    assign (overlay xs base) k v = overlay (xs.set k v) base := by
  funext x
  by_cases eq : x = k
  · subst x
    simp [assign,overlay,h]
  simp [assign,overlay,eq,Ne.symm eq]

theorem cover (xs ys : List Nat) (base : Nat → Nat) (h : ys.length ≤ xs.length) :
    overlay xs (overlay ys base) = overlay xs base := by
  funext k
  by_cases hk : k < xs.length
  · simp [overlay,hk]
  simp [overlay,List.getElem?_eq_none (show ys.length ≤ k by omega)]

theorem expand {encode : σ → List Nat} {a : σ} {s : Storage.State} (fits : Fits encode a s) :
    s = {s with current := overlay (encode a) s.current} := by
  unfold Fits at fits
  rw [← fits]

/-- Execute lifted branches symbolically, discharge the DSL guards in their
path contexts, and compare complete post-state overlays. Additional equations
unfold only the contract's layout and the specified DSL combinators. -/
macro "replay_writes" "[" rules:ident,* "]" : tactic => `(tactic|
  (repeat
    apply addWrite
    · intro j f a s fits
      rw [expand fits]
      simp (config := { contextual := true }) [FrameProof.Flow.eval, WP.Op.exec,
        World.Execution.context, Checked.Plain.word, Proof.xor_zero, Proof.flag_zero,
        Storage.State.touch, stored, logs, storeOverlay, cover, -Nat.not_lt, Agrees,
        Endpoint.admit, action, Header.accepts, Header.layout, DSL.Fixed.accepts,
        applyArgs, DSL.Fixed.require, Bind.bind, Pure.pure, DSL.Fixed.Flow.bind,
        Surface.params, Surface.message, overlay, $[$rules:ident],*]
   exact True.intro))

end FormalEVM.IR.Auto.FrameProof
