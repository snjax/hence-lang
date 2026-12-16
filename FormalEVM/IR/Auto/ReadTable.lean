import FormalEVM.IR.Auto.Reads

namespace FormalEVM.IR.Auto.Surface
open EVM DSL.Fixed WP
set_option maxHeartbeats 1400000

variable {guarded : Bool} {σ : Type} {c : Bytes} {p : Bucket.Plan} {hs : List Header} {rows : List FixedEntry.Row}
  {d : Endpoint σ} {m : Bucket.Method} {s : Storage.State}
  {i : Input} {layout rs : List (FieldRead σ)} {labels tags : List Nat} {ts : List Trace}

def checkAt (guarded : Bool) (c : Bytes) (p : Bucket.Plan) (labels : List Nat) :
    List (FieldRead σ) → List Nat → List Trace → Bool
  | [], [], [] => true
  | r::rs, tag::tags, t::ts =>
    let size := r.endpoint.header.size
    p.methods.any (fun m => decide (m.tag = tag) &&
      Bucket.gate c m.pc size (GatedBucket.rejectPC p guarded) &&
      t.check c labels (Bucket.body m.pc size)) &&
    checkAt guarded c p labels rs tags ts
  | _, _, _ => false

abbrev check {σ : Type} := @checkAt σ true

def semantics : List (FieldRead σ) → List Trace → Prop
  | [], [] => True
  | r::rs, t::ts => Implements r t ∧ semantics rs ts
  | _, _ => False

/-- Universal scope over a specified set of endpoints. A permutation of the
actual bytecode dispatch table has no effect on the correspondence. -/
def Views (c : Bytes) (p : Bucket.Plan) (layout : List (FieldRead σ)) (ds : List (Endpoint σ)) (guarded : Bool := true) :=
  ∀ d ∈ ds, View c p d (Represents layout) guarded

theorem checked (ok : FixedEntry.Checked c p hs rows guarded) (scan : jumpdests c = labels)
    (bytes : checkAt guarded c p labels rs tags ts = true) (lifted : semantics rs ts)
    (member : rs ⊆ layout) (known : rs.map (fun r => r.endpoint.header) ⊆ hs)
    (wire : rs.map (fun r => FixedEntry.tag r.endpoint.header) = tags) :
    Views c p layout (rs.map FieldRead.endpoint) guarded := by
  subst tags
  induction rs generalizing ts with
  | nil => simp [Views]
  | cons r rs ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      simp only [List.map_cons,checkAt,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at bytes
      obtain ⟨⟨m,mem,⟨tag,gate⟩,trace⟩,rest⟩ := bytes
      obtain ⟨realized,tail⟩ := lifted
      intro d hd
      rcases List.mem_cons.mp hd with rfl|later
      · apply certify ok (known (by simp)) mem tag gate
        intro a s ctx e i rep path
        have post := agrees (i := i) (ctx := ctx) (member (List.mem_cons_self)) rep
        exact Trace.sound scan trace path (realized (words i) i e s _ post)
      · exact ih (bytes := rest) tail (fun _ h => member (List.mem_cons_of_mem _ h))
          (fun _ h => known (List.mem_cons_of_mem _ h)) _ later

/-- One theorem for a whole suffix of the published interface. The caller
has to identify the projection with the genuine DSL endpoints by equality. -/
theorem link {ds : List (Endpoint σ)} {offset : Nat}
    (ok : FixedEntry.Checked c p (ds.map Endpoint.header) rows guarded)
    (scan : jumpdests c = labels)
    (bytes : checkAt guarded c p labels layout (tags.drop offset) ts = true)
    (lifted : semantics layout ts)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (bind : layout.map FieldRead.endpoint = ds.drop offset) :
    Views c p layout (ds.drop offset) guarded := by
  rw [← bind]
  refine checked ok scan bytes lifted (fun _ h => h) ?_ ?_
  · change layout.map (Endpoint.header ∘ FieldRead.endpoint) ⊆ _
    rw [← List.map_map,bind]
    exact List.map_subset _ (List.drop_subset _ _)
  · change layout.map ((fun d => FixedEntry.tag d.header) ∘ FieldRead.endpoint) = _
    rw [← List.map_map,bind,← wire,List.map_drop]


theorem bindMaps {α β γ δ ε : Type} {xs : List α} {ys : List β} {zs : List γ}
    {tag : β → δ} {id : γ → δ} {key : ε → γ} {get : α → ε}
    (wired : ys.map tag = zs.map id)
    (same : (xs.map get).map key = zs) :
    xs.map (fun x => id (key (get x))) = ys.map tag := by
  rw [wired, ← same, List.map_map, List.map_map]
  rfl

/-- Normalize the expected result into a branch tree once. Keeping the
symbolic calldata word intact avoids repeated reduction of its 32 bytes. -/
def ReadTree (r : FieldRead σ) (s : Storage.State) (x : Nat) (Q : Post) : Prop :=
  match r.count with
  | none => fetch s Q r.slot
  | some n =>
    let k := if r.slot = 0 then x else (r.slot+x)%modulus
    (flag (flag (x < n) = 0) = 0 → fetch s Q k) ∧
    (flag (flag (x < n) = 0) ≠ 0 → Q true [] s)

theorem normalize {x : Nat} {r : FieldRead σ} {Q : Post} (h : wanted r s x Q)
    (fit : r.slot+r.count.getD 0 ≤ modulus) : ReadTree r s x Q := by
  cases r with
  | mk name slot kind count get =>
    cases count with
    | none => exact h
    | some n =>
      dsimp only [ReadTree]
      by_cases zero : slot = 0
      · rw [ite_eq_left zero]
        simpa only [zero,Nat.zero_add] using bounded (n:=n) (base:=slot) (x:=x) (s:=s) (Q:=Q) h
      rw [ite_eq_right zero]
      exact shifted (n:=n) (base:=slot) (x:=x) (s:=s) (Q:=Q) fit h

/-- For a power-of-two range, discarding the low bits tests the whole
bound. In particular address indexing needs no 21-byte limit literal. -/
theorem normalizeShift {x : Nat} {r : FieldRead σ} {Q : Post}
    (h : wanted r s x Q) (fit : r.slot+r.count.getD 0 ≤ modulus)
    (power : r.count = some (2 ^ (r.count.getD 0).log2)) :
    let k := if r.slot = 0 then x else (r.slot+x)%modulus
    (x >>> (r.count.getD 0).log2 = 0 → fetch s Q k) ∧
    (x >>> (r.count.getD 0).log2 ≠ 0 → Q true [] s) := by
  have norm := normalize h fit
  unfold ReadTree at norm
  generalize (r.count.getD 0).log2 = bits at power ⊢
  rw [power] at norm
  have bound : x >>> bits = 0 ↔ x < 2^bits := by
    simp [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]
  by_cases ok : x < 2^bits <;> simpa [flag, ne_eq, bound, ok] using norm

theorem addRead {r : FieldRead σ} {t : Trace} (head : Implements r t)
    (tail : semantics rs ts) : semantics (r::rs) (t::ts) := ⟨head,tail⟩

macro "replay_reads" : tactic => `(tactic|
  (repeat
    apply addRead
    · intro data i e s Q h
      first
      | exact normalize h (by decide +kernel)
      | exact normalizeShift h (by decide +kernel) (by decide +kernel)
   exact True.intro))

end FormalEVM.IR.Auto.Surface
