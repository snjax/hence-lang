import FormalEVM.IR.Auto.Batch.Views
import FormalEVM.IR.Auto.UpdateReplay

/-! The entry table may interleave updates and views in any order. Both
families must be checked on the same deployed image and the indices must
partition the actual method list, including methods with unused results. -/
namespace FormalEVM.IR.Auto.Batch.Local
open EVM DSL.Fixed Coverage Timed Surface FrameProof
variable {σ : Type} {init rt : Bytes} {plan : Plan} {ctor : Constructor σ}
    {encode : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {ds : List (Endpoint σ)} {layout : List (FieldRead σ)} {events : List Event}
    {rows : List FixedEntry.Row} {labels tags reads writes : List Nat} {ts : List WP.Trace}

def writer (typed : Bool) (inv : σ → Prop) : Mode σ :=
  if typed then .acknowledged inv else .guarded inv

def groups (encode : σ → List Nat) (inv : σ → Prop)
    (layout : List (FieldRead σ)) (reads writes : List Nat)
    (typed : Bool := false) : List (Group σ) :=
  [⟨reads,.getter layout⟩,⟨writes,writer typed (fun a => Words encode a ∧ inv a)⟩]

theorem readSet {guarded : Bool}
    (entries : FixedEntry.Checked rt router (ds.map Endpoint.header) rows guarded)
    (scan : jumpdests rt = labels)
    (paths : Surface.checkAt guarded rt router labels layout (pick tags reads) ts = true)
    (trace : semantics layout ts)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (bind : layout.map FieldRead.endpoint = pick ds reads) :
    Surface.Views rt router layout (pick ds reads) guarded := by
  rw [← bind]
  refine Surface.checked entries scan paths trace (fun _ h => h) ?_ ?_
  · change layout.map (Endpoint.header ∘ FieldRead.endpoint) ⊆ _
    rw [← List.map_map,bind]
    exact List.map_subset _ (pick_subset ds)
  · change layout.map ((fun d => FixedEntry.tag d.header) ∘ FieldRead.endpoint) = _
    rw [← List.map_map,bind,← wire,pick_map]

theorem stableAnd {P Q : σ → Prop} (left : DSL.Fixed.Stable P ds)
    (right : DSL.Fixed.Stable Q ds) : DSL.Fixed.Stable (fun a => P a ∧ Q a) ds :=
  fun d mem a c xs ok canon => DSL.Fixed.Flow.All.combine
    (left d mem a c xs ok.1 canon) (right d mem a c xs ok.2 canon) (fun _ l r => ⟨l,r⟩)

theorem certify {typed : Bool}
    (install : Verified init rt plan ctor encode inv)
    (entries : FixedEntry.Checked rt router (ds.map Endpoint.header) rows)
    (partition : (reads ++ writes).Perm (List.range ds.length))
    (queries : Surface.Views rt router layout (pick ds reads))
    (updates : (pick ds writes).length = writes.length ∧
       ∀ d ∈ pick ds writes, Coverage.Linked rt router encode events
         (writer typed (fun a => Words encode a ∧ inv a)) d)
    (project : Projection layout encode)
    (narrow : ∀ a, inv a → Narrow layout a)
    (size : ∀ a, (encode a).length ≤ modulus)
    (width : ∀ a b, (encode a).length = (encode b).length)
    (preserve : DSL.Fixed.Stable inv ds)
    (bounded : DSL.Fixed.Stable (Words encode) ds) :
    Certified init rt plan ctor encode inv router events ds (groups encode inv layout reads writes typed)
      (Views.ready encode inv) := by
  have all : Complete rt router encode events ds (groups encode inv layout reads writes typed) :=
    verify entries (by simpa [groups] using partition) ⟨queries,updates.2,trivial⟩
  have supply : ∀ a s, Views.ready encode inv a s →
      (writer typed (fun a => Words encode a ∧ inv a)).pre encode a s := by
    cases typed <;> exact fun a _ h => ⟨h.1,h.1.words h.2.1 (size a),h.2.2⟩
  exact ⟨install,all,
    .cons (fun a _ h => (project.represents_iff h.1 h.2.1 (size a)).mpr (narrow a h.2.2))
      (.cons supply .nil),
    .ofStable Iff.rfl size preserve bounded,
    fun h eq ok => ⟨eq,ok,h⟩,width⟩

end FormalEVM.IR.Auto.Batch.Local
