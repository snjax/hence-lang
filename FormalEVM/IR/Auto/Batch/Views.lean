import FormalEVM.IR.Auto.Batch.Total
import FormalEVM.IR.Auto.Batch.Replay
import FormalEVM.IR.Auto.InferReads
import FormalEVM.IR.Auto.ProjectionWidths
import FormalEVM.IR.Auto.Offset
import FormalEVM.IR.Checked.Dispatch

/-! One compositional proof for any Fixed API made of storage views.
The emitter supplies a proposed plan, row locations, and traces. The
theorem checks them against the original constructor, methods and encoder. -/
namespace FormalEVM.IR.Auto.Batch.Views
open EVM DSL.Fixed Coverage Timed Surface FrameProof
variable {σ : Type} {init rt : Bytes} {plan : Plan} {ctor : Constructor σ}
    {encode : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {ds : List (Endpoint σ)} {layout : List (FieldRead σ)}
    {rows : List FixedEntry.Row} {labels tags : List Nat} {ts : List WP.Trace}

/-- Rewrite tags on a symbolic list before unfolding concrete Keccak calls. -/
theorem wireSizes {ds : List (Endpoint σ)} {tags : List Nat} {rows : List FixedEntry.Row}
    (wired : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (same : (tags.zip (ds.map (fun d => d.header.size))).Perm (rows.map FixedEntry.wire)) :
    ((ds.map Endpoint.header).map FixedEntry.shape).Perm (rows.map FixedEntry.wire) := by
  simp only [List.map_map, Function.comp_def, FixedEntry.shape]
  rw [← List.zip_map' (f := fun d : Endpoint σ => FixedEntry.tag d.header)
    (g := fun d => d.header.size), wired]
  exact same

def groups (ds : List (Endpoint σ)) (layout : List (FieldRead σ)) : List (Group σ) :=
  [⟨List.range ds.length,.getter layout⟩]

def ready (encode : σ → List Nat) (inv : σ → Prop) (a : σ) (s : Storage.State) :=
  Fits encode a s ∧ s.Valid ∧ inv a

theorem preserves (layout : List (FieldRead σ)) (P : σ → Prop) :
    Invariant P (layout.map FieldRead.endpoint) := by
  intro d mem
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp mem
  unfold FieldRead.endpoint
  split <;> exact Preserves.query

theorem certify
    (install : Verified init rt plan ctor encode inv)
    (entries : FixedEntry.Checked rt router (ds.map Endpoint.header) rows)
    (scan : jumpdests rt = labels)
    (paths : Surface.check rt router labels layout tags ts = true)
    (trace : semantics layout ts)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (bind : layout.map FieldRead.endpoint = ds)
    (project : Projection layout encode)
    (narrow : ∀ a, inv a → Narrow layout a)
    (size : ∀ a, (encode a).length ≤ modulus)
    (width : ∀ a b, (encode a).length = (encode b).length) :
    Certified init rt plan ctor encode inv router [] ds (groups ds layout) (ready encode inv) := by
  have views : Surface.Views rt router layout ds :=
    Surface.link (offset := 0) entries scan paths trace wire bind
  have complete : Complete rt router encode [] ds (groups ds layout) :=
    verify entries (by simp [groups]) ⟨fun d h => views d (pick_subset _ h), trivial⟩
  have kept (P : σ → Prop) : Invariant P ds := bind ▸ preserves layout P
  exact ⟨install,complete,
    .cons (fun a _ h => (project.represents_iff h.1 h.2.1 (size a)).mpr (narrow a h.2.2)) .nil,
    .ofBounds Iff.rfl size (kept inv) (fun d mem a c xs h _ => kept _ d mem a c xs h),
    fun h eq ok => ⟨eq,ok,h⟩,width⟩

end FormalEVM.IR.Auto.Batch.Views
