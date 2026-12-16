import FormalEVM.IR.Auto.Batch.Local
import FormalEVM.IR.Auto.ExternalLifetime

/-! A single deployment, router and storage relation for getters, guarded
updates and methods with external reads or writes. The partition covers every source
index exactly once. `Certified.totalWithPeers` also requires support for
the actual nested executions in the installed world. -/
namespace FormalEVM.IR.Auto.Batch.Mixed
open EVM DSL.Fixed Coverage Timed Surface FrameProof

variable {σ : Type} {init rt : Bytes} {plan : Plan} {ctor : Constructor σ}
    {encode : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {ds : List (Endpoint σ)} {layout : List (FieldRead σ)} {events : List Event}
    {rows : List FixedEntry.Row} {reads writes remoteIds sends : List Nat}

def writer (typed : Bool) (inv : σ → Prop) : Mode σ :=
  if typed then .acknowledged inv else .guarded inv

def groups (encode : σ → List Nat) (inv : σ → Prop)
    (layout : List (FieldRead σ)) (reads writes remoteIds sends : List Nat)
    (typed : Bool := false) : List (Group σ) :=
  [⟨reads,.getter layout⟩,
   ⟨writes,writer typed (fun a => Words encode a ∧ inv a)⟩,
   ⟨remoteIds,.remote (fun a => Words encode a ∧ inv a)⟩,
   ⟨sends,.sequence (fun a => Words encode a ∧ inv a)⟩]

/-- The local and external groups need the same storage obligations whether
they cover the whole ABI or are composed with additional proof modes. -/
theorem regular {guarded : Bool} {typed : Bool}
    (queries : Surface.Views rt router layout (pick ds reads) guarded)
    (updates : (pick ds writes).length = writes.length ∧
       ∀ d ∈ pick ds writes, Coverage.Linked rt router encode events
         (writer typed (fun a => Words encode a ∧ inv a)) d guarded)
    (remotes : (pick ds remoteIds).length = remoteIds.length ∧
       ∀ d ∈ pick ds remoteIds, Remote.Linked rt router
         (Eventful.Ready (fun a => Words encode a ∧ inv a) encode) encode d)
    (calls : (pick ds sends).length = sends.length ∧
       ∀ d ∈ pick ds sends, Remote.Sequence.Linked rt router
         (Eventful.Ready (fun a => Words encode a ∧ inv a) encode) encode d)
    (project : Projection layout encode)
    (narrow : ∀ a, inv a → Narrow layout a)
    (size : ∀ a, (encode a).length ≤ modulus) :
    Coverage.Proofs rt router encode events ds
        (groups encode inv layout reads writes remoteIds sends typed) guarded ∧
      Supplied (Views.ready encode inv) encode
        (groups encode inv layout reads writes remoteIds sends typed) := by
  have supply : ∀ a s, Views.ready encode inv a s →
      Eventful.Ready (fun a => Words encode a ∧ inv a) encode a s :=
    fun a _ h => ⟨h.1,h.1.words h.2.1 (size a),h.2.2⟩
  have localSupply : ∀ a s, Views.ready encode inv a s →
      (writer typed (fun a => Words encode a ∧ inv a)).pre encode a s := by
    cases typed <;> exact supply
  exact ⟨⟨queries,updates.2,remotes.2,calls.2,trivial⟩,
    .cons (fun a _ h => (project.represents_iff h.1 h.2.1 (size a)).mpr (narrow a h.2.2))
      (.cons localSupply (.cons supply (.cons supply .nil)))⟩

theorem certify {typed : Bool}
    (install : Verified init rt plan ctor encode inv)
    (entries : FixedEntry.Checked rt router (ds.map Endpoint.header) rows)
    (partition : (reads ++ writes ++ remoteIds ++ sends).Perm (List.range ds.length))
    (queries : Surface.Views rt router layout (pick ds reads))
    (updates : (pick ds writes).length = writes.length ∧
       ∀ d ∈ pick ds writes, Coverage.Linked rt router encode events
         (writer typed (fun a => Words encode a ∧ inv a)) d)
    (remotes : (pick ds remoteIds).length = remoteIds.length ∧
       ∀ d ∈ pick ds remoteIds, Remote.Linked rt router
         (Eventful.Ready (fun a => Words encode a ∧ inv a) encode) encode d)
    (calls : (pick ds sends).length = sends.length ∧
       ∀ d ∈ pick ds sends, Remote.Sequence.Linked rt router
         (Eventful.Ready (fun a => Words encode a ∧ inv a) encode) encode d)
    (project : Projection layout encode)
    (narrow : ∀ a, inv a → Narrow layout a)
    (size : ∀ a, (encode a).length ≤ modulus)
    (width : ∀ a b, (encode a).length = (encode b).length)
    (preserve : DSL.Fixed.Stable inv ds)
    (bounded : DSL.Fixed.Stable (Words encode) ds) :
    Certified init rt plan ctor encode inv router events ds
      (groups encode inv layout reads writes remoteIds sends typed) (Views.ready encode inv) := by
  obtain ⟨proofs,supplied⟩ := regular queries updates remotes calls project narrow size
  have all : Complete rt router encode events ds (groups encode inv layout reads writes remoteIds sends typed) :=
    verify entries (by simpa [groups] using partition) proofs
  exact ⟨install,all,supplied,
    .ofStable Iff.rfl size preserve bounded,
    fun h eq ok => ⟨eq,ok,h⟩,width⟩

end FormalEVM.IR.Auto.Batch.Mixed
