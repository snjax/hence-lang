import FormalEVM.IR.Auto.Batch.Catalog
import FormalEVM.IR.Auto.Batch.Views

/-! Use the same read traces as the Fixed compiler, even for peers with other,
unrelated methods. The external world may contain arbitrary storage. A view
certificate conditioned on the peer's own state invariant would not suffice. -/
namespace FormalEVM.IR.Auto.Batch.Local
open EVM DSL.Fixed Surface FrameProof World.Execution

variable {σ : Type} {rt : Bytes} {router : Bucket.Plan} {rows : List FixedEntry.Row}
    {hs methods : List Header} {labels tags reads : List Nat} {ts : List WP.Trace}
    {layout : List (FieldRead σ)} {ds : List (Endpoint σ)}

/-- Forget the value postcondition when replaying the lifted body. This only
proves existence of the concrete outcome, including exceptional halts. -/
private theorem getterRuns {m : Bucket.Method} {r : FieldRead σ} {t : WP.Trace}
    (entries : FixedEntry.Checked rt router hs rows) (scan : jumpdests rt = labels)
    (header : r.endpoint.header ∈ hs) (member : m ∈ router.methods)
    (tag : m.tag = FixedEntry.tag r.endpoint.header)
    (gate : Bucket.gate rt m.pc r.endpoint.header.size (GatedBucket.rejectPC router) = true)
    (path : t.check rt labels (Bucket.body m.pc r.endpoint.header.size) = true)
    (proof : Surface.Implements r t)
    {j : State} {f : World.Frame} (img : j.ledger.code f.codeAt = rt)
    (native : World.Calls.precompile f.codeAt = false)
    (hit : Region.sig (World.Pure.input f) = FixedEntry.tag r.endpoint.header) :
    ∃ out, World.Execution.run j f = some out := by
  have installed := GatedBucket.installed entries.router
  by_cases busy : Gate.locked j f.owner
  · exact ⟨_,(show Gate.Installed (j.ledger.code f.codeAt) _ from img.symm ▸ installed).run_locked native busy⟩
  have free : j.ledger.state.transient f.owner 0 = 0 := Classical.byContradiction busy
  by_cases allow : Region.allowed r.endpoint.header.size (World.Pure.input f)
  · have prefixRun := Surface.enter entries member gate (hit.trans tag.symm) allow
      (context j f) (project j f.owner)
    have any : wanted r (project j f.owner) (WP.words (World.Pure.input f) 4) (fun _ _ _ => True) := by
      unfold wanted
      cases r.count <;> simp [Surface.fetch]
    obtain ⟨_,_,_,_,_,done⟩ := WP.Trace.sound scan path prefixRun
      (proof (WP.words (World.Pure.input f)) _ _ _ _ any)
    obtain ⟨_,_,_,_,all⟩ := installed.tariff img native free done
    exact ⟨_,all f.gas⟩
  · rw [entries.malformed img native free header hit allow]
    split <;> exact ⟨_,rfl⟩

private theorem dispatchGetters
    (entries : FixedEntry.Checked rt router hs rows) (scan : jumpdests rt = labels)
    (paths : Surface.check rt router labels layout tags ts = true)
    (trace : semantics layout ts)
    (known : layout.map (fun r => r.endpoint.header) ⊆ hs)
    (wire : layout.map (fun r => FixedEntry.tag r.endpoint.header) = tags)
    {j : State} {f : World.Frame} (img : j.ledger.code f.codeAt = rt)
    (native : World.Calls.precompile f.codeAt = false)
    {h : Header} (used : h ∈ layout.map (fun r => r.endpoint.header))
    (hit : Region.sig (World.Pure.input f) = FixedEntry.tag h) :
    ∃ out, World.Execution.run j f = some out := by
  subst tags
  induction layout generalizing ts with
  | nil => simp at used
  | cons r rs ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      simp only [List.map_cons,Surface.check,Surface.checkAt,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at paths
      obtain ⟨⟨m,mem,⟨tag,gate⟩,path⟩,rest⟩ := paths
      obtain ⟨realized,tail⟩ := trace
      rcases List.mem_cons.mp used with rfl|later
      · exact getterRuns entries scan (known List.mem_cons_self) mem tag gate path realized img native hit
      · exact ih (paths := rest) tail (fun _ h => known (List.mem_cons_of_mem _ h)) later

/-- A client can use any subset of the checked getter headers, irrespective of
the order and presence of updates in the peer's actual dispatch table. -/
theorem serveGetters
    (entries : FixedEntry.Checked rt router (ds.map Endpoint.header) rows)
    (scan : jumpdests rt = labels)
    (paths : Surface.check rt router labels layout (pick tags reads) ts = true)
    (trace : semantics layout ts)
    (wire : ds.map (fun d => FixedEntry.tag d.header) = tags)
    (bind : layout.map FieldRead.endpoint = pick ds reads)
    (uses : methods ⊆ (pick ds reads).map Endpoint.header) :
    Remote.Local.Serves methods rt := by
  intro images addr caller req native loaded target used j f child
  have called : f.codeAt = addr := Fin.ext (child.target.symm.trans target)
  have hit : Region.sig (World.Pure.input f) = FixedEntry.tag req.method := by
    simp only [FixedEntry.tag,Region.sig,World.Pure.input,child.abi,Remote.calldata,
      Proof.Inline.read_prefix,read_write]
    exact Nat.mod_eq_of_lt (methodID_lt _)
  refine dispatchGetters entries scan paths trace ?_ ?_ ?_ ?_ ?_ hit
  · change layout.map (Endpoint.header ∘ FieldRead.endpoint) ⊆ _
    rw [← List.map_map,bind]
    exact List.map_subset _ (pick_subset ds)
  · change layout.map ((fun d => FixedEntry.tag d.header) ∘ FieldRead.endpoint) = _
    rw [← List.map_map,bind,← wire,pick_map]
  · rw [child.imagesEq,called,loaded]
  · rw [called,native]
  · change req.method ∈ layout.map (Endpoint.header ∘ FieldRead.endpoint)
    rw [← List.map_map,bind]
    exact uses used

end FormalEVM.IR.Auto.Batch.Local
