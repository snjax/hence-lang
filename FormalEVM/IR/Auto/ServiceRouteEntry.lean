import FormalEVM.IR.Auto.ServiceAdmissionPath
import FormalEVM.IR.Auto.ServiceRoutes

/-! Lift every generated routed exchange to World.run through its first
    jump under the lock. Lookup calls save a resume address for the registry,
    while direct calls jump to the shared guards with the peer on the stack. -/
namespace FormalEVM.IR.Auto.ServiceRoutes
open DSL.Service EVM World.Execution ServiceReplay
open FormalEVM.World hiding Bytes

variable {raw : List Nat} {deps : Imports} {code : Bytes} {q : Bucket.Plan}
  {ts : Targets} {receiver find query collect reject : Nat} {hs : List Header} {rs : List Decoder}
  {hops : List Hop} {sites : Sites} {settlements : Settlements} {r : Hop}

theorem Certificate.binding
    (c : Certificate raw deps code q ts receiver hs rs hops find sites query collect settlements)
    {p : Program} (src : Translation raw deps p) (mem : r ∈ hops) :
    r.endpoint ∈ p.endpoints ∧
      hs.any (fun h => h.name == r.endpoint.name && h.body == r.reader.start && h.before.isNone) = true := by
  have routes := c.parsed
  unfold linked at routes
  rw [translated src] at routes
  have binding := List.all_eq_true.mp (Bool.and_eq_true_iff.mp routes).2 r mem
  obtain ⟨matched,start⟩ := Bool.and_eq_true_iff.mp binding
  obtain ⟨e,method,checks⟩ := List.any_eq_true.mp matched
  have entry : r.endpoint ∈ p.endpoints := by
    unfold Hop.matchesEntry at checks
    simp only [Id.run, pure] at checks
    split at checks <;> try contradiction
    obtain ⟨name,inputs,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp checks).1
    apply List.mem_append_right
    apply List.mem_map.mpr
    exact ⟨e,method,by simp [Hop.endpoint,Entry.canonical,DSL.Exchange.Full.Route.Build.entry,name,inputs]⟩
  exact ⟨entry,start⟩

theorem Certificate.named
    (c : Certificate raw deps code q ts receiver hs rs hops find sites query collect settlements)
    {p : Program} (src : Translation raw deps p) (mem : r ∈ hops) (d : Snapshot)
    (hit : Region.sig d.input = ServiceRoute.tag r.endpoint) :
    ∃ h ∈ hs, h.matchesSource p ts r.endpoint = true ∧ h.before = none ∧
      CheckedPath code d ⟨5,[],[]⟩ (h.accepts d = true ∧ r.valid d)
        r.reader.finish (GatedBucket.rejectPC q) (r.stack d) := by
  obtain ⟨entry,start⟩ := c.binding src mem
  exact c.decoded.admission.checked src entry (body := r.reader.start) start d hit
    ((c.paths r mem).check d)

structure Execution (raw : List Nat) (deps : Imports) (code : Bytes)
    (q : Bucket.Plan) (ts : Targets) (receiver : Nat) (hs : List Header) (rs : List Decoder)
    (hops : List Hop) (find : Nat) (sites : Sites)
    (query collect : Nat) (settlements : Settlements) : Prop extends
    Certificate raw deps code q ts receiver hs rs hops find sites query collect settlements where
  methods : ∀ {p}, Translation raw deps p → ∀ r ∈ hops, ∀ (j : State) (f : World.Frame),
    j.ledger.code f.codeAt = code → World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = ServiceRoute.tag r.endpoint →
    ∃ h ∈ hs, h.matchesSource p ts r.endpoint = true ∧ h.before = none ∧
      let d := snapshot (start j f)
      Entered j f (h.accepts d = true ∧ r.valid d) (fun g =>
        r.proceed find j (atEntry j f g r.reader.finish (r.stack d)))

theorem Certificate.execution
    (c : Certificate raw deps code q ts receiver hs rs hops find sites query collect settlements) :
    Execution raw deps code q ts receiver hs rs hops find sites query collect settlements := by
  refine ⟨c,?_⟩
  intro p src r mem j f img native hit
  obtain ⟨h,mh,good,early,path⟩ := c.named src mem (snapshot (start j f)) hit
  exact ⟨h,mh,good,early,path.enter (GatedBucket.installed c.decoded.admission.router.checked)
    img native _ (fun g => (c.paths r mem).eval
      (p := atEntry j f g r.reader.finish (r.stack (snapshot (start j f)))) img rfl j)⟩

end FormalEVM.IR.Auto.ServiceRoutes
