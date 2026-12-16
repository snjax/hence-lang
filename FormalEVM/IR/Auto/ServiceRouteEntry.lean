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

def Hop.valid (r : Hop) (d : Snapshot) := fits r.reader.types d.input ∧ r.reader.extra d
def Hop.stack (r : Hop) (d : Snapshot) := [r.target d,r.recipient d]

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

def Hop.arrival (r : Hop) (find : Nat) (p : Process) : Process :=
  let d := snapshot p
  let dst : EVM.Frame := if r.lookup then ⟨find,[r.target d,r.resume,r.recipient d],[]⟩
    else ⟨r.resume,r.stack d,[]⟩
  next (Gate.acquire p) (if r.lookup then 17 else 11) dst (Gate.acquire p).journal

theorem Hop.held (r : Hop) (find : Nat) (p : Process) :
    Gate.locked (r.arrival find p).journal p.env.owner := Gate.acquired p

/-- TSTORE in a static frame is exceptional. The cost to the next
    continuation includes the actual jump, with its saved return site. -/
def Hop.proceed (r : Hop) (find : Nat) (j : State) (p : Process) : Option World.Execution.Outcome :=
  if p.env.readOnly then some ⟨j,.exception,0,p.observations⟩
  else if p.env.gas < 105 + (if r.lookup then 17 else 11) then some ⟨j,.exception,0,p.observations⟩
  else eval j (r.arrival find p)

theorem EntryPath.eval {p : Process} (path : EntryPath r code reject find)
    (img : image p = code) (cpu : p.cpu = ⟨r.reader.finish,r.stack (snapshot p),[]⟩)
    (j : State) : eval j p = r.proceed find j p := by
  have lock : Gate.Acquire (image p) p.cpu.pc := by rw [img,cpu]; exact path.acquire
  have room : p.cpu.stack.length ≤ 1022 := by rw [cpu]; exact (by decide : 2 ≤ 1022)
  unfold Hop.proceed
  split
  · exact lock.static room (by assumption) j
  next write =>
    have trace : Gate.Linear p (105 + (if r.lookup then 17 else 11)) (r.arrival find p) := by
      refine (lock.path_rw room (Bool.eq_false_iff.mpr write)).trans ?_
      apply path.jump (snapshot p) (Gate.acquire p) img rfl
      change {p.cpu with pc := p.cpu.pc+4} = _
      rw [cpu]
      rfl
    by_cases short : p.env.gas < 105 + (if r.lookup then 17 else 11)
    · rw [ite_eq_left short]
      exact trace.low short j
    · rw [ite_eq_right short]
      exact trace.paid (Nat.le_of_not_lt short) j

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
