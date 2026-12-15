import FormalEVM.IR.Auto.ServiceAdmissionPath
import FormalEVM.IR.Auto.ServiceTrades

/-! Join a generated trade guard to an actual dispatch, rejection or external
    call. The same interface works for the empty call and the named routes. -/
namespace FormalEVM.IR.Auto.ServiceTrades
open DSL.Service EVM World.Execution ServiceReplay

variable {raw : List Nat} {deps : Imports} {code : Bytes} {q : Bucket.Plan}
  {ts : Targets} {receiver query : Nat} {hs : List Header} {rs : List Route}
  {locks : ServiceReserve.Sites} {r : Route} {p : Program}

def Route.endpoint (r : Route) : Endpoint :=
  let e := {DSL.Exchange.Full.Trade.Build.entry r.order r.strict with name := r.name}
  ⟨e.name,e.canonical,e.inputs⟩

theorem Certificate.named (c : Certificate raw deps code q ts receiver hs rs query locks)
    (src : Translation raw deps p) (mem : r ∈ rs) (d : Snapshot)
    (hit : Region.sig d.input = ServiceRoute.tag r.endpoint) :
    ∃ h ∈ hs, h.matchesSource p ts r.endpoint = true ∧ h.before = none ∧
      CheckedPath code d ⟨5,[],[]⟩ (h.accepts d = true ∧ r.valid d)
        (r.site locks).acquire (GatedBucket.rejectPC q) (r.stack d) := by
  have routes := c.parsed
  unfold linked at routes
  rw [translated src] at routes
  have binding := List.all_eq_true.mp (Bool.and_eq_true_iff.mp routes).2 r mem
  obtain ⟨matched,start⟩ := Bool.and_eq_true_iff.mp binding
  obtain ⟨e,method,checks⟩ := List.any_eq_true.mp matched
  have entry : r.endpoint ∈ p.endpoints := by
    unfold Route.matchesEntry at checks
    simp only [Id.run, pure] at checks
    split at checks <;> try contradiction
    split at checks <;> try contradiction
    obtain ⟨name,inputs,_⟩ := of_decide_eq_true checks
    apply List.mem_append_right
    apply List.mem_map.mpr
    exact ⟨e,method,by simp [Route.endpoint,Entry.canonical,name,inputs]⟩
  have site := eq_of_beq (List.all_eq_true.mp c.connected r mem)
  exact c.admitted.checked src entry (body := r.start) start d hit
    (by rw [←site]; exact c.paths r mem d)

theorem Certificate.empty (c : Certificate raw deps code q ts receiver hs rs query locks)
    (d : Snapshot) (zero : d.input.data = []) :
    CheckedPath code d ⟨5,[],[]⟩ (0 < d.input.value) (locks .ethToToken .input).acquire
      (GatedBucket.rejectPC q) [1,d.caller] := by
  have router := c.admitted.router
  exact CheckedPath.step (ReadPath.pure (GatedBucket.empty router.checked router.enabled
    (by simp [zero]))) (c.receive d _)


open FormalEVM.World hiding Bytes
set_option maxRecDepth 10000
open scoped Classical
variable {j : State} {f : World.Frame} {token : Address} {ok : Prop}
  {s : ServiceReserve.Site} {reject : Nat} {stack : List Nat}

def atLock (j : State) (f : World.Frame) (s : ServiceReserve.Site) (gas : Nat)
    (stack : List Nat) : Process :=
  atEntry j f gas s.acquire stack

/-- Only the amount spent reaching a lock or a refusal varies with layout.
    The complete stack at the lock and the actual external call are fixed. -/
noncomputable def ToQuery (j : State) (f : World.Frame) (token : Address) (query : Nat)
    (s : ServiceReserve.Site) (stack : List Nat) (ok : Prop) : Prop :=
  Entered j f ok fun gas =>
    ServiceReserve.outcome j (atLock j f s gas stack) token query s stack.head! stack.tail

theorem CheckedPath.interact
    (path : CheckedPath code (snapshot (start j f)) ⟨5,[],[]⟩ ok s.acquire reject stack)
    (site : ServiceReserve.Checked code query reject s)
    (img : j.ledger.code f.codeAt = code) (native : World.Calls.precompile f.codeAt = false)
    (asset : (project j f.owner).current 0 = token.val)
    (size : 1 ≤ stack.length ∧ stack.length ≤ 1017) :
    ToQuery j f token query s stack ok := by
  refine path.enter site.gate img native
    (fun g => ServiceReserve.outcome j (atLock j f s g stack) token query s stack.head! stack.tail) ?_
  intro g
  cases stack with
  | nil => simp at size
  | cons x xs =>
    simp only [List.length_cons] at size
    exact site.eval (p := atLock j f s g (x::xs)) (x := x) (xs := xs) img rfl asset
      (by change xs.length ≤ 1016; omega) j

structure Execution (raw : List Nat) (deps : Imports) (code : Bytes)
    (q : Bucket.Plan) (ts : Targets) (receiver : Nat) (hs : List Header) (rs : List Route)
    (query : Nat) (locks : ServiceReserve.Sites) : Prop extends
    Certificate raw deps code q ts receiver hs rs query locks where
  methods : ∀ {p}, Translation raw deps p → ∀ r ∈ rs, ∀ (j : State) (f : World.Frame) (token : Address),
    j.ledger.code f.codeAt = code → World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = ServiceRoute.tag r.endpoint →
    (project j f.owner).current 0 = token.val →
    ∃ h ∈ hs, h.matchesSource p ts r.endpoint = true ∧
      let d := snapshot (start j f)
      ToQuery j f token query (r.site locks) (r.stack d) (h.accepts d = true ∧ r.valid d)
  fallback : ∀ (j : State) (f : World.Frame) (token : Address),
    j.ledger.code f.codeAt = code → World.Calls.precompile f.codeAt = false →
    (World.Pure.input f).data = [] → (project j f.owner).current 0 = token.val →
    let d := snapshot (start j f)
    ToQuery j f token query (locks .ethToToken .input) [1,d.caller] (0 < d.input.value)

theorem Certificate.execution (c : Certificate raw deps code q ts receiver hs rs query locks) :
    Execution raw deps code q ts receiver hs rs query locks := by
  refine ⟨c,?_,?_⟩
  · intro p src r mem j f token img native hit asset
    obtain ⟨h,mh,good,_,path⟩ := c.named src mem (snapshot (start j f)) hit
    exact ⟨h,mh,good,CheckedPath.interact path (c.reserves.site _ _) img native asset
      (by unfold Route.stack; dsimp only; split <;> simp)⟩
  · intro j f token img native zero asset
    exact CheckedPath.interact (c.empty (snapshot (start j f)) zero) (c.reserves.site _ _) img native asset (by simp)

end FormalEVM.IR.Auto.ServiceTrades
