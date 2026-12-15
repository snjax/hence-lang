import FormalEVM.IR.Auto.ServiceTrades

/-! Join a generated trade guard to an actual dispatch, rejection or external
    call. The same interface works for the empty call and the named routes. -/
namespace FormalEVM.IR.Auto.ServiceTrades
open DSL.Service EVM World.Execution ServiceReplay

variable {raw : List Nat} {deps : Imports} {code : Bytes} {q : Bucket.Plan}
  {ts : Targets} {receiver query : Nat} {hs : List Header} {rs : List Route}
  {locks : ServiceReserve.Sites} {r : Route} {p : Program}

private theorem sameHeader {a b : Header} (unique : (hs.map Header.name).Nodup)
    (ha : a ∈ hs) (hb : b ∈ hs) (eq : a.name = b.name) : a = b := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hb
  have ii : i < (hs.map Header.name).length := by simpa
  have jj : j < (hs.map Header.name).length := by simpa
  have : i = j := (unique.getElem_inj (hi := ii) (hj := jj)).mp (by simpa)
  subst j
  rfl

def Route.endpoint (r : Route) : Endpoint :=
  let e := {DSL.Exchange.Full.Trade.Build.entry r.order with name := r.name}
  ⟨e.name,e.canonical,e.inputs⟩

theorem Certificate.named (c : Certificate raw deps code q ts receiver hs rs query locks)
    (src : Translation raw deps p) (mem : r ∈ rs) (d : Snapshot)
    (hit : Region.sig d.input = ServiceRoute.tag r.endpoint) :
    ∃ h ∈ hs, h.matchesSource p ts r.endpoint = true ∧ h.before = none ∧
      CheckedPath code d ⟨5,[],[]⟩ (h.accepts d = true ∧ r.valid d)
        (r.site locks).acquire (GatedBucket.rejectPC q) (r.stack d) := by
  have names := c.admitted.matched
  have routes := c.parsed
  unfold headers at names
  unfold linked at routes
  have translate : parse raw deps = .ok p := by
    have eq := src.decoded
    cases h : parse raw deps <;> simp [h, Except.toOption] at eq
    rw [eq]
  rw [translate] at names routes
  have unique := (of_decide_eq_true (Bool.and_eq_true_iff.mp names).1).2
  have binding := List.all_eq_true.mp (Bool.and_eq_true_iff.mp routes).2 r mem
  obtain ⟨matched,start⟩ := Bool.and_eq_true_iff.mp binding
  obtain ⟨e,method,checks⟩ := List.any_eq_true.mp matched
  obtain ⟨g,mg,ok⟩ := List.any_eq_true.mp start
  simp only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at ok
  have entry : r.endpoint ∈ p.endpoints := by
    unfold Route.matchesEntry at checks
    simp only [Id.run, pure] at checks
    split at checks <;> try contradiction
    split at checks <;> try contradiction
    obtain ⟨name,inputs,_⟩ := of_decide_eq_true checks
    apply List.mem_append_right
    apply List.mem_map.mpr
    exact ⟨e,method,by simp [Route.endpoint,Entry.canonical,name,inputs]⟩
  obtain ⟨h,mh,good,path⟩ := c.admitted.enter src entry d hit
  have key := (of_decide_eq_true (Bool.and_eq_true_iff.mp good).1).1
  have eq : h = g := sameHeader unique mh mg (key.trans ok.1.1.symm)
  subst g
  refine ⟨h,mh,good,ok.2,CheckedPath.step path ?_⟩
  have site := eq_of_beq (List.all_eq_true.mp c.connected r mem)
  by_cases pay : h.accepts d = true
  · simpa only [pay,ite_true,true_and,ok.1.2,site] using c.paths r mem d
  · simp [pay,CheckedPath]
    exact Reach.done (stack := []) (by decide)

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
  next (Gate.opened (start j f)) gas ⟨s.acquire,stack,[]⟩ j

/-- Only the amount spent reaching a lock or a refusal varies with layout.
    The complete stack at the lock and the actual external call are fixed. -/
noncomputable def ToQuery (j : State) (f : World.Frame) (token : Address) (query : Nat)
    (s : ServiceReserve.Site) (stack : List Nat) (ok : Prop) : Prop :=
  ∃ gas, World.Execution.run j f =
    if ok then
      if Gate.locked j f.owner then some (Gate.refusal j f.gas)
      else if f.gas < 115 + gas then some ⟨j,.exception,0,[]⟩
      else ServiceReserve.outcome j (atLock j f s gas stack) token query s stack.head! stack.tail
    else if f.gas < gas then some ⟨j,.exception,0,[]⟩
      else some ⟨j,.reverted [],f.gas-gas,[]⟩

theorem CheckedPath.interact
    (path : CheckedPath code (snapshot (start j f)) ⟨5,[],[]⟩ ok s.acquire reject stack)
    (site : ServiceReserve.Checked code query reject s)
    (img : j.ledger.code f.codeAt = code) (native : World.Calls.precompile f.codeAt = false)
    (asset : (project j f.owner).current 0 = token.val)
    (size : 1 ≤ stack.length ∧ stack.length ≤ 1017) :
    ToQuery j f token query s stack ok := by
  subst code
  unfold CheckedPath at path
  unfold ToQuery
  split at path
  next pass =>
    obtain ⟨g,steps⟩ := path
    refine ⟨g,?_⟩
    rw [ite_eq_left pass]
    split
    next busy => exact site.gate.run_locked native busy
    next free =>
      have pre := Gate.Check.opened (p := start j f) site.gate.gate
        (by change (0:Nat) ≤ 1022; decide) (by simpa [Gate.locked, start] using free)
      have trace := pre.trans (steps (Gate.opened (start j f)) rfl rfl rfl)
      rw [World.Execution.run,native]
      simp only [Bool.false_eq_true,↓reduceIte]
      split
      · exact trace.low (by assumption) j
      next paid =>
        refine Eq.trans (trace.paid (Nat.le_of_not_lt paid) j) ?_
        cases stack with
        | nil => simp at size
        | cons x xs =>
          simp only [List.length_cons] at size
          exact site.eval rfl rfl asset (by change xs.length ≤ 1016; omega) j
  next refused =>
    simp only [ite_eq_right refused]
    exact path.reverted site.gate rfl native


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
