import FormalEVM.IR.Auto.ServiceRouteEntry
import FormalEVM.IR.Auto.ServiceFind
import FormalEVM.Market.Exact.Common

/-! The two sources of a peer address meet at the same generated guards.
    The price continuation receives clean operands and the actual journal
    after any registry call, including its observations and gas charges. -/
namespace FormalEVM.IR.Auto
open EVM World.Execution ServiceReplay
open World hiding Bytes
open DSL.Service (Imports Program)
open Market
open Exchange
open scoped Classical
set_option maxRecDepth 14000
set_option maxHeartbeats 550000

namespace ServiceRoutes

/-- The successful resolution records the actual child, not a synthetic
    address. Its complete subtree is in the incoming price journal. -/
def Observed (j : State) (f : World.Frame) (r : Hop) (peer : Address) (os : List Observation) : Prop :=
  if r.lookup then
    ∃ (q : Process) (target asset : Address) (a : Outcome),
      let child := StaticRead.child q target (Factory.query asset)
      (project j f.owner).current Find.slot = target.val ∧
      asset.val = r.target (snapshot (start j f)) ∧ q.env.owner = f.owner ∧
      run (StaticRead.entry q target) child = some a ∧
      Gate.Covered f.owner (StaticRead.entry q target) child a ∧
      StaticRead.answer a.exit = some peer.val ∧
      os = ⟨.staticCall,child,a.exit,a.gasLeft⟩ :: a.observed
  else os = []

structure Ready (code : Bytes) (sites : Sites) (j : State) (f : World.Frame)
    (r : Hop) (token peer recipient : Address) (b : Process) : Prop where
  img : image b = code
  cpu : b.cpu = ⟨(sites r.exact).2,[peer.val,recipient.val],b.cpu.memory⟩
  slot : (project b.journal b.env.owner).current 0 = token.val
  balance : (snapshot b).balance < modulus
  positive : r.exact = .input → 0 < arg (snapshot b) 0
  rw : b.env.readOnly = false
  size : b.cpu.memory.length ≤ 64
  busy : Gate.locked b.journal b.env.owner
  owner : b.env.codeAt = b.env.owner
  snap : snapshot b = snapshot (start j f)
  tests : passesAt (snapshot b) peer.val r.shared
  to : recipient.val = r.recipient (snapshot b)
  frame : b.env = {f with gas := b.env.gas}
  direct : r.lookup = false → peer.val = r.target (snapshot b)
  valid : r.valid (snapshot b)
  observed : Observed j f r peer b.observations
  ledger : b.journal.ledger = (writeTransient j f.owner 0 1).ledger

end ServiceRoutes

namespace ServiceReplay.CheckedPath
variable {code : Bytes} {d : Snapshot} {src : EVM.Frame} {ok : Prop} {pc reject : Nat}
  {xs : List Nat} {m : Bytes} {p : Process}

private theorem measured (h : CheckedPath code d src ok pc reject xs m) :
    ∃ g, if ok then ReadPath code d src g ⟨pc,xs,m⟩
      else ∃ rest : List Nat, rest.length ≤ 1022 ∧ ReadPath code d src g ⟨reject,rest,m⟩ := by
  unfold CheckedPath at h
  split at h <;> simp only [*, ↓reduceIte] <;> exact h

/-- The charge is chosen from a checked byte path. It can depend on the
    actual branch and operands, including an external reply. -/
noncomputable def ticks (h : CheckedPath code d src ok pc reject xs m) : Nat :=
  Classical.choose (measured h)

theorem continueWith (h : CheckedPath code d src ok pc reject xs m)
    (deny : Gate.Deny code reject) (img : image p = code) (snap : snapshot p = d)
    (cpu : p.cpu = src) (j : State) (k : Process → Option Outcome)
    (done : ok → ∀ g, eval j (next p g ⟨pc,xs,m⟩ p.journal) =
      k (next p g ⟨pc,xs,m⟩ p.journal)) :
    eval j p = if ok then Market.Exact.low j p h.ticks (k (next p h.ticks ⟨pc,xs,m⟩ p.journal))
      else Gate.rejected j p (h.ticks+5) := by
  have path := Classical.choose_spec (measured h)
  by_cases pass : ok
  · rw [ite_eq_left pass] at path
    rw [ite_eq_left pass]
    exact Market.Exact.adv (path p img snap cpu) (done pass _)
  · rw [ite_eq_right pass] at path
    rw [ite_eq_right pass]
    obtain ⟨rest,room,path⟩ := path
    exact Gate.Deny.linear (q := next p h.ticks ⟨reject,rest,m⟩ p.journal)
      (by change Gate.Deny (image p) reject; rwa [img]) (path p img snap cpu) rfl room j

end ServiceReplay.CheckedPath

namespace ServiceFind

def search (j : State) (p : Process) (gas : Nat) (target asset : Address) (ret : Nat)
    (xs : List Nat) (cont : Process → Nat → Option Outcome) : Option Outcome :=
  let q := Find.readyAt gas p asset ret xs
  Market.Exact.low j p (Find.fee p) <|
    if q.env.gas < StaticRead.fee q target then some ⟨j,.exception,0,q.observations⟩
    else if q.journal.depth+1 > 1024 then
      Gate.rejected j (StaticRead.declined q target (ret::xs)) 32
    else (run (StaticRead.entry q target) (StaticRead.child q target (Factory.query asset))).bind
      fun a =>
        let fin := finish p gas target asset ret xs a
        match StaticRead.answer a.exit with
        | some x => Market.Exact.low j fin 65 (cont (back p gas target asset ret xs a x) x)
        | none => Gate.rejected j fin (StaticRead.addressCost a.exit)

variable {code : Bytes} {reject start gas input output ret : Nat}
  {p : Process} {target asset : Address} {xs : List Nat}

theorem Certificate.withContinuation (h : Certificate code reject start gas input output)
    (img : image p = code) (here : p.cpu.pc = start) (stack : p.cpu.stack = asset.val::ret::xs)
    (factory : (project p.journal p.env.owner).current Find.slot = target.val)
    (width : xs.length ≤ 1017) (valid : ret ∈ jumpdests code) (j : State)
    (cont : Process → Nat → Option Outcome)
    (resume : ∀ a x, let q := Find.readyAt gas p asset ret xs
      run (StaticRead.entry q target) (StaticRead.child q target (Factory.query asset)) = some a →
      StaticRead.answer a.exit = some x →
      let t := back p gas target asset ret xs a x
      eval j t = cont t x) :
    eval j p = search j p gas target asset ret xs cont := by
  rw [h.checked img here stack factory width valid j]
  unfold Find.invoke search Market.Exact.low
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rfl
  apply Market.Exact.bind
  intro a ran
  dsimp only [Find.settle]
  cases ok : StaticRead.answer a.exit with
  | none => rfl
  | some x => exact congrArg (Market.Exact.low j _ 65) (resume a x ran ok)

end ServiceFind

namespace ServiceRoutes

variable {raw : List Nat} {deps : Imports} {code : Bytes} {q : Bucket.Plan}
  {ts : Targets} {receiver find query collect reject gas : Nat} {hs : List Header} {rs : List Decoder}
  {hops : List Hop} {sites : Sites} {settlements : Settlements} {r : Hop}
  {j : State} {f : World.Frame} {b : Process} {token factory peer recipient : Address}

abbrev Continue := Process → Address → Address → Option Outcome

def address (n : Nat) : Address := ⟨n % 2^160, Nat.mod_lt _ (by decide)⟩

private theorem clean {n : Nat} (h : n < 2^160) : (address n).val = n := Nat.mod_eq_of_lt h

theorem addressArg {types : List DSL.Ty} {d : Snapshot} (widths : fits types d.input)
    (i : Nat) (field : types[i]? = some .address) : (address (arg d i)).val = arg d i := by
  have bound := List.getElem?_eq_some_iff.mp field
  have member : (DSL.Ty.address,arg d i) ∈ types.zip (ServiceRoute.values d.input.data 4 types.length) := by
    refine List.mem_of_getElem? (i := i) (List.getElem?_zip_eq_some.mpr ⟨field,?_⟩)
    simp only [ServiceRoute.values,List.getElem?_map,List.getElem?_range bound.choose]
    rfl
  have fit := List.all_eq_true.mp widths _ member
  change decide (arg d i < 2^160) = true at fit
  exact clean (of_decide_eq_true fit)

/-- Width checks come from the actual decoded ABI, independently of the
    test schedule and of the chosen method name. -/
theorem Certificate.addresses
    (c : Certificate raw deps code q ts receiver hs rs hops find sites query collect settlements)
    {p : Program} (src : DSL.Service.Translation raw deps p) (mem : r ∈ hops) (d : Snapshot)
    (caller : d.caller < 2^160) (ok : r.valid d) :
    (address (r.target d)).val = r.target d ∧ (address (r.recipient d)).val = r.recipient d := by
  have routes := c.parsed
  unfold linked at routes
  rw [translated src] at routes
  obtain ⟨entry,_⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp routes).2 r mem)
  obtain ⟨e,_,checks⟩ := List.any_eq_true.mp entry
  unfold Hop.matchesEntry at checks
  simp only [Id.run,pure] at checks
  split at checks <;> try contradiction
  obtain ⟨_,types,same,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp checks).1
  have widths := ok.1
  rw [←same,types] at widths
  constructor
  · unfold Hop.target
    refine addressArg (d:=d) widths _ ?_
    cases t : r.transfer <;> simp [DSL.Exchange.Full.Route.Build.types,Hop.order,t]
  · unfold Hop.recipient
    split
    next yes => exact addressArg (d:=d) widths 4 (by simp [DSL.Exchange.Full.Route.Build.types,Hop.order,yes])
    next => exact clean caller

noncomputable def EntryPath.guarded (path : EntryPath r code reject find)
    (j : State) (cont : Continue) (to : Address) (p : Process) (peer : Address) : Option Outcome :=
  let d := snapshot p
  let cost := (path.guard d peer.val to.val p.cpu.memory).ticks
  if passesAt d peer.val r.shared then
    Market.Exact.low j p cost (cont (Gate.back p r.pricing [peer.val,to.val] cost) peer to)
  else Gate.rejected j p (cost+5)

noncomputable def EntryPath.outcome (path : EntryPath r code reject find)
    (j : State) (p : Process) (gas : Nat) (factory : Address) (cont : Continue) : Option Outcome :=
  let d := snapshot p
  let asset := address (r.target d)
  let to := address (r.recipient d)
  let b := r.arrival find p
  if p.env.readOnly then some ⟨j,.exception,0,p.observations⟩
  else Market.Exact.low j p (105 + (if r.lookup then 17 else 11)) <|
    if r.lookup then
      ServiceFind.search j b gas factory asset r.resume [to.val] fun t x =>
        path.guarded j cont to t (address x)
    else path.guarded j cont to b asset

/-- A single claim for all generated routes. The price continuation is only
    required on states reached after the selected peer tests have passed. -/
structure Resolution (raw : List Nat) (deps : Imports) (code : Bytes)
    (q : Bucket.Plan) (ts : Targets) (receiver : Nat) (hs : List Header) (rs : List Decoder)
    (hops : List Hop) (find : Nat) (sites : Sites)
    (query collect : Nat) (settlements : Settlements) (gas : Nat) : Prop where
  routes : Execution raw deps code q ts receiver hs rs hops find sites query collect settlements
  registry : ServiceFind.Certificate code (GatedBucket.rejectPC q) find gas
    (sites .input).1 (sites .output).1
  methods : ∀ {p}, DSL.Service.Translation raw deps p → ∀ r, ∀ mem : r ∈ hops,
    ∀ (j : State) (f : World.Frame) (token factory : Address),
    j.ledger.code f.codeAt = code → World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = ServiceRoute.tag r.endpoint →
    f.codeAt = f.owner → j.ledger.balance f.owner < modulus →
    (project j f.owner).current 0 = token.val →
    (r.lookup = true → (project j f.owner).current Find.slot = factory.val) →
    ∀ k : Continue, (∀ b peer recipient, Ready code sites j f r token peer recipient b →
      eval j b = k b peer recipient) →
    ∃ h ∈ hs, h.matchesSource p ts r.endpoint = true ∧ h.before = none ∧
      let d := snapshot (start j f)
      Entered j f (h.accepts d = true ∧ r.valid d) (fun g =>
        (routes.paths r mem).outcome j (atEntry j f g r.reader.finish (r.stack d)) gas factory k)

private theorem EntryPath.shared (path : EntryPath r code reject find)
    (deny : Gate.Deny code reject) (img : j.ledger.code f.codeAt = code)
    (owner : f.codeAt = f.owner) (cash : j.ledger.balance f.owner < modulus)
    (slot : (project j f.owner).current 0 = token.val)
    (aligned : r.pricing = (sites r.exact).2)
    (ok : r.valid (snapshot (start j f))) (rw : f.readOnly = false)
    (cpu : b.cpu = ⟨r.resume,[peer.val,recipient.val],b.cpu.memory⟩)
    (ledger : b.journal.ledger = (writeTransient j f.owner 0 1).ledger)
    (frame : b.env = {f with gas := b.env.gas})
    (size : b.cpu.memory.length ≤ 64)
    (to : recipient.val = r.recipient (snapshot (start j f)))
    (direct : r.lookup = false → peer.val = r.target (snapshot (start j f)))
    (observed : Observed j f r peer b.observations)
    (cont : Continue) (resume : ∀ p a t, Ready code sites j f r token a t p → World.Execution.eval j p = cont p a t) :
    World.Execution.eval j b = path.guarded j cont recipient b peer := by
  have same : image b = code := by rw [image,ledger,frame]; exact img
  have snap : snapshot b = snapshot (start j f) := by rw [snapshot,ledger,frame]; rfl
  have busy : Gate.locked b.journal b.env.owner := by
    rw [Gate.locked,ledger,frame]; exact Gate.acquired (start j f)
  refine (path.guard (snapshot b) peer.val recipient.val b.cpu.memory).continueWith
    deny same rfl cpu j (fun t => cont t peer recipient) ?_
  intro tests cost
  rw [←snap] at ok to direct
  have bal : (snapshot b).balance < modulus := by rw [snap]; exact cash
  have asset : (project b.journal b.env.owner).current 0 = token.val := by
    rw [project,ledger,frame]; exact slot
  refine resume _ _ _ ⟨same,?_,asset,bal,fun h => path.positive _ _ h ok.2 tests,?_,size,busy,
    ?_,snap,tests,to,?_,direct,ok,observed,ledger⟩
  · rw [←aligned]; rfl
  · change b.env.readOnly = false
    rw [frame]; exact rw
  · change b.env.codeAt = b.env.owner
    rw [frame]; exact owner
  · simp only [next]
    conv => lhs; rw [frame]

private theorem EntryPath.arrived (path : EntryPath r code reject find)
    (registry : ServiceFind.Certificate code reject find gas (sites .input).1 (sites .output).1)
    (img : j.ledger.code f.codeAt = code) (owner : f.codeAt = f.owner)
    (cash : j.ledger.balance f.owner < modulus)
    (slot : (project j f.owner).current 0 = token.val)
    (lookup : r.lookup = true → (project j f.owner).current Find.slot = factory.val)
    (aligned : r.pricing = (sites r.exact).2)
    (ok : r.valid (snapshot (start j f)))
    (width : let d := snapshot (start j f)
      (address (r.target d)).val = r.target d ∧ (address (r.recipient d)).val = r.recipient d)
    (g : Nat) (cont : Continue)
    (resume : ∀ p a t, Ready code sites j f r token a t p → World.Execution.eval j p = cont p a t) :
    let d := snapshot (start j f)
    let p := atEntry j f g r.reader.finish (r.stack d)
    r.proceed find j p = path.outcome j p gas factory cont := by
  intro d p
  let asset := address (r.target d)
  let to := address (r.recipient d)
  let b := r.arrival find p
  have book : b.journal.ledger = (writeTransient j f.owner 0 1).ledger := rfl
  have sameInput : snapshot p = d := rfl
  have env : b.env = {f with gas := b.env.gas} := rfl
  unfold Hop.proceed EntryPath.outcome Market.Exact.low
  dsimp only
  by_cases write : p.env.readOnly
  · simp only [ite_eq_left write]
  have rw : f.readOnly = false := Bool.eq_false_iff.mpr write
  by_cases low : p.env.gas < 105 + (if r.lookup then 17 else 11)
  · simp only [ite_eq_right write,ite_eq_left low]
  simp only [ite_eq_right write,ite_eq_right low]
  rw [sameInput]
  by_cases yes : r.lookup
  · rw [ite_eq_left yes]
    have cpu : b.cpu = ⟨find,[asset.val,r.resume,to.val],[]⟩ := by
      dsimp only [b,Hop.arrival,next,asset,to]
      rw [ite_eq_left yes,sameInput,width.1,width.2]
    have img' : image b = code := by rw [image,book,env]; exact img
    have pc : b.cpu.pc = find := congrArg EVM.Frame.pc cpu
    have stack : b.cpu.stack = [asset.val,r.resume,to.val] := congrArg EVM.Frame.stack cpu
    have factory' : (project b.journal b.env.owner).current Find.slot = factory.val := by
      rw [project,book,env]; exact lookup yes
    refine registry.withContinuation (p := b) (asset := asset) (target := factory)
      (ret := r.resume) (xs := [to.val]) img' pc stack factory' (by simp) path.resume j
      (fun t x => path.guarded j cont to t (address x)) ?_
    intro a x q ran dec t
    have same : t.journal.ledger = b.journal.ledger :=
      (StaticRead.ledger ran [r.resume,to.val]).trans (ServiceFind.readyLedger b gas asset r.resume [to.val])
    have size : t.cpu.memory.length ≤ 64 := by
      have len : q.cpu.memory.length = 36 := by
        simp only [q,Find.readyAt_memory,Find.payload,cpu,List.length_append,Factory.length]
        rfl
      change (StaticRead.memory q a.exit).length ≤ 64
      rw [StaticRead.memory_length (show 32 ≤ q.cpu.memory.length by omega),len]; decide
    have frame : t.env = {f with gas := t.env.gas} := by
      have stable : t.env = {b.env with gas := t.env.gas} := by
        dsimp only [t,ServiceFind.back,ServiceFind.finish,Gate.back,next,StaticRead.finish,
          Find.readyAt,applyStorage]
      calc
        _ = _ := stable
        _ = _ := congrArg (fun e : World.Frame => {e with gas := t.env.gas}) env
    refine path.shared (peer := address x) (recipient := to) (b := t) registry.gate.deny img owner cash slot aligned ok rw
      ?_ (same.trans book) frame size width.2 ?_ ?_ cont resume
    · rw [clean (StaticRead.clean dec)]; rfl
    · simp [yes]
    · rw [Observed,ite_eq_left yes]
      refine ⟨q,factory,asset,a,lookup yes,width.1,rfl,ran,
        registry.blocked (p := b) (asset := asset) (target := factory) (ret := r.resume)
          (xs := [to.val]) img' owner (r.held find p) ran,?_,rfl⟩
      rw [clean (StaticRead.clean dec)]
      exact dec
  · rw [ite_eq_right yes]
    refine path.shared (peer := asset) (recipient := to) (b := b) registry.gate.deny img owner cash slot aligned ok rw
      ?_ book env ?_ width.2 (fun _ => width.1) ?_ cont resume
    · dsimp only [b,Hop.arrival,next,Hop.stack]
      rw [ite_eq_right yes,sameInput]
      dsimp only [asset,to]; rw [width.1,width.2]
    · dsimp only [b,Hop.arrival,next]
      rw [ite_eq_right yes]; exact Nat.zero_le 64
    · rw [Observed,ite_eq_right yes]; rfl

theorem Execution.resolve
    (routes : Execution raw deps code q ts receiver hs rs hops find sites query collect settlements)
    (registry : ServiceFind.Certificate code (GatedBucket.rejectPC q) find gas
      (sites .input).1 (sites .output).1) :
    Resolution raw deps code q ts receiver hs rs hops find sites query collect settlements gas := by
  refine ⟨routes,registry,?_⟩
  intro p src r mem j f token factory img native hit owner cash slot lookup k resume
  obtain ⟨h,member,matched,early,cost,run⟩ := routes.methods src r mem j f img native hit
  refine ⟨h,member,matched,early,cost,?_⟩
  rw [run]
  split
  next ok =>
    have aligned := eq_of_beq (List.all_eq_true.mp routes.connected r mem)
    have width := routes.toCertificate.addresses src mem (snapshot (start j f)) f.sender.isLt ok.2
    dsimp only
    rw [(routes.paths r mem).arrived registry img owner cash slot lookup
      aligned ok.2 width cost k resume]
  next => rfl

end ServiceRoutes
end FormalEVM.IR.Auto
