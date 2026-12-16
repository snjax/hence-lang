import FormalEVM.IR.Auto.ServiceRouteHistory
import FormalEVM.IR.Auto.ServiceTradeRefusal
import FormalEVM.IR.Auto.ServiceRefusal

/-! Refusals at the common route prefix. Direct targets come from calldata,
    registry targets from the actual child frame. No quote, reserve or
    settlement precondition is needed when one of these tests fails. -/
namespace FormalEVM.IR.Auto.ServiceRouteRefusal
open World World.Execution Market Exchange ServiceReplay
open DSL.Service (Program Translation Answer)
open ServiceRouteSource (Shape Arguments bounded ambient answers history sameFactory Reads)
open ServiceRoutes (Hop passesAt address)
open DSL.Exchange.Full
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 380000

structure Source (prog : Program) (r : Hop) (d : Snapshot) : Prop where
  parsed : prog.valid = true
  base : prog.base.contract = DSL.Exchange.contract
  shape : ∃ e front, Shape prog r e front
  scope : bounded r = true
  args : Arguments prog r d
  valid : (ambient d).Valid

variable {prog : Program} {r : Hop} {d : Snapshot} {j : State} {f : World.Frame}
  {b : Process} {x : Address} {code : EVM.Bytes} {reject find gas input output : Nat}

/-- Only the answers for the attempted prefix can be consumed. -/
def Stopped (prog : Program) (d : Snapshot) (supply : List Answer → List Answer)
    (tr : Liquidity.Trace) (s : DSL.State) : Prop :=
  let key := ServiceRoute.route prog d.input
  ∀ rs o t, prog.admits key.1 (ambient d) (frameArgs d false s key.2) (supply rs) o t ↔
    rs = [] ∧ o = ⟨.failure .empty,tr⟩ ∧ t = s

theorem Source.stopped (src : Source prog r d) {s : DSL.State} {supply : List Answer → List Answer}
    {tr : Liquidity.Trace} (clean : DSL.Ambient.Clean s) (valid : DSL.Exchange.Valid s)
    (step : ∀ rs, prog.execute (.named r.reader.name) (ambient d)
      (ServiceRouteSource.context r d s false) (supply rs) = Liquidity.done rs tr []) :
    Stopped prog d supply tr s := by
  unfold Stopped
  rw [src.args.resolved]
  dsimp only
  intro rs o t
  change prog.admits (.named r.reader.name) (ambient d) (ServiceRouteSource.context r d s false) _ o t ↔ _
  have addr : DSL.Ty.address.fits d.caller = true := decide_eq_true src.args.sender
  rw [DSL.Service.Program.admits,src.base,step]
  simp only [ServiceRouteSource.context,src.parsed,src.valid,clean,addr,(valid.inject src.valid).pre,true_and]
  rw [Liquidity.Matches.done (a := ambient d) clean rs tr [] .empty o t]
  cases rs <;> simp [Liquidity.stop,eq_comm]

def Denied (prog : Program) (r : Hop) (d : Snapshot) (x : Nat) (s : DSL.State) : Prop :=
  Stopped prog d (answers r x) (history r d s x) s

theorem Source.denied (src : Source prog r d) (direct : r.lookup = false → x.val = r.target d)
    (bad : ¬ passesAt d x.val r.shared) {s : DSL.State}
    (factory : r.lookup = true → s (.scalar "factory") < 2^160)
    (clean : DSL.Ambient.Clean s) (valid : DSL.Exchange.Valid s) : Denied prog r d x.val s := by
  obtain ⟨e,front,shape⟩ := src.shape
  refine src.stopped clean valid ?_
  intro rs
  rw [src.args.resolution shape src.scope s false x.val direct factory x.isLt rs,ite_eq_right bad]

private theorem rollback (j : State) (b : Process) (fee : Nat) :
    ∃ o, Gate.rejected j b fee = some o ∧
      o.pending = j ∧ o.exit.success = false ∧ o.observed = b.observations := by
  unfold Gate.rejected
  split <;> exact ⟨_,rfl,rfl,rfl,rfl⟩

def Receipt (j : State) (f : World.Frame) (prog : Program) (r : Hop) (b : Process)
    (x : Address) (fee : Nat) : Prop :=
  let d := snapshot (start j f)
  ∃ o, run j f = some o ∧ Gate.rejected j b fee = some o ∧ o.pending = j ∧ o.exit.success = false ∧
    ∀ s, sameFactory j f r s →
      Reads f.owner (answers r x.val []) (history r d s x.val) o.observed ∧
      (DSL.Ambient.Clean s → DSL.Exchange.Valid s → Denied prog r d x.val s)

private theorem receipt (src : Source prog r (snapshot (start j f))) {fee : Nat}
    (parent : run j f = Gate.rejected j b fee)
    (obs : ServiceRoutes.Observed j f r x b.observations)
    (direct : r.lookup = false → x.val = r.target (snapshot (start j f)))
    (bad : ¬ passesAt (snapshot (start j f)) x.val r.shared) :
    Receipt j f prog r b x fee := by
  obtain ⟨o,eq,restore,failed,record⟩ := rollback j b fee
  refine ⟨o,parent.trans eq,eq,restore,failed,?_⟩
  intro s slot
  obtain ⟨width,reads⟩ := ServiceRouteSource.observedReads obs slot
  refine ⟨?_,src.denied direct bad width⟩
  rw [record]
  simpa only [List.append_nil] using reads (.nil (pool := f.owner))

/-- The exact charge of the generated check sequence, including the jump to
    REVERT. Running out of gas here still restores the outer journal. -/
def Denial (path : ServiceRoutes.EntryPath r code reject find)
    (j : State) (f : World.Frame) (prog : Program) (b : Process) (x to : Address) : Prop :=
  ¬ passesAt (snapshot (start j f)) x.val r.shared →
    Receipt j f prog r b x ((path.guard (snapshot b) x.val to.val b.cpu.memory).ticks + 5)

/-- A depth refusal does not launch a child. Every completed child,
    even one that returned malformed data, must have its complete trace. -/
def LookupReceipt (j : State) (f : World.Frame) (prog : Program) (r : Hop) (b : Process)
    (factory asset : Address) (ex : Exit) (launched : Bool) : Prop :=
  let tr := [DSL.Service.Effect.call (Factory.request factory asset) (Factory.reply ex)]
  ∃ o, run j f = some o ∧ Gate.rejected j b (StaticRead.addressCost ex) = some o ∧
    o.pending = j ∧ o.exit.success = false ∧
    (if launched then Reads f.owner [Factory.reply ex] tr o.observed else o.observed = []) ∧
    ∀ s, sameFactory j f r s → DSL.Ambient.Clean s → DSL.Exchange.Valid s →
      Stopped prog (snapshot (start j f)) (Factory.reply ex :: ·) tr s

theorem Source.lookupReceipt (src : Source prog r (snapshot (start j f)))
    {factory asset : Address} {ex : Exit} {launched : Bool}
    (find : r.lookup = true) (reg : (project j f.owner).current Find.slot = factory.val)
    (word : asset.val = r.target (snapshot (start j f))) (bad : StaticRead.answer ex = none)
    (parent : run j f = Gate.rejected j b (StaticRead.addressCost ex))
    (seen : if launched then Reads f.owner [Factory.reply ex]
      [.call (Factory.request factory asset) (Factory.reply ex)] b.observations else b.observations = []) :
    LookupReceipt j f prog r b factory asset ex launched := by
  obtain ⟨o,eq,restore,failed,record⟩ := rollback j b (StaticRead.addressCost ex)
  refine ⟨o,parent.trans eq,eq,restore,failed,by rw [record]; exact seen,?_⟩
  intro s slot clean valid
  obtain ⟨_,_,shape⟩ := src.shape
  exact src.stopped clean valid (src.args.failedLookup shape src.scope s find
    ((slot find).trans reg) word bad)

def Guarded (path : ServiceRoutes.EntryPath r code reject find)
    (j : State) (f : World.Frame) (prog : Program) (factory : Address) (gas g : Nat) : Prop :=
  let d := snapshot (start j f)
  let p := atEntry j f g r.reader.finish (r.stack d)
  let b := r.arrival find p
  let asset := address (r.target d)
  let to := address (r.recipient d)
  105 + (if r.lookup then 17 else 11) ≤ p.env.gas →
  if r.lookup then
    let q := Find.readyAt gas b asset r.resume [to.val]
    Find.fee b ≤ b.env.gas → StaticRead.fee q factory ≤ q.env.gas →
    if q.journal.depth+1 > 1024 then
      LookupReceipt j f prog r (StaticRead.declined q factory [r.resume,to.val]) factory asset .refused false
    else ∀ (a : Outcome),
      run (StaticRead.entry q factory) (StaticRead.child q factory (Factory.query asset)) = some a →
      let fin := ServiceFind.finish b gas factory asset r.resume [to.val] a
      match StaticRead.answer a.exit with
      | none => LookupReceipt j f prog r fin factory asset a.exit true
      | some n => 65 ≤ fin.env.gas →
        Denial path j f prog (ServiceFind.back b gas factory asset r.resume [to.val] a n) (address n) to
  else Denial path j f prog b asset to

private theorem snapshot_eq {t : Process} (ledger : t.journal.ledger = b.journal.ledger)
    (frame : t.env = {b.env with gas := t.env.gas}) : snapshot t = snapshot b := by
  rw [snapshot,ledger,frame]
  rfl

private theorem checked (path : ServiceRoutes.EntryPath r code reject find)
    (registry : ServiceFind.Certificate code reject find gas input output)
    (src : Source prog r (snapshot (start j f))) {factory : Address}
    (img : j.ledger.code f.codeAt = code) (owner : f.codeAt = f.owner)
    (reg : r.lookup = true → (project j f.owner).current Find.slot = factory.val)
    (write : f.readOnly = false) {g : Nat} {k : ServiceRoutes.Continue}
    (parent : run j f = path.outcome j
      (atEntry j f g r.reader.finish (r.stack (snapshot (start j f)))) gas factory k) :
    Guarded path j f prog factory gas g := by
  unfold Guarded
  intro d p b asset to enough
  have original : snapshot b = d := rfl
  have width : asset.val = r.target d := Nat.mod_eq_of_lt src.args.valid.address
  change run j f = path.outcome j p gas factory k at parent
  have rw : p.env.readOnly = false := write
  simp only [ServiceRoutes.EntryPath.outcome,rw,Bool.false_eq_true,↓reduceIte,Market.Exact.low,
    ite_eq_right (Nat.not_lt.mpr enough)] at parent
  split
  next yes =>
    rw [ite_eq_left yes] at parent
    intro q paid access
    change run j f = ServiceFind.search j b gas factory asset r.resume [to.val]
      (fun t n => path.guarded j k to t (address n)) at parent
    dsimp only [q] at access
    simp only [ServiceFind.search,Market.Exact.low,ite_eq_right (Nat.not_lt.mpr paid),
      ite_eq_right (Nat.not_lt.mpr access)] at parent
    split
    next deep =>
      rw [ite_eq_left deep] at parent
      exact src.lookupReceipt (ex:=.refused) yes (reg yes) width rfl parent rfl
    next depth =>
      intro a ran
      rw [ite_eq_right depth,ran] at parent
      simp only [Option.bind] at parent
      have book : b.journal.ledger = (writeTransient j f.owner 0 1).ledger := rfl
      have env : b.env = {f with gas := b.env.gas} := rfl
      have img' : image b = code := by rw [image,book,env]; exact img
      have installed : b.env.codeAt = b.env.owner := by rw [env]; exact owner
      have cov := registry.blocked (p:=b) (asset:=asset) (ret:=r.resume) (xs:=[to.val])
        (target:=factory) (a:=a) img' installed (r.held find p) ran
      have localOwner : q.env.owner = b.env.owner := rfl
      have pool : b.env.owner = f.owner := by rw [env]
      have first : q.observations = [] := rfl
      dsimp only
      cases value : StaticRead.answer a.exit with
      | none =>
        rw [value] at parent
        refine src.lookupReceipt yes (reg yes) width value parent ?_
        change Reads _ _ _ (q.observations ++ (_ :: a.observed))
        rw [first,List.nil_append,← List.append_nil (_ :: a.observed)]
        refine Reads.cons ran ?_ (ServiceRouteSource.observedFactory (a:=a) (asset:=asset)
          (target:=factory) (localOwner.trans pool)) .nil
        rw [←pool]; exact cov
      | some n =>
        intro left bad
        rw [value] at parent
        dsimp only at parent
        rw [ite_eq_right (Nat.not_lt.mpr left)] at parent
        let t := ServiceFind.back b gas factory asset r.resume [to.val] a n
        have ledger : t.journal.ledger = b.journal.ledger :=
          (StaticRead.ledger ran [r.resume,to.val]).trans (ServiceFind.readyLedger b gas asset r.resume [to.val])
        have frame : t.env = {b.env with gas := t.env.gas} := by
          dsimp only [t,ServiceFind.back,ServiceFind.finish,Gate.back,next,StaticRead.finish,
            Find.readyAt,applyStorage]
        have snap : snapshot t = d := (snapshot_eq (b:=b) (t:=t) ledger frame).trans original
        have peer : (address n).val = n := Nat.mod_eq_of_lt (StaticRead.clean value)
        have fail : ¬ passesAt (snapshot t) (address n).val r.shared := by rw [snap]; exact bad
        change run j f = path.guarded j k to t (address n) at parent
        rw [ServiceRoutes.EntryPath.guarded,ite_eq_right fail] at parent
        refine receipt src parent ?_ (by simp [yes]) bad
        rw [ServiceRoutes.Observed,ite_eq_left yes]
        refine ⟨q,factory,asset,a,reg yes,width,localOwner.trans pool,ran,?_,by rw [peer]; exact value,?_⟩
        · rw [← pool]; exact cov
        · change q.observations ++ _ = _
          rw [first,List.nil_append]
  next no =>
    rw [ite_eq_right no] at parent
    intro bad
    change run j f = path.guarded j k to b asset at parent
    have fail : ¬ passesAt (snapshot b) asset.val r.shared := by rw [original]; exact bad
    rw [ServiceRoutes.EntryPath.guarded,ite_eq_right fail] at parent
    refine receipt src parent ?_ (fun _ => width) bad
    rw [ServiceRoutes.Observed,ite_eq_right no]
    rfl

/-- This obligation ranges over every generated Hop in a checked program.
    Initial decoder failures are handled separately by Early.Failures. -/
def Failures (prog : Program) (code : EVM.Bytes) (ts : Targets) (hs : List Header)
    (hops : List Hop) (reject find gas : Nat) : Prop :=
  ∀ r ∈ hops, ∀ (j : State) (f : World.Frame) (token factory : Address),
    j.ledger.code f.codeAt = code → World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = ServiceRoute.tag r.endpoint →
    f.codeAt = f.owner → j.ledger.balance f.owner < EVM.modulus →
    (project j f.owner).current 0 = token.val →
    (r.lookup = true → (project j f.owner).current Find.slot = factory.val) →
    ∃ h ∈ hs, h.matchesSource prog ts r.endpoint = true ∧ h.before = none ∧
      let d := snapshot (start j f)
      h.accepts d = true → r.valid d → ¬ Gate.locked j f.owner → f.readOnly = false →
      ∃ path : ServiceRoutes.EntryPath r code reject find,
        Resumed j f (fun g => path.outcome j (atEntry j f g r.reader.finish (r.stack d))
          gas factory (fun b _ _ => eval j b)) (Guarded path j f prog factory gas)

theorem certify {raw deps q ts receiver hs rs hops sites query collect settlements}
    (c : ServiceRouteSource.Certificate raw deps code q ts receiver hs rs hops find sites
      query collect settlements gas)
    (bounds : hops.all bounded = true) (src : Translation raw deps prog)
    (parsed : prog.valid = true ∧ prog.base.contract = DSL.Exchange.contract) :
    Failures prog code ts hs hops (GatedBucket.rejectPC q) find gas := by
  intro r mem j f token factory img native hit owner cash slot reg
  obtain ⟨h,member,matched,before,path⟩ := c.methods src r mem j f token factory img native hit
    owner cash slot reg (fun b _ _ => eval j b) (by intros; rfl)
  refine ⟨h,member,matched,before,?_⟩
  intro d admit ok free write
  obtain ⟨e,front,shape,decode⟩ := c.entries src r mem
  have args := decode (d:=d) hit matched admit f.sender.isLt ok
  have env : (ambient d).Valid := by
    refine ⟨f.owner.isLt,cash,j.ledger.state.timestamp.isLt,?_⟩
    change d.input.value ≤ d.balance
    rw [args.free]
    exact Nat.zero_le _
  have link : Source prog r d :=
    ⟨parsed.1,parsed.2,⟨e,front,shape⟩,List.all_eq_true.mp bounds r mem,args,env⟩
  refine ⟨c.routes.paths r mem,path.resume ⟨admit,ok⟩ free ?_⟩
  intro g parent
  exact checked (c.routes.paths r mem) c.registry link img owner reg write parent

end FormalEVM.IR.Auto.ServiceRouteRefusal
