import FormalEVM.IR.Auto.ServiceRouteHistory
import FormalEVM.IR.Auto.ServiceTradeRefusal
import FormalEVM.IR.Auto.ServiceRefusal

/-! Refusals at the common route prefix. Direct targets come from calldata,
    registry targets from the actual child frame. No quote, reserve or
    settlement precondition is needed when one of these tests fails. -/
namespace FormalEVM.IR.Auto.ServiceRouteRefusal
open World World.Execution Market Exchange ServiceReplay
open DSL.Service (Program Translation)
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

def Denied (prog : Program) (r : Hop) (d : Snapshot) (x : Nat) (s : DSL.State) : Prop :=
  let key := ServiceRoute.route prog d.input
  ∀ rs o t, prog.admits key.1 (ambient d) (frameArgs d false s key.2) (answers r x rs) o t ↔
    rs = [] ∧ o = ⟨.failure .empty,history r d s x⟩ ∧ t = s

theorem Source.denied (src : Source prog r d) (direct : r.lookup = false → x.val = r.target d)
    (bad : ¬ passesAt d x.val r.shared) {s : DSL.State}
    (factory : r.lookup = true → s (.scalar "factory") < 2^160)
    (clean : DSL.Ambient.Clean s) (valid : DSL.Exchange.Valid s) : Denied prog r d x.val s := by
  obtain ⟨e,front,shape⟩ := src.shape
  unfold Denied
  rw [src.args.resolved]
  dsimp only
  intro rs o t
  change prog.admits (.named r.reader.name) (ambient d) (ServiceRouteSource.context r d s false) _ o t ↔ _
  have step := src.args.resolution shape src.scope s false x.val direct factory x.isLt rs
  have addr : DSL.Ty.address.fits d.caller = true := decide_eq_true src.args.sender
  rw [DSL.Service.Program.admits,src.base,step,ite_eq_right bad]
  simp only [ServiceRouteSource.context,src.parsed,src.valid,clean,addr,(valid.inject src.valid).pre,true_and]
  rw [Liquidity.Matches.done (a := ambient d) clean rs (history r d s x.val) [] .empty o t]
  cases rs <;> simp [Liquidity.stop,eq_comm]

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
  obtain ⟨o,eq,restore,failed,record⟩ : ∃ o, Gate.rejected j b fee = some o ∧
      o.pending = j ∧ o.exit.success = false ∧ o.observed = b.observations := by
    unfold Gate.rejected
    split <;> exact ⟨_,rfl,rfl,rfl,rfl⟩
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
    Find.fee b ≤ b.env.gas → StaticRead.fee q factory ≤ q.env.gas → q.journal.depth+1 ≤ 1024 →
    ∀ (a : Outcome) (x : Address),
      run (StaticRead.entry q factory) (StaticRead.child q factory (Factory.query asset)) = some a →
      StaticRead.answer a.exit = some x.val →
      65 ≤ (ServiceFind.finish b gas factory asset r.resume [to.val] a).env.gas →
      Denial path j f prog (ServiceFind.back b gas factory asset r.resume [to.val] a x.val) x to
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
    intro q paid access depth a x ran value left bad
    change run j f = ServiceFind.search j b gas factory asset r.resume [to.val]
      (fun t n => path.guarded j k to t (address n)) at parent
    have depth' : ¬ q.journal.depth + 1 > 1024 := Nat.not_lt.mpr depth
    dsimp only [q] at access depth' ran
    simp only [ServiceFind.search,Market.Exact.low,ite_eq_right (Nat.not_lt.mpr paid),
      ite_eq_right (Nat.not_lt.mpr access),ite_eq_right depth',ran,Option.bind,value,
      ite_eq_right (Nat.not_lt.mpr left)] at parent
    let t := ServiceFind.back b gas factory asset r.resume [to.val] a x.val
    have ledger : t.journal.ledger = b.journal.ledger :=
      (StaticRead.ledger ran [r.resume,to.val]).trans (ServiceFind.readyLedger b gas asset r.resume [to.val])
    have frame : t.env = {b.env with gas := t.env.gas} := by
      dsimp only [t,ServiceFind.back,ServiceFind.finish,Gate.back,next,StaticRead.finish,
        Find.readyAt,applyStorage]
    have snap : snapshot t = d := (snapshot_eq (b:=b) (t:=t) ledger frame).trans original
    have peer : address x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
    have fail : ¬ passesAt (snapshot t) x.val r.shared := by rw [snap]; exact bad
    change run j f = path.guarded j k to t (address x.val) at parent
    rw [peer,ServiceRoutes.EntryPath.guarded,ite_eq_right fail] at parent
    refine receipt src parent ?_ (by simp [yes]) bad
    rw [ServiceRoutes.Observed,ite_eq_left yes]
    have book : b.journal.ledger = (writeTransient j f.owner 0 1).ledger := rfl
    have env : b.env = {f with gas := b.env.gas} := rfl
    have img' : image b = code := by rw [image,book,env]; exact img
    have installed : b.env.codeAt = b.env.owner := by rw [env]; exact owner
    have cov := registry.blocked (p:=b) (asset:=asset) (ret:=r.resume) (xs:=[to.val])
      (target:=factory) (a:=a) img' installed (r.held find p) ran
    have localOwner : q.env.owner = b.env.owner := rfl
    have pool : b.env.owner = f.owner := by rw [env]
    have first : q.observations = [] := rfl
    refine ⟨q,factory,asset,a,reg yes,width,localOwner.trans pool,ran,?_,value,?_⟩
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
