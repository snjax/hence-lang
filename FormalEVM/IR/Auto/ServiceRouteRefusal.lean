import FormalEVM.IR.Auto.ServiceQuotedRead
import FormalEVM.IR.Auto.ServiceBoundedQuote
import FormalEVM.IR.Auto.ServiceRouteModel
import FormalEVM.IR.Auto.ServiceRouteHistory
import FormalEVM.DSL.Exchange.Route.Paid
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

theorem Source.stoppedMatches (src : Source prog r d) {s : DSL.State} {supply : List Answer → List Answer}
    {tr : Liquidity.Trace} (clean : DSL.Ambient.Clean s) (valid : DSL.Exchange.Valid s)
    (step : ∀ rs, Liquidity.Matches (ambient d) s (prog.execute (.named r.reader.name) (ambient d)
      (ServiceRouteSource.context r d s false) (supply rs)) (Liquidity.stop s rs tr)) :
    Stopped prog d supply tr s := by
  unfold Stopped
  rw [src.args.resolved]
  dsimp only
  intro rs o t
  change prog.admits (.named r.reader.name) (ambient d) (ServiceRouteSource.context r d s false) _ o t ↔ _
  have addr : DSL.Ty.address.fits d.caller = true := decide_eq_true src.args.sender
  rw [DSL.Service.Program.admits,src.base]
  simp only [ServiceRouteSource.context,src.parsed,src.valid,clean,addr,(valid.inject src.valid).pre,true_and]
  refine (step rs o t).trans ?_
  cases rs <;> simp [Liquidity.stop,eq_comm]

theorem Source.stopped (src : Source prog r d) {s : DSL.State} {supply : List Answer → List Answer}
    {tr : Liquidity.Trace} (clean : DSL.Ambient.Clean s) (valid : DSL.Exchange.Valid s)
    (step : ∀ rs, prog.execute (.named r.reader.name) (ambient d)
      (ServiceRouteSource.context r d s false) (supply rs) = Liquidity.done rs tr []) :
    Stopped prog d supply tr s := by
  refine src.stoppedMatches clean valid ?_
  intro rs
  rw [step]
  exact Liquidity.Matches.done clean rs tr [] .empty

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

theorem rollback (j : State) (b : Process) (fee : Nat) :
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

open ServiceFirstRead (Attempt Prior events DeniedAt charge rules budget)
open ServiceRouteSource (replies)
variable {p : Process} {token peer to : Address} {ex : Exit} {launched : Bool}

/-- The checked reserve expression fails either at its external read
    in the following arithmetic or at a user-defined limit. -/
theorem reserveDenied {c : DSL.Context} {vs : List Nat} {rs : List Answer} {tr : Liquidity.Trace}
    {xs : List DSL.Service.Action} {ys : List DSL.Expr} {ts : List DSL.Ty}
    {e : DSL.Exchange.Exact} {n balance : Nat} {qty : DSL.Expr} {pool : Address}
    (asset : Liquidity.Term.asset.output .address {c with responses := vs} = some token.val)
    (args : DSL.wireArgs {c with responses := vs} Liquidity.balanceOf.inputs [Liquidity.Term.who] = some [pool.val])
    (amount : Trade.Eval c vs qty n)
    (cash : Trade.Eval c vs Liquidity.Term.cash balance)
    {gs : List ServiceLimits.Bound} {i : EVM.Input}
    (decoded : ∀ g ∈ gs, c.args[g.idx]? = some (Token.arg i (4+32*g.idx)))
    (bad : ServiceFirstRead.denied ⟨gs,i⟩ e balance n ex) :
    Liquidity.run c (Liquidity.live (ServiceReserveHistory.answer ex :: rs) tr vs)
      (Liquidity.Term.readReserve :: Trade.Build.arithmetic e (.response vs.length) Liquidity.Term.cash qty
        (gs.map (fun g => Liquidity.Term.demand (g.test (Route.Build.price e vs.length qty) qty)) ++ xs)) ts ys =
      Liquidity.done rs (tr ++ [ServiceReserveHistory.event pool token ex]) [] := by
  unfold Liquidity.Term.readReserve
  cases result : PeerCall.result ex with
  | none => exact ServiceSourceSteps.readFailed (sig:=Liquidity.balanceOf) asset args result
  | some value =>
    have reply := PeerCall.reply.mp result
    have fit : Liquidity.balanceOf.output.fits value = true := Wire.reply_fits reply
    simp only [ServiceFirstRead.denied,result] at bad
    simp only [ServiceReserveHistory.event,ServiceReserveHistory.answer,reply]
    rw [ServiceSourceSteps.read (sig:=Liquidity.balanceOf) asset args fit]
    cases priced : DSL.Exchange.price e value balance n with
    | failure =>
      exact Trade.priceDenied e (Route.newest _ vs value) (cash.append [value]) (amount.append [value]) priced
    | success x =>
      simp only [priced,ServiceFirstRead.refused,ServiceFirstRead.Limits.accepts] at bad
      obtain ⟨_,hx,skip⟩ := ServicePriceStep.advance e (Route.newest _ vs value)
        (cash.append [value]) (amount.append [value]) priced
      rw [skip,Route.Build.price,ServiceSourceSteps.limitCases hx (amount.append [value]) decoded,bad]
      rfl

theorem Source.failedRead {prior : Option Nat} (src : Source prog r (snapshot p))
    (direct : r.lookup = false → peer.val = r.target (snapshot p))
    (passed : passesAt (snapshot p) peer.val r.shared)
    (prefixOk : Prior r.exact prior) (bad : DeniedAt (rules r p) p r.exact prior ex) {s : DSL.State}
    (factory : r.lookup = true → s (.scalar "factory") < 2^160)
    (coin : DSL.Exchange.token s = token.val)
    (clean : DSL.Ambient.Clean s) (valid : DSL.Exchange.Valid s) :
    Stopped prog (snapshot p) (fun rs => answers r peer.val (ServiceFirstRead.replies ex prior ++ rs))
      (history r (snapshot p) s peer.val ++ events p token peer r.exact ex prior) s := by
  obtain ⟨_,_,shape⟩ := src.shape
  refine src.stopped clean valid ?_
  intro rs
  rw [src.args.pricing shape src.scope s false peer.val direct factory peer.isLt passed]
  let d := snapshot p
  let c := ServiceRouteSource.entry r d s false
  have decoded : ∀ g ∈ r.limits, c.args[g.idx]? = some (Token.arg (snapshot p).input (4+32*g.idx)) :=
    ServiceRouteModel.limitWords shape (snapshot p)
  let vs := replies r peer.val
  rw [Hop.suffix]
  have asset (more : List Nat) :
      Liquidity.Term.asset.output .address {c with responses := more} = some token.val := by
    rw [← coin]
    exact Trade.tokenAddress (a := ambient d) (caller := d.caller)
      (args := (ServiceRouteSource.order r d).args) (static := false) (vs := more) valid
  have args (more : List Nat) : DSL.wireArgs {c with responses := more}
      Liquidity.balanceOf.inputs [Liquidity.Term.who] = some [p.env.owner.val] := by
    have fit : p.env.owner.val < 2^160 := p.env.owner.isLt
    simp [c,ServiceRouteSource.entry,d,Liquidity.balanceOf,Liquidity.Term.who,DSL.wireArgs,DSL.Expr.output,DSL.Expr.eval,
      ServiceRouteSource.context,DSL.Ambient.inject,ambient,DSL.Ty.fits,snapshot,fit]
  have cash (more : List Nat) : Trade.Eval c more Liquidity.Term.cash (snapshot p).balance := by
    intro tail
    simp [c,d,ServiceRouteSource.entry,ServiceRouteSource.context,ambient,Liquidity.Term.cash,DSL.Expr.eval,DSL.Ambient.inject]
  have count : Route.Build.count r.order = vs.length := (src.args.operands s false _ direct []).2.2.2.1
  rw [count]
  cases side : r.exact with
  | input =>
    cases prior with
    | some n => simp [Prior,side] at prefixOk
    | none =>
      rw [side] at bad
      have qty : Trade.Eval c vs (.arg 0) (arg (snapshot p) 0) := fun _ => rfl
      simp only [ServiceRoutes.resolvedSteps,ServiceRoutes.pricedSteps,ServiceFirstRead.replies,List.singleton_append]
      rw [reserveDenied (e:=.input) (ex:=ex) (asset vs) (args vs) qty (cash vs) decoded bad]
      rfl
  | output =>
    have target : Trade.Eval c vs (ServiceRouteSource.peer r) peer.val :=
      fun later => (src.args.operands s false _ direct later).2.2.1
    have addr := target.output (t:=.address) (decide_eq_true peer.isLt) (by decide)
    have ready : DSL.wireArgs {c with responses := vs} Route.peerPrice.inputs
        [.arg 0] = some [(ServiceRouteSource.order r d).amount] := by
      let n := (ServiceRouteSource.order r d).amount
      have qty : Trade.Eval c vs (.arg 0) n := fun _ => rfl
      have amt : DSL.Ty.uint.fits n = true := decide_eq_true src.args.valid.amount
      change (do let a ← DSL.Expr.output (.arg 0) .uint {c with responses := vs}; some [a]) = _
      rw [qty.output amt (by decide)]
      rfl
    cases prior with
    | none =>
      rw [side] at bad
      simp only [ServiceRoutes.resolvedSteps,ServiceFirstRead.replies,List.singleton_append]
      rw [ServiceSourceSteps.readFailed (sig:=Route.peerPrice) addr ready bad]
      rfl
    | some n =>
      have fit : Route.peerPrice.output.fits n = true := by
        simp only [Prior,side,true_and] at prefixOk
        exact decide_eq_true prefixOk
      simp only [ServiceRoutes.resolvedSteps,ServiceFirstRead.replies,List.cons_append,List.nil_append,
        ServiceRoutes.pricedSteps]
      have len : vs.length + 1 = (vs ++ [n]).length := by simp
      rw [ServiceSourceSteps.read (sig:=Route.peerPrice) addr ready fit,len,
        reserveDenied (e:=.output) (ex:=ex) (asset (vs ++ [n])) (args (vs ++ [n]))
          (Route.newest _ vs n) (cash (vs ++ [n])) decoded bad,
        List.append_assoc]
      rfl

/-- A failed depth check contributes no child to the existing history.
    The attempted read is still visible in the model's trace. -/
def ReadReceipt (j : State) (f : World.Frame) (prog : Program) (r : Hop) (p b : Process)
    (token peer : Address) (prior : Option Nat) (ex : Exit) (launched : Bool) (fee : Nat) : Prop :=
  ∃ o, run j f = some o ∧ Gate.rejected j b fee = some o ∧ o.pending = j ∧ o.exit.success = false ∧
    ∀ s, sameFactory j f r s →
      let tr := history r (snapshot p) s peer.val
      let attempted := tr ++ events p token peer r.exact ex prior
      (if launched then Reads f.owner (answers r peer.val (ServiceFirstRead.replies ex prior)) attempted o.observed
       else o.observed = p.observations ∧ Reads f.owner (answers r peer.val []) tr o.observed) ∧
      (DSL.Exchange.token s = token.val → DSL.Ambient.Clean s → DSL.Exchange.Valid s →
        Stopped prog (snapshot p) (fun rs => answers r peer.val (ServiceFirstRead.replies ex prior ++ rs)) attempted s)

def ReadFailures (j : State) (f : World.Frame) (prog : Program) (r : Hop)
    (l : ServiceFirstRead.Layout) (reject : Nat) (fee : ServiceRouteSettlement.Fee)
    (token : Address) (p : Process) (peer to : Address) : Prop :=
  ∀ {prior n ex b launched}, Attempt (rules r p) l p token peer to r.exact prior n ex b launched →
    ReadReceipt j f prog r p b token peer prior ex launched (charge (budget fee p peer to)
      r.exact reject l.exit (snapshot p).balance n ex b.cpu.memory)

structure Reached (j : State) (f : World.Frame) (r : Hop) (p : Process) (peer : Address) : Prop where
  book : p.journal.ledger = (writeTransient j f.owner 0 1).ledger
  frame : p.env = {f with gas := p.env.gas}
  obs : ServiceRoutes.Observed j f r peer p.observations
  direct : r.lookup = false → peer.val = r.target (snapshot (start j f))

def resumePrice (j : State) (l : ServiceFirstRead.Layout) (reject : Nat) (token : Address) (r : Hop)
    (fee : ServiceRouteSettlement.Fee) : ServiceRoutes.Continue := fun p peer to =>
  ServiceRoutePrice.replay j p l.query reject l.exit l.gas l.ends token peer to r.exact
    ((rules r p).resume (budget fee p peer to) j)

theorem Reached.readFailures {fee : ServiceRouteSettlement.Fee} {l : ServiceFirstRead.Layout} (h : Reached j f r p peer)
    (src : Source prog r (snapshot (start j f)))
    (pass : passesAt (snapshot p) peer.val r.shared)
    (gate : Gate.Installed (j.ledger.code f.owner) reject)
    (parent : run j f = resumePrice j l reject token r fee p peer to) :
    ReadFailures j f prog r l reject fee token p peer to := by
  intro prior n ex fin launched failed
  have snap : snapshot p = snapshot (start j f) := by rw [snapshot,h.book,h.frame]; rfl
  have own : p.env.owner = f.owner := by rw [h.frame]
  obtain ⟨o,eq,restore,denied,record⟩ := rollback j fin (charge (budget fee p peer to)
      r.exact reject l.exit (snapshot p).balance n ex fin.cpu.memory)
  have rejected := failed.replay (reject:=reject) j (budget fee p peer to)
  refine ⟨o,parent.trans (rejected.trans eq),eq,restore,denied,?_⟩
  obtain ⟨prefixOk,bad,reads⟩ := failed.reads (reject:=reject) (by rw [own,h.book]; exact gate)
    (by rw [Gate.locked,h.book,own]; exact Gate.acquired (start j f))
  intro st slot
  obtain ⟨factory,extend⟩ := ServiceRouteSource.observedReads h.obs slot
  refine ⟨?_,?_⟩
  · rw [record,snap]
    cases launched
    · change fin.observations = p.observations ∧ _
      rw [show fin.observations = p.observations from reads]
      exact ⟨rfl,by simpa only [List.append_nil] using extend Reads.nil⟩
    · simp only [↓reduceIte,own] at reads
      obtain ⟨logs,seen,tail⟩ := reads
      rw [seen]
      exact extend tail
  · rw [←snap] at src
    exact src.failedRead (by rw [snap]; exact h.direct) pass prefixOk bad factory

/-- The exact charge of the generated check sequence, including the jump to
    REVERT. Running out of gas here still restores the outer journal. -/
noncomputable def Denial (path : ServiceRoutes.EntryPath r code reject find)
    (j : State) (f : World.Frame) (prog : Program) (b : Process) (x to : Address)
    (post : Process → Address → Address → Prop) : Prop :=
  let cost := (path.guard (snapshot b) x.val to.val b.cpu.memory).ticks
  if passesAt (snapshot b) x.val r.shared then
    cost ≤ b.env.gas → post (Gate.back b r.pricing [x.val,to.val] cost) x to
  else Receipt j f prog r b x (cost + 5)

def Continues (j : State) (f : World.Frame) (r : Hop) (k : ServiceRoutes.Continue)
    (post : Process → Address → Address → Prop) : Prop :=
  ∀ p peer to, Reached j f r p peer → passesAt (snapshot p) peer.val r.shared →
    run j f = k p peer to → post p peer to

private theorem afterGuard {path : ServiceRoutes.EntryPath r code reject find}
    {k : ServiceRoutes.Continue} {post : Process → Address → Address → Prop}
    (src : Source prog r (snapshot (start j f))) (h : Reached j f r b x)
    (parent : run j f = path.guarded j k to b x)
    (next : Continues j f r k post) : Denial path j f prog b x to post := by
  unfold Denial
  intro cost
  rw [ServiceRoutes.EntryPath.guarded] at parent
  split
  next passed =>
    intro paid
    rw [ite_eq_left passed,Market.Exact.low] at parent
    refine next _ _ _ ⟨h.book,?_,h.obs,h.direct⟩ passed (parent.trans (ite_eq_right (Nat.not_lt.mpr paid)))
    exact congrArg (fun e : World.Frame => {e with gas := b.env.gas - cost}) h.frame
  next bad =>
    rw [ite_eq_right bad] at parent
    have snap : snapshot b = snapshot (start j f) := by rw [snapshot,h.book,h.frame]; rfl
    exact receipt src parent h.obs h.direct (by rwa [snap] at bad)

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
    (j : State) (f : World.Frame) (prog : Program) (factory : Address) (gas : Nat)
    (post : Process → Address → Address → Prop) (g : Nat) : Prop :=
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
        Denial path j f prog (ServiceFind.back b gas factory asset r.resume [to.val] a n) (address n) to post
  else Denial path j f prog b asset to post

theorem checked (path : ServiceRoutes.EntryPath r code reject find)
    (registry : ServiceFind.Certificate code reject find gas input output)
    (src : Source prog r (snapshot (start j f))) {factory : Address}
    (img : j.ledger.code f.codeAt = code) (owner : f.codeAt = f.owner)
    (reg : r.lookup = true → (project j f.owner).current Find.slot = factory.val)
    (write : f.readOnly = false) {g : Nat} {k : ServiceRoutes.Continue}
    {post : Process → Address → Address → Prop} (next : Continues j f r k post)
    (parent : run j f = path.outcome j
      (atEntry j f g r.reader.finish (r.stack (snapshot (start j f)))) gas factory k) :
    Guarded path j f prog factory gas post g := by
  unfold Guarded
  intro d p b asset to enough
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
        intro left
        rw [value] at parent
        dsimp only at parent
        rw [ite_eq_right (Nat.not_lt.mpr left)] at parent
        let t := ServiceFind.back b gas factory asset r.resume [to.val] a n
        have ledger : t.journal.ledger = b.journal.ledger :=
          (StaticRead.ledger ran [r.resume,to.val]).trans (ServiceFind.readyLedger b gas asset r.resume [to.val])
        have stable : t.env = {b.env with gas := t.env.gas} := rfl
        have peer : (address n).val = n := Nat.mod_eq_of_lt (StaticRead.clean value)
        change run j f = path.guarded j k to t (address n) at parent
        refine afterGuard src ⟨ledger.trans book,?_,?_,by simp [yes]⟩ parent next
        · exact stable.trans (congrArg (fun e : World.Frame => {e with gas := t.env.gas}) env)
        rw [ServiceRoutes.Observed,ite_eq_left yes]
        refine ⟨q,factory,asset,a,reg yes,width,localOwner.trans pool,ran,?_,by rw [peer]; exact value,?_⟩
        · rw [← pool]; exact cov
        · change q.observations ++ _ = _
          rw [first,List.nil_append]
  next no =>
    rw [ite_eq_right no] at parent
    change run j f = path.guarded j k to b asset at parent
    refine afterGuard src ⟨rfl,rfl,?_,fun _ => width⟩ parent next
    rw [ServiceRoutes.Observed,ite_eq_right no]
    rfl

/-- This obligation ranges over every generated Hop in a checked program.
    Initial decoder failures are handled separately by Early.Failures. -/
def Failures (prog : Program) (code : EVM.Bytes) (ts : Targets) (hs : List Header)
    (hops : List Hop) (reject find gas collect : Nat) (l : ServiceFirstRead.Layout) : Prop :=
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
      ∃ fee, ServiceRouteSettlement.Paths code reject collect l.ends r fee ∧
        Resumed j f (fun g => path.outcome j (atEntry j f g r.reader.finish (r.stack d))
          gas factory (resumePrice j l reject token r fee))
          (Guarded path j f prog factory gas (ReadFailures j f prog r l reject fee token))

theorem resumePrice_agrees {sites : ServiceRoutes.Sites} {l : ServiceFirstRead.Layout}
    {collect : Nat} {fee : ServiceRouteSettlement.Fee}
    (prices : ServiceRoutePrice.Certificate code sites l.ends l.query reject l.exit l.gas)
    (paths : ServiceRouteSettlement.Paths code reject collect l.ends r fee)
    (hit : Region.sig (World.Pure.input f) = ServiceRoute.tag r.endpoint)
    (ready : ServiceRoutes.Ready code sites j f r token peer to p) :
    eval j p = resumePrice j l reject token r fee p peer to := by
  have ctx : ServiceRoutePrice.Site code token p :=
    ⟨ready.img,ready.slot,ready.balance,ready.rw,ready.size,ready.busy,ready.owner⟩
  have cpu := ready.cpu
  have tag : Region.sig (snapshot p).input = ServiceRoute.tag r.endpoint := by rw [ready.snap]; exact hit
  unfold resumePrice
  cases side : r.exact <;> rw [side] at cpu
  · refine prices.input ctx cpu (ready.positive side) j ((rules r p).resume (budget fee p peer to) j) ?_
    intro b x done
    exact ServiceFirstRead.resume paths prices.peer.gate tag done.img done.snap (by rw [side]; exact done.cpu) j
  · refine prices.output ctx cpu j ((rules r p).resume (budget fee p peer to) j) ?_
    intro b x n done
    exact ServiceFirstRead.resume paths prices.peer.gate tag done.img done.snap (by rw [side]; exact done.cpu) j

theorem certify {raw deps q ts receiver hs rs hops sites query collect settlements exit peerGas}
    (c : ServiceRouteSource.Certificate raw deps code q ts receiver hs rs hops find sites
      query collect settlements gas)
    (prices : ServiceRoutePrice.Certificate code sites settlements query (GatedBucket.rejectPC q) exit peerGas)
    (bounds : hops.all bounded = true) (src : Translation raw deps prog)
    (parsed : prog.valid = true ∧ prog.base.contract = DSL.Exchange.contract) :
    Failures prog code ts hs hops (GatedBucket.rejectPC q) find gas collect ⟨query,exit,peerGas,settlements⟩ := by
  intro r mem j f token factory img native hit owner cash slot reg
  let l := ServiceFirstRead.Layout.mk query exit peerGas settlements
  obtain ⟨fee,paths⟩ := ServiceRouteSettlement.paths (sites:=settlements) (c.routes.priced r mem)
  let k := resumePrice j l (GatedBucket.rejectPC q) token r fee
  have agree : ∀ p peer to, ServiceRoutes.Ready code sites j f r token peer to p →
      eval j p = k p peer to := by
    intro p peer to ready
    exact resumePrice_agrees (l:=l) prices paths hit ready
  obtain ⟨h,member,matched,before,path⟩ := c.methods src r mem j f token factory img native hit
    owner cash slot reg k agree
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
  refine ⟨c.routes.paths r mem,fee,paths,path.resume ⟨admit,ok⟩ free ?_⟩
  intro g parent
  refine checked (c.routes.paths r mem) c.registry link img owner reg write ?_ parent
  intro p peer to reached passed ran
  exact reached.readFailures link passed (by rw [←owner,img]; exact prices.peer.gate) ran

end FormalEVM.IR.Auto.ServiceRouteRefusal
