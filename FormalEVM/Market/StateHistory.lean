import FormalEVM.IR.Auto.ServiceRevertHistory
import FormalEVM.IR.Auto.ServiceRouteObservations
import FormalEVM.IR.Auto.ServiceTradeRevert
import FormalEVM.DSL.Exchange.Sources
import FormalEVM.Market.Selection
import FormalEVM.Market.BasePost
import FormalEVM.Market.SwapResult
import FormalEVM.Market.InheritedReturn
import FormalEVM.Market.LocalOutcomes
import FormalEVM.Market.QuoteRevert
import FormalEVM.Market.LiquidityReturn
import FormalEVM.Market.LiquidityRevert

/-! Compose the generated replay stages at the call boundary. The caller
    supplies neither the selected role nor its poststate. Failed frames
    have full journal rollback. The specific DSL reasons for failure are
    covered separately by Checked, to the extent stated there. -/
namespace FormalEVM.Market.Replay
open IR IR.Auto DSL.Exchange.Full World World.Execution
open ServiceReplay (SuccessRule FromCreation Returned Protection)

set_option maxRecDepth 16000
set_option maxHeartbeats 500000
attribute [local irreducible] run project

structure StateAt (p : DSL.Service.Program) (live : LP.Scope)
    (st : EVM.Storage.State) (s : DSL.State) : Prop where
  represented : Exchange.Represents live st s
  valid : DSL.Exchange.Valid s
  clean : DSL.Ambient.Clean s
  invariant : p.base.contract.invariant s

def Inputs (live : LP.Scope) (j : State) (f : Frame) : Prop :=
  (Exchange.ambient j f).Valid ∧
  ∀ m, Exchange.Decodes m (Pure.input f) → Exchange.Uses live (context j f) (Pure.input f) m

def Preserves (j : State) (f : Frame) (s : DSL.State) (o : Outcome) (t : DSL.State) : Prop :=
  t = s ∧ (project o.pending f.owner).current = (project j f.owner).current

def Swapped (actions : List Nat) (p : DSL.Service.Program)
    (j : State) (f : Frame) (s : DSL.State) (o : Outcome) (t : DSL.State) : Prop :=
  Preserves j f s o t ∧ o.pending.ledger.state.transient f.owner 0 = 0 ∧
    SwapResult actions p j f s o

def Applied (actions : List Nat) (w : Witness) (p : DSL.Service.Program) (live : LP.Scope)
    (j : State) (f : Frame) (s : DSL.State) (o : Outcome) (t : DSL.State) : Prop :=
  (f.data = [] ∧ w.protection f = .gated ∧ Swapped actions p j f s o t) ∨
  ∃ r ∈ w.roles, Chosen p (Pure.input f) (w.describe r) ∧ w.protection f = r.protection ∧
    match r with
    | .getter m => Preserves j f s o t ∧ BaseReturn j f s o t m ∧ Returned p j f s o t
    | .quote r => Preserves j f s o t ∧ QuoteReturn j f s o r ∧ Returned p j f s o t
    | .direct _ | .routed _ => Swapped actions p j f s o t
    | .update m => BaseReturn j f s o t m ∧ Returned p j f s o t
    | .liquidity m => Returned p j f s o t ∧ ∃ words, o.exit = .returned (words.flatMap (EVM.write 32)) ∧
        LiquidityResult actions w p live j f s o t m words

def StateHistory (actions : List Nat) (boot body : EVM.Bytes) (base total : Nat) (w : Witness)
    (deps : DSL.Service.Imports := imports) (source : List Nat := actions) :=
  ∀ {p}, DSL.Service.Translation source deps p → ∀ {live}, LP.Separate live →
    FromCreation boot body base total p (Inputs live) (StateAt p live) (Applied actions w p live) DSL.empty

variable {actions : List Nat} {boot body : EVM.Bytes} {base total : Nat} {w : Witness}
  {p : DSL.Service.Program} {live : LP.Scope}

theorem Swapped.returned {j f s o t} (h : Swapped actions p j f s o t) : Returned p j f s o t := by
  rw [h.1.1]
  exact h.2.2.returned

/-- Every successful entry, including the empty-calldata receiver, satisfies
    the same source-level relation for its actual decoded call. -/
theorem Applied.result {j f s o t} (h : Applied actions w p live j f s o t) :
    Returned p j f s o t := by
  rcases h with ⟨_,_,swap⟩ | ⟨r,_,_,_,post⟩
  · exact swap.returned
  cases r with
  | getter _ | quote _ => exact post.2.2
  | update _ => exact post.2
  | direct _ | routed _ => exact Swapped.returned post
  | liquidity _ => exact post.1

theorem Applied.returnBytes {j f s o t} (h : Applied actions w p live j f s o t) :
    ∃ words : List Nat, o.exit = .returned (words.flatMap (EVM.write 32)) := by
  obtain ⟨_,words,_,_,bytes⟩ := h.result
  exact ⟨words,bytes⟩

/-- Successful and reverted calls expose the same protection property,
    indexed by the policy recovered by the checked selector table. -/
theorem Applied.protected {j f s o t} (h : Applied actions w p live j f s o t) :
    (w.protection f).holds j f.owner o.observed := by
  rcases h with ⟨_,mode,swap⟩ | ⟨r,_,_,mode,post⟩ <;> rw [mode]
  · exact swap.2.2.blocked
  cases r with
  | getter _ | update _ =>
    first | obtain ⟨_,_,_,_,_,empty⟩ := post.2.1 | obtain ⟨_,_,_,_,_,empty⟩ := post.1
    exact fun v mem => False.elim (by simp [empty] at mem)
  | direct _ | routed _ => exact post.2.2.blocked
  | quote _ =>
    obtain ⟨_,_,_,_,read,_⟩ := post.2.1
    exact ⟨_,_,read.tree⟩
  | liquidity _ =>
    obtain ⟨_,_,_,lp⟩ := post
    exact lp.accounting.blocked

theorem StateAt.same {a b : EVM.Storage.State} {s} (st : StateAt p live a s)
    (slots : b.current = a.current) : StateAt p live b s :=
  ⟨st.represented.same slots,st.valid,st.clean,st.invariant⟩

theorem Checked.stateStep (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p) (sep : LP.Separate live) :
    SuccessRule body p (Inputs live) (StateAt p live) (Applied actions w p live) := by
  intro j f s o image fit atEntry ran ok free admitted
  obtain ⟨owner,img,native⟩ := image
  obtain ⟨env,uses⟩ := fit
  have rep := atEntry.represented
  have valid := atEntry.valid
  have clean := atEntry.clean
  have invariant : ∀ {t}, DSL.Exchange.Valid t → p.base.contract.invariant t := by
    rw [(h.program src).2]
    exact fun v => v.pre
  have direct {call : ServiceTradeEntry.Call} (sel : ServiceTradeEntry.Selected w.trades call f) :=
    h.directResult src sel img native owner env.balance env.payment valid rep clean ran ok
  rcases h.select src admitted with ⟨empty,mode⟩ | ⟨r,mem,c,mode⟩
  · obtain ⟨same,unlock,result⟩ := direct (call := none) empty
    exact ⟨s,.inl ⟨empty,mode,⟨rfl,same⟩,unlock,result⟩,atEntry.same same⟩
  cases r with
  | getter m =>
    have decoded := h.decodeGetter src admitted (Witness.member mem) c
    obtain ⟨effect,same⟩ := h.getterResult (Witness.member mem) img native free decoded rep valid
      (uses _ decoded) ran ok
    obtain ⟨_,_,model,bytes,_⟩ := id effect
    have ret := h.localReturned src (.inl (Witness.member mem)) c decoded env valid clean clean model bytes
    exact ⟨s,.inr ⟨_,mem,c,mode,⟨rfl,same⟩,effect,ret⟩,atEntry.same same⟩
  | update m =>
    have decoded := h.decodeUpdate src admitted (Witness.member mem) c
    obtain ⟨t,effect,v,blank,next⟩ := h.updateResult (Witness.member mem) img native free decoded
      rep valid clean sep (uses _ decoded) ran ok
    obtain ⟨_,_,model,bytes,_⟩ := id effect
    have ret := h.localReturned src (.inr (Witness.member mem)) c decoded env valid clean blank model bytes
    exact ⟨t,.inr ⟨_,mem,c,mode,effect,ret⟩,next,v,blank,invariant v⟩
  | quote r =>
    obtain ⟨effect,same⟩ := h.quoteResult (r := r) (Witness.member mem) img native
      c.hit rep valid clean env ran ok
    obtain ⟨_,_,_,_,_,bytes,model,_⟩ := id effect
    have ret := h.quoteReturned (r := r) src (h.quoteLookup (Witness.member mem)) c admitted model bytes
    exact ⟨s,.inr ⟨_,mem,c,mode,⟨rfl,same⟩,effect,ret⟩,atEntry.same same⟩
  | direct r =>
    obtain ⟨same,unlock,result⟩ := direct (call := some r) ⟨Witness.member mem,c.hit⟩
    exact ⟨s,.inr ⟨_,mem,c,mode,⟨rfl,same⟩,unlock,result⟩,atEntry.same same⟩
  | routed r =>
    obtain ⟨same,unlock,result⟩ := h.routedResultPost src r (Witness.member mem) img native c.hit owner
      env.balance valid rep clean ran ok
    exact ⟨s,.inr ⟨_,mem,c,mode,⟨rfl,same⟩,unlock,result⟩,atEntry.same same⟩
  | liquidity m =>
    obtain ⟨t,words,bytes,effect,blank,next,v,_⟩ := h.liquidityResult src m img owner native c.hit rep valid clean
      env.balance env.payment ran ok
    have ret := h.liquidityReturned (m := m) src c rep env valid clean bytes effect
    exact ⟨t,.inr ⟨_,mem,c,mode,ret,words,bytes,effect⟩,next,v,blank,invariant v⟩

theorem Checked.stateHistory (h : Checked actions boot body base total w) :
    StateHistory actions boot body base total w := by
  intro p src live sep
  apply h.safety.fromCreation h.entry.creation src (h.stateStep src sep) StateAt.same
  intro addr access
  have empty := DSL.Exchange.Valid.empty
  exact ⟨(Exchange.Represents.empty live).same rfl,empty,DSL.Ambient.clean_empty,
    by rw [(h.program src).2]; exact empty.pre⟩

/-- These are the two local roles in Witness.describe. Their endpoint
    depends only on the inherited method, independently of the witness. -/
inductive LocalBudget (live : LP.Scope) (m : Exchange.Method) : Nat → Prop where
  | getter (mem : m ∈ GetterReplay.methods) : LocalBudget live m 2942
  | update (mem : m ∈ UpdateReplay.methods) (sep : LP.Separate live) : LocalBudget live m 76115

/-- Bind the compiled stages to all three actual source files. In particular
    neither equality of two failed parses nor a vacuous history suffices. -/
structure Required (lp exchange actions : List Nat) (boot body : EVM.Bytes) (base total : Nat) : Prop where
  parsed : ∃ p, DSL.Service.Translation actions (dependencies lp exchange) p ∧ p.valid = true
  safety : ServiceReplay.Safety actions (dependencies lp exchange) body
  localOutcomes : ∀ {p live j f s m cap},
    DSL.Service.Translation actions (dependencies lp exchange) p → LocalBudget live m cap →
    Chosen p (Pure.input f) (ServiceRoute.endpoint (Exchange.method m)) →
    ¬ ServiceReplay.denied p (Pure.input f) →
    j.ledger.code f.codeAt = body → Calls.precompile f.codeAt = false →
    ¬ Gate.locked j f.owner → Inputs live j f → StateAt p live (project j f.owner) s →
    cap ≤ f.gas → LocalOutcomes p live j f s m cap
  checked : ∃ standalone w, Sources lp exchange actions standalone ∧ Checked standalone boot body base total w ∧
    ServiceReplay.Early.Failures actions (dependencies lp exchange) body w.early ∧
    StateHistory standalone boot body base total w (dependencies lp exchange) actions

/-- The initial checks and the tests after a registry lookup come from
    one witness and the same user-supplied program as the deployment. -/
theorem Required.routedRefusals {lp exchange}
    (h : Required lp exchange actions boot body base total) {p}
    (src : DSL.Service.Translation actions (dependencies lp exchange) p) :
    ∃ standalone w, Sources lp exchange actions standalone ∧ Checked standalone boot body base total w ∧
      ServiceReplay.Early.Failures actions (dependencies lp exchange) body w.early ∧
      ServiceRouteRefusal.Failures p body w.targets w.gates w.hops w.reject w.find w.factoryGas w.collect
        ⟨w.query,w.priceExit,w.peerQuote,w.settlements⟩ ∧
      ServiceCollection.Failures p body w.targets w.gates w.hops w.reject w.find w.factoryGas w.collect
        w.perform w.transferGas ⟨w.query,w.priceExit,w.peerQuote,w.settlements⟩ := by
  obtain ⟨raw,w,sources,checked,early,_⟩ := h.checked
  have translated := sources.translation.mp src
  exact ⟨raw,w,sources,checked,early,checked.routedRefusals translated,checked.routedCollection translated⟩

theorem Checked.deliver {lp exchange source} (h : Checked actions boot body base total w)
    (src : Sources lp exchange source actions) : Required lp exchange source boot body base total := by
  obtain ⟨p,tr,valid,_⟩ := h.entry.source
  refine ⟨⟨p,src.translation.mpr tr,valid⟩,
    ⟨h.safety.rollback,h.safety.locked,fun {_} parsed => h.safety.abi (src.translation.mp parsed)⟩,
    ?_,actions,w,src,h,fun {_} parsed => h.earlyFailures (src.translation.mp parsed),
    fun {_} parsed => h.stateHistory (src.translation.mp parsed)⟩

  intro p live j f s m cap parsed budget selected allowed img native free fit st gas
  have tr := src.translation.mp parsed
  cases budget with
  | getter mem =>
    exact h.getterOutcomes tr mem selected allowed img native free fit.1 st.represented st.valid
      st.clean (fit.2 _ (h.decodeGetter tr allowed mem selected)) gas
  | update mem sep =>
    exact h.updateOutcomes tr mem selected allowed img native free fit.1 st.represented st.valid
      st.clean (fit.2 _ (h.decodeUpdate tr allowed mem selected)) sep gas

/-- Recover header acceptance from ABI admission and the dispatch table
    for a named method with all argument checks in the decoder. -/
theorem Chosen.accepts {d : Snapshot} {e : DSL.Service.Endpoint}
    (c : Chosen p d.input e) (allowed : ¬ ServiceReplay.denied p d.input)
    {h : ServiceReplay.Header} {ts : ServiceReplay.Targets}
    (matched : h.matchesSource p ts e = true) (before : h.before = none) :
    h.accepts d = true ∧ ServiceReplay.fits e.types d.input := by
  obtain ⟨header,typed⟩ := c.header allowed matched
  exact ⟨by simp only [ServiceReplay.Header.accepts,before,decide_eq_true header,Bool.and_true],typed⟩

open ServiceTradeEntry in
private theorem Checked.directRevert (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p) {j f s o bs}
    (img : ServiceReplay.Installed body j f) (fit : Inputs live j f)
    (st : StateAt p live (project j f.owner) s)
    (ran : run j f = some o) (stop : o.exit = .reverted bs)
    (free : ¬ Gate.locked j f.owner) (call : ServiceTradeEntry.Call)
    (sel : Selected w.trades call f) (acc : accepted call (snapshot (start j f))) :
    ServiceReplay.SourceRevert p j f s o bs := by
  let token : Address := ⟨DSL.Exchange.token s,st.valid.metadata.token⟩
  obtain ⟨model,⟨g,eq⟩,_,_⟩ := h.swap (token:=token) src sel img.image img.native
    st.represented.token img.direct fit.1.balance fit.1.payment
  rw [ite_eq_left acc,ite_eq_right free,ran] at eq
  have path := (Revert.low eq.symm stop).2
  let d := snapshot (start j f)
  let t := trade call d
  let to : Address := ⟨t.recipient % 2^160, Nat.mod_lt _ (by decide)⟩
  let b := ServiceTradeEntry.entry j f w.locks call g
  obtain ⟨args,agree⟩ := model acc
  obtain ⟨verified,shape⟩ := h.program src
  have action := ServiceTradeHistory.reduce (certify h.direct) src sel acc h.directLimits rfl
  have installed : j.ledger.code f.owner = body := by rw [←img.direct]; exact img.image
  obtain ⟨rw,empty,rs,tr,trace,post⟩ := ServiceTradeRefusal.Source.reverted
    (raw := actions) (deps := imports) (b := b) (token := token) (to := to) (call := call)
    (resume := (w.priceSites t.direction t.exact).resume) (perform := w.perform)
    (gas := w.transferGas) (sendEth := w.sendEth) (collect := w.collect)
    (ethPaid := w.ethPaid) (tokenPaid := w.tokenPaid)
    ⟨action,verified,shape,args,fit.1,f.sender.isLt,agree⟩
    (h.direct.reserves.site t.direction t.exact) img.image installed st.represented.token rfl
    img.direct (Nat.mod_eq_of_lt args.recipient) h.settlement.tokens.shared
    rfl st.clean st.valid path stop
  change f.readOnly = false at rw
  refine ⟨empty,rs,tr,trace,?_⟩
  have key : ServiceRoute.route p (Pure.input f) = _ := args.resolved
  rw [rw,key]
  exact post

open ServiceTradeEntry ServiceTrades ServiceReplay DSL.Exchange in
private theorem directAccepted {r : Route} {d : Snapshot}
    (size : 4 + 32*r.endpoint.types.length ≤ d.input.data.length)
    (value : r.ether = true ∨ d.input.value = 0)
    (typed : fits r.endpoint.types d.input) (passed : passes d r.guards) :
    accepted (some r) d := by
  refine ⟨size,value,?_,passed⟩
  intro recipient
  unfold fits at typed
  rw [←words r d] at typed
  cases dir : r.ether <;>
    simp [Route.endpoint,Trade.Build.entry,Trade.Build.types,Route.order,Route.index,
      order,Trade.Order.args,dir,recipient,DSL.Ty.fits,arg,full,
      -List.all_eq_true, -Nat.reducePow] at typed ⊢ <;> exact typed

private theorem Checked.routedRevert (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p) {j f s o bs}
    (img : ServiceReplay.Installed body j f) (fit : Inputs live j f)
    (st : StateAt p live (project j f.owner) s)
    (pre : p.base.contract.invariant ((Exchange.ambient j f).inject s))
    (ran : run j f = some o) (stop : o.exit = .reverted bs)
    (free : ¬ Gate.locked j f.owner) (allowed : ¬ ServiceReplay.denied p (Pure.input f))
    (r : ServiceRoutes.Hop) (mem : r ∈ w.hops) (chosen : Chosen p (Pure.input f) r.endpoint) :
    ServiceReplay.SourceRevert p j f s o bs := by
  have hit := chosen.hit
  let d := snapshot (start j f)
  by_cases guards : ServiceReplay.passes d r.reader.guards
  · obtain ⟨_,_,shape,_⟩ := h.routedSource.entries src r mem
    have types : r.endpoint.types = r.reader.types := shape.types.symm.trans shape.abi
    obtain ⟨head,_,matched,before,entry⟩ := h.routed.methods src r mem j f img.image img.native hit
    obtain ⟨pass,typed⟩ := chosen.accepts (d:=d) allowed matched before
    rw [types] at typed
    have valid : r.valid d := ⟨typed,guards⟩
    -- A static attempt to acquire the lock exits exceptionally. An
    -- actual REVERT after admission rules out that case and low gas.
    have writable : f.readOnly = false := by
      obtain ⟨g,eq⟩ := entry
      rw [ite_eq_left ⟨pass,valid⟩,ite_eq_right free,ran] at eq
      have tail := (Revert.low eq.symm stop).2
      unfold ServiceRoutes.Hop.proceed at tail
      exact Bool.eq_false_iff.mpr (Revert.low tail stop).1
    let token : Address := ⟨DSL.Exchange.token s,st.valid.metadata.token⟩
    let factory : Address := ⟨DSL.Exchange.factory s,st.valid.metadata.factory⟩
    obtain ⟨_,_,match',before',collect⟩ := h.routedCollection src r mem j f token factory
      img.image img.native hit img.direct fit.1.balance st.represented.token (fun _ => st.represented.factory)
    obtain ⟨_,_,_,reverted,_⟩ := collect (chosen.accepts (d:=d) allowed match' before').1 valid free writable
    obtain ⟨empty,_,post⟩ := reverted _ _ ran stop
    obtain ⟨rs,tr,trace,failed⟩ := post s (fun _ => st.represented.factory.symm) st.clean st.valid rfl
    refine ⟨empty,rs,tr,trace,?_⟩
    rw [writable]
    exact failed
  · have row : (⟨some r.endpoint,r.reader.guards⟩ : ServiceReplay.Early) ∈ w.early := by
      simp only [Witness.early,List.mem_cons,List.mem_append,List.mem_map]
      exact .inr (.inl (.inr ⟨r,mem,rfl⟩))
    obtain ⟨_,key,_⟩ := chosen.args
    have rejected := h.earlyFailures src _ row img.image img.native (congrArg Prod.fst key) guards
    exact rejected.sourceRevert fit.1 st.clean pre ran stop

/-- Invert dispatch once for the selected role. The checked table determines
    the handler independently of names, argument values and gas. -/
theorem Checked.classifiedRule (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p) (sep : LP.Separate live) :
    ServiceReplay.RevertRule body p (Inputs live) (StateAt p live) w.protection := by
  have pre {j f s} (fit : Inputs live j f) (st : StateAt p live (project j f.owner) s) :
      p.base.contract.invariant ((Exchange.ambient j f).inject s) := by
    rw [(h.program src).2]
    exact (st.valid.inject fit.1).pre
  apply h.safety.revertRule src (fun fit st => ⟨fit.1,st.clean,pre fit st⟩)
  intro j f s o bs img fit st ran stop free allowed
  rcases h.select src allowed with ⟨empty,mode⟩ | ⟨r,mem,chosen,mode⟩
  · rw [mode]
    by_cases acc : 0 < f.value
    · exact h.directRevert src img fit st ran stop free none empty acc
    · have rejected := h.earlyFailures src ⟨none,[.value]⟩ (List.mem_cons_self)
        img.image img.native (congrArg Prod.fst (ServiceRoute.empty empty)) (fun ok => acc ok.1)
      exact rejected.sourceRevert fit.1 st.clean (pre fit st) ran stop
  rw [mode]
  have hit := chosen.hit
  have inherited {m} (localMem : m ∈ GetterReplay.methods ∨ m ∈ UpdateReplay.methods)
      (c : Chosen p (Pure.input f) (ServiceRoute.endpoint (Exchange.method m))) :=
    (h.localCalls src localMem c allowed img free fit.1 st.represented st.valid st.clean
      (fit.2 m) sep ran).2 stop
  cases r
  case getter => exact inherited (.inl (Witness.member mem)) chosen
  case update => exact inherited (.inr (Witness.member mem)) chosen
  case direct r =>
    have member : r ∈ w.trades := Witness.member mem
    let d := snapshot (start j f)
    by_cases guards : ServiceReplay.passes d r.guards
    · let token : Address := ⟨DSL.Exchange.token s,st.valid.metadata.token⟩
      obtain ⟨head,m,matched,_⟩ := h.direct.methods src r member j f token
        img.image img.native hit st.represented.token
      obtain ⟨_,width,pay,before⟩ := ServiceTradeEntry.linked h.direct src member m matched
      obtain ⟨pass,typed⟩ := chosen.accepts (d:=d) allowed matched before
      simp only [ServiceReplay.Header.accepts,width,pay,before,Bool.and_true,decide_eq_true_eq] at pass
      exact h.directRevert src img fit st ran stop free (some r) ⟨member,hit⟩
        (directAccepted pass.1 pass.2 typed guards)
    · have row : (⟨some r.endpoint,r.guards⟩ : ServiceReplay.Early) ∈ w.early := by
        simp only [Witness.early,List.mem_cons,List.mem_append,List.mem_map]
        exact .inr (.inl (.inl ⟨r,member,rfl⟩))
      obtain ⟨_,key,_⟩ := chosen.args
      have rejected := h.earlyFailures src _ row img.image img.native (congrArg Prod.fst key) guards
      exact rejected.sourceRevert fit.1 st.clean (pre fit st) ran stop
  case routed r =>
    exact h.routedRevert src img fit st (pre fit st) ran stop free allowed r (Witness.member mem) chosen
  case liquidity =>
    exact h.liquidityRevert src chosen img st.represented fit.1 st.valid st.clean ran stop free allowed
  case quote =>
    exact h.quoteRevert src (Witness.member mem) chosen allowed img free fit.1
      st.represented st.valid st.clean ran stop

/-- All observation paths for the selected classes, independent of status.
    The child can consume arbitrary gas and return arbitrary bytes. -/
theorem Checked.allOutcomes (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p) (sep : LP.Separate live) :
    ServiceReplay.AllOutcomes body p (Inputs live) w.protection w.allExits := by
  apply (h.stateHistory src sep).allOutcomes h.safety src
  intro j f s o img fit st ran free allowed covered
  unfold Witness.allExits at covered
  unfold Witness.protection
  have direct (call : ServiceTradeEntry.Call) (sel : ServiceTradeEntry.Selected w.trades call f) :
      Observations.Safe f.owner o.observed := by
    let token : Address := ⟨DSL.Exchange.token s,st.valid.metadata.token⟩
    obtain ⟨_,entry,_,_⟩ := h.swap (token:=token) src sel img.image img.native
      st.represented.token img.direct fit.1.balance fit.1.payment
    refine Observations.entered entry ran ?_
    intro g eq
    let b := ServiceTradeEntry.entry j f w.locks call g
    exact Observations.trade (p:=b) h.settlement.tokens.shared img.image img.direct
      (Protection.noCalls .gated j f.owner) eq
  rcases h.selected src allowed with ⟨empty,row⟩ | ⟨r,mem,c,row⟩
  · rw [row]; exact direct none empty
  rw [row] at covered ⊢
  have inherited {m} (localMem : m ∈ GetterReplay.methods ∨ m ∈ UpdateReplay.methods)
      (chosen : Chosen p (Pure.input f) (ServiceRoute.endpoint (Exchange.method m))) :=
    (h.localCalls src localMem chosen allowed img free fit.1 st.represented st.valid st.clean
      (fit.2 m) sep ran).1
  cases r with
  | getter m =>
    rw [inherited (.inl (Witness.member mem)) c]
    exact Protection.noCalls _ _ _
  | update m =>
    rw [inherited (.inr (Witness.member mem)) c]
    exact Protection.noCalls _ _ _
  | quote r =>
    let token : Address := ⟨DSL.Exchange.token s,st.valid.metadata.token⟩
    rw [h.quotes.quotes r (Witness.member mem) j f token img.image img.native c.hit
      st.represented.token fit.1.balance] at ran
    exact ServiceQuotes.receipt_protected ran
  | direct r => exact direct (some r) ⟨Witness.member mem,c.hit⟩
  | routed r =>
    let token : Address := ⟨DSL.Exchange.token s,st.valid.metadata.token⟩
    let factory : Address := ⟨DSL.Exchange.factory s,st.valid.metadata.factory⟩
    obtain ⟨fee,_,cert⟩ := h.routedSwap r (Witness.member mem)
    obtain ⟨_,_,_,_,entry⟩ := cert src j f token factory img.image img.native c.hit
      img.direct fit.1.balance st.represented.token (fun _ => st.represented.factory)
    refine Observations.entered entry ran ?_
    intro g eq
    let b := ServiceReplay.atEntry j f g r.reader.finish (r.stack (snapshot (start j f)))
    refine Observations.route (p:=b) h.settlement.tokens.shared ?_ img.image img.direct
      (Protection.noCalls .gated j f.owner) eq
    intro q peer to
    unfold Witness.routedSwap
    dsimp only
    cases r.exact
    · exact Observations.input h.settlement.tokens.shared
        (fun _ _ _ => Observations.routedSettlement h.settlement.tokens.shared)
    · exact Observations.output h.settlement.tokens.shared
        (fun _ _ _ => Observations.routedSettlement h.settlement.tokens.shared)
  | liquidity _ => contradiction

/-- The history and the rejection classifier use the same generated
    selectors, translated imports and representation of persistent state. -/
theorem Required.classifiedHistory {lp exchange}
    (h : Required lp exchange actions boot body base total)
    (src : DSL.Service.Translation actions (dependencies lp exchange) p) :
    ∃ standalone w, Sources lp exchange actions standalone ∧
      StateHistory standalone boot body base total w (dependencies lp exchange) actions ∧
      ∀ {live}, LP.Separate live →
        ServiceReplay.RevertHistory body p (Inputs live) (StateAt p live) w.protection := by
  obtain ⟨raw,w,sources,checked,_,history⟩ := h.checked
  exact ⟨raw,w,sources,history,fun {_} sep =>
    (history src sep).reverts (checked.classifiedRule (sources.translation.mp src) sep)⟩

theorem Required.protectedHistory {lp exchange}
    (h : Required lp exchange actions boot body base total)
    (src : DSL.Service.Translation actions (dependencies lp exchange) p) :
    ∃ standalone w, Sources lp exchange actions standalone ∧
      StateHistory standalone boot body base total w (dependencies lp exchange) actions ∧
      ∀ {live}, LP.Separate live → ServiceReplay.ProtectedHistory body (Inputs live) w.protection ∧
        ServiceReplay.AllOutcomes body p (Inputs live) w.protection w.allExits := by
  obtain ⟨raw,w,sources,checked,_,history⟩ := h.checked
  refine ⟨raw,w,sources,history,?_⟩
  intro live sep
  have parsed := sources.translation.mp src
  have deployed := history src sep
  exact ⟨deployed.protected (fun step => step.protected)
    (deployed.reverts (checked.classifiedRule parsed sep)),checked.allOutcomes parsed sep⟩

end FormalEVM.Market.Replay
