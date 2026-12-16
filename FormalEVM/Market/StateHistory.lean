import FormalEVM.IR.Auto.ServiceStateHistory
import FormalEVM.DSL.Exchange.Sources
import FormalEVM.Market.Selection
import FormalEVM.Market.BasePost
import FormalEVM.Market.SwapResult
import FormalEVM.Market.InheritedReturn
import FormalEVM.Market.LocalOutcomes
import FormalEVM.Market.LiquidityReturn
import FormalEVM.Market.LiquidityRefusal

/-! Compose the generated replay stages at the call boundary. The caller
    supplies neither the selected role nor its poststate. Failed frames
    have full journal rollback. The specific DSL reasons for failure are
    covered separately by Checked, to the extent stated there. -/
namespace FormalEVM.Market.Replay
open IR IR.Auto DSL.Exchange.Full World World.Execution
open ServiceReplay (SuccessRule FromCreation Returned)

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
  (f.data = [] ∧ Swapped actions p j f s o t) ∨
  ∃ r ∈ w.roles, Chosen p (Pure.input f) (w.describe r) ∧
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
  rcases h with ⟨_,swap⟩ | ⟨r,_,_,post⟩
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
  rcases h.select src admitted with empty | ⟨r,mem,c⟩
  · obtain ⟨same,unlock,result⟩ := direct (call := none) empty
    exact ⟨s,.inl ⟨empty,⟨rfl,same⟩,unlock,result⟩,atEntry.same same⟩
  cases r with
  | getter m =>
    have decoded := h.decodeGetter src admitted (Witness.member mem) c
    obtain ⟨effect,same⟩ := h.getterResult (Witness.member mem) img native free decoded rep valid
      (uses _ decoded) ran ok
    obtain ⟨_,_,model,bytes,_⟩ := id effect
    have ret := h.localReturned src (.inl (Witness.member mem)) c decoded env valid clean clean model bytes
    exact ⟨s,.inr ⟨_,mem,c,⟨rfl,same⟩,effect,ret⟩,atEntry.same same⟩
  | update m =>
    have decoded := h.decodeUpdate src admitted (Witness.member mem) c
    obtain ⟨t,effect,v,blank,next⟩ := h.updateResult (Witness.member mem) img native free decoded
      rep valid clean sep (uses _ decoded) ran ok
    obtain ⟨_,_,model,bytes,_⟩ := id effect
    have ret := h.localReturned src (.inr (Witness.member mem)) c decoded env valid clean blank model bytes
    exact ⟨t,.inr ⟨_,mem,c,effect,ret⟩,next,v,blank,invariant v⟩
  | quote r =>
    obtain ⟨effect,same⟩ := h.quoteResult (r := r) (Witness.member mem) img native
      c.hit rep valid clean env ran ok
    obtain ⟨_,_,_,_,_,bytes,model,_⟩ := id effect
    have ret := h.quoteReturned (r := r) src (h.quoteLookup (Witness.member mem)) c admitted model bytes
    exact ⟨s,.inr ⟨_,mem,c,⟨rfl,same⟩,effect,ret⟩,atEntry.same same⟩
  | direct r =>
    obtain ⟨same,unlock,result⟩ := direct (call := some r) ⟨Witness.member mem,c.hit⟩
    exact ⟨s,.inr ⟨_,mem,c,⟨rfl,same⟩,unlock,result⟩,atEntry.same same⟩
  | routed r =>
    obtain ⟨same,unlock,result⟩ := h.routedResultPost src r (Witness.member mem) img native c.hit owner
      env.balance valid rep clean ran ok
    exact ⟨s,.inr ⟨_,mem,c,⟨rfl,same⟩,unlock,result⟩,atEntry.same same⟩
  | liquidity m =>
    obtain ⟨t,words,bytes,effect,blank,next,v,_⟩ := h.liquidityResult src m img owner native c.hit rep valid clean
      env.balance env.payment ran ok
    have ret := h.liquidityReturned (m := m) src c rep env valid clean bytes effect
    exact ⟨t,.inr ⟨_,mem,c,ret,words,bytes,effect⟩,next,v,blank,invariant v⟩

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

end FormalEVM.Market.Replay
