import FormalEVM.IR.Auto.ServiceTradeTiming
import FormalEVM.IR.Auto.ServiceTradeEntry
import FormalEVM.IR.Auto.Batch.FrameCost

/-! Price a selected trade from the open gate through dispatch, ABI checks and
    source guards. The lock itself belongs to the continuation. -/
namespace FormalEVM.IR.Auto.ServiceTradeEntry
open DSL.Service DSL.Exchange DSL.Exchange.Full EVM World.Execution ServiceReplay
open FormalEVM.World hiding Bytes
open ServiceTrades (Route guardCost GuardCosts)
set_option maxRecDepth 600

def prefixCost (q : Bucket.Plan) (receiver : Nat) (hs : List Header) (costs : GuardCosts)
    (call : Call) : Nat :=
  match call with
  | none => Batch.Timed.Calls.routing q 0 + guardCost costs receiver
  | some r =>
    Batch.Timed.Calls.routing q (ServiceRoute.tag r.endpoint) +
      ((hs.find? (·.name == r.name)).map Header.gas).getD 0 + guardCost costs r.start

variable {raw : List Nat} {deps : Imports} {code : Bytes} {q : Bucket.Plan}
  {ts : Targets} {receiver query : Nat} {hs : List Header} {rs : List Route}
  {locks : ServiceReserve.Sites} {p : Program} {call : Call} {costs : GuardCosts}
  {j : State} {f : World.Frame} {token : Address}

/-- Lookup for the price and the decoder must select the same header, whose
    continuation is the start of the priced guard path. -/
private theorem headerAt {r : Route} {h : Header}
    (c : ServiceTrades.Execution raw deps code q ts receiver hs rs query locks)
    (src : Translation raw deps p) (mem : r ∈ rs) (m : h ∈ hs)
    (bound : h.matchesSource p ts r.endpoint = true) :
    hs.find? (·.name == r.name) = some h ∧ h.body = r.start := by
  have names := c.admitted.matched
  have routes := c.parsed
  unfold headers at names
  unfold ServiceTrades.linked at routes
  rw [translated src] at names routes
  have unique := (of_decide_eq_true (Bool.and_eq_true_iff.mp names).1).2
  have key : h.name = r.name := (of_decide_eq_true (Bool.and_eq_true_iff.mp bound).1).1
  constructor
  · cases found : hs.find? (·.name == r.name) with
    | none => exact False.elim (List.find?_eq_none.mp found h m (by simp [key]))
    | some y =>
      have same := List.find?_some found
      exact congrArg some (ServiceGuardPrefix.byKey Header.name unique
        (List.mem_of_find?_eq_some found) m ((eq_of_beq same).trans key.symm))
  · have recorded := (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp routes).2 r mem)).2
    obtain ⟨g,mg,good⟩ := List.any_eq_true.mp recorded
    simp only [Bool.and_eq_true,beq_iff_eq] at good
    have eq := ServiceGuardPrefix.byKey Header.name unique m mg (key.trans good.1.1.symm)
    exact eq ▸ good.1.2

/-- The prefix costs exactly the proposed price on admission. Any rejected
    prefix reaches the shared reject handler within the same allowance. -/
theorem timedPrefix (c : ServiceTrades.Execution raw deps code q ts receiver hs rs query locks)
    (src : Translation raw deps p) (sel : Selected rs call f)
    (img : j.ledger.code f.codeAt = code) (native : World.Calls.precompile f.codeAt = false)
    (asset : (project j f.owner).current 0 = token.val)
    (timed : ServiceTrades.Priced code receiver (GatedBucket.rejectPC q) rs locks costs) :
    let d := snapshot (start j f)
    TimedPath code d ⟨5,[],[]⟩ (accepted call d) (site locks call d).acquire
      (GatedBucket.rejectPC q) (stack call d) (prefixCost q receiver hs costs call) := by
  intro d
  have fee : GatedBucket.cost q d.input = Batch.Timed.Calls.routing q (Region.sig d.input) := rfl
  cases call with
  | none =>
    have empty : d.input.data = [] := sel
    have tag : Region.sig d.input = 0 := by rw [Region.sig,empty]; rfl
    have route : ReadPath code d ⟨5,[],[]⟩ (GatedBucket.cost q d.input)
        ⟨receiver,[Region.sig d.input],[]⟩ :=
      ReadPath.pure (GatedBucket.empty c.admitted.router.checked c.admitted.router.enabled
        (by simp [empty]))
    rw [fee,tag] at route
    rw [prefixCost]
    refine TimedPath.first route (Nat.le_add_right _ _) ?_
    rw [Nat.add_sub_cancel_left]
    exact timed.receive d 0
  | some r =>
    obtain ⟨mem,hit⟩ := sel
    obtain ⟨u,mu,matchU,_⟩ := c.methods src r mem j f token img native hit asset
    have member := (linked c src mem mu matchU).1
    change Region.sig d.input = ServiceRoute.tag r.endpoint at hit
    obtain ⟨h,m,bound,steps⟩ := c.admitted.enter src member d hit
    obtain ⟨_,width,pay,before⟩ := linked c src mem m bound
    obtain ⟨found,body⟩ := headerAt c src mem m bound
    have shape :
        (trade (some r) d).direction = (if r.ether then .ethToToken else .tokenToEth) ∧
        (trade (some r) d).exact = r.exact ∧ stack (some r) d = r.stack d ∧ _ :=
      normalize r.ether r.exact r.transfer ⟨d.owner,d.balance,d.time,d.input.value⟩ d.caller
        (arg d 0) (arg d 1) (arg d 2) (arg d r.index) f.sender.isLt
    obtain ⟨dir,side,stk,_⟩ := shape
    have ok : (h.accepts d = true ∧ r.valid d) = accepted (some r) d := by
      simp [Header.accepts,width,pay,before,accepted,and_assoc]
    have pc : (site locks (some r) d).acquire = r.acquire := by
      simp only [site,dir,side]
      exact (eq_of_beq (List.all_eq_true.mp c.connected r mem)).symm
    rw [fee,hit,body] at steps
    rw [prefixCost,found,←ok,pc,stk]
    simp only [Option.map_some,Option.getD_some]
    refine TimedPath.first steps (Nat.le_add_right _ _) ?_
    rw [Nat.add_sub_cancel_left]
    refine TimedPath.fork (by decide) And.left ?_
    intro pass
    simp only [pass,true_and]
    exact timed.paths r mem d

end FormalEVM.IR.Auto.ServiceTradeEntry
