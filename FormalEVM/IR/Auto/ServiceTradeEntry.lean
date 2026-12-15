import FormalEVM.IR.Auto.ServiceInteraction
import FormalEVM.IR.Auto.ServiceTradeDecision
import FormalEVM.IR.Auto.ServiceQuoteResult

/-! Normalize an entry from the service replay into the operands consumed by
    reserve, price and settlement. Resolve the ABI using the *parsed* method
    name. The active predicates come from the source guard list, including
    any strict or non-strict deadlines. -/
namespace FormalEVM.IR.Auto.ServiceTradeEntry
open DSL.Service DSL.Exchange DSL.Exchange.Full EVM World.Execution ServiceReplay
open FormalEVM.World hiding Bytes
open ServiceTrades (Route atLock ToQuery)
set_option maxRecDepth 600

abbrev Call := Option Route

def Selected (rs : List Route) (call : Call) (f : World.Frame) : Prop :=
  match call with
  | none => f.data = []
  | some r => r ∈ rs ∧ Region.sig (World.Pure.input f) = ServiceRoute.tag r.endpoint

def target : Call → Target
  | none => .empty
  | some r => .named r.name

def order (call : Call) (d : Snapshot) : Trade.Order :=
  match call with
  | none => .receive
  | some r =>
    let to := if r.transfer then some (arg d r.index) else none
    if r.ether then .ether r.exact (arg d 0) (arg d 1) to
    else .token r.exact (arg d 0) (arg d 1) (arg d 2) to

def trade (call : Call) (d : Snapshot) : Trade.Trade :=
  (order call d).trade ⟨d.owner,d.balance,d.time,d.input.value⟩ d.caller

def guards : Call → List Guard
  | none => [.value]
  | some r => r.guards

/-- This condition includes the header, address cleaning and all syntactic
    guards. It deliberately does not assume the historical guard list. -/
def accepted (call : Call) (d : Snapshot) : Prop :=
  match call with
  | none => 0 < d.input.value
  | some r => 4 + 32*r.endpoint.types.length ≤ d.input.data.length ∧
      (r.ether = true ∨ d.input.value = 0) ∧ r.valid d

def site (locks : ServiceReserve.Sites) (call : Call) (d : Snapshot) :=
  let t := trade call d
  locks t.direction t.exact

def stack (call : Call) (d : Snapshot) :=
  let t := trade call d
  ServicePriceLimits.saved t.direction t.exact t.limit t.recipient

def entry (j : State) (f : World.Frame) (locks : ServiceReserve.Sites) (call : Call)
    (gas : Nat) : Process :=
  let d := snapshot (start j f)
  atLock j f (site locks call d) gas (stack call d)

structure Arguments (p : Program) (call : Call) (d : Snapshot) : Prop where
  admitted : accepted call d
  resolved : ServiceRoute.route p d.input = (target call,(order call d).args)
  valid : (order call d).Valid
  holds : ∀ g ∈ guards call, g.holds d
  amount : (trade call d).amount =
    ServicePriceInputs.amount d (trade call d).direction (trade call d).exact
  positive : 0 < (trade call d).amount
  recipient : (trade call d).recipient < 2^160
  free : (trade call d).direction = .tokenToEth → d.input.value = 0
  tokenLimit : (trade call d).direction = .tokenToEth → (trade call d).limit = arg d 1
  etherLimit : (trade call d).direction = .ethToToken → (trade call d).exact = .output →
    (trade call d).limit = d.input.value
  silent : (trade call d).silent = call.isNone

/-- Exact cut before the first write. No assumptions about the frame's
    static flag, credited balance, or ability to pay the acquisition cost. -/
structure Ready (code : Bytes) (query reject : Nat) (locks : ServiceReserve.Sites)
    (p : Program) (call : Call) (j : State) (f : World.Frame) (token : Address)
    (b : Process) : Prop extends Arguments p call (snapshot b) where
  checked : ServiceReserve.Checked code query reject (site locks call (snapshot b))
  img : image b = code
  asset : (project b.journal b.env.owner).current 0 = token.val
  cpu : b.cpu = ⟨(site locks call (snapshot b)).acquire,stack call (snapshot b),[]⟩
  view : snapshot b = snapshot (start j f)
  frame : b.env = {f with gas := b.env.gas}
  state : b.journal = j
  unlocked : ¬ Gate.locked b.journal b.env.owner
  observations : b.observations = []
  data : b.returnData = []

variable {raw : List Nat} {deps : Imports} {code : Bytes} {q : Bucket.Plan}
  {ts : Targets} {receiver query reject : Nat} {hs : List Header} {rs : List Route}
  {locks : ServiceReserve.Sites} {r : Route} {p : Program} {call : Call} {d : Snapshot}
  {j : State} {f : World.Frame} {token : Address} {h : Header}

private theorem byKey {α : Type} {xs : List α} {x y : α} (key : α → String)
    (uniq : (xs.map key).Nodup) (left : x ∈ xs) (right : y ∈ xs)
    (same : key x = key y) : x = y := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp left
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp right
  have ii : i < (xs.map key).length := by simpa
  have kk : k < (xs.map key).length := by simpa
  have : i = k := (uniq.getElem_inj (hi := ii) (hj := kk)).mp (by simpa)
  subst k
  rfl

private theorem payment {e : Entry} (ok : p.valid = true) (mem : e ∈ p.methods) :
    p.payable e.name = e.payable := by
  simp only [Program.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,uniq,apart⟩ := List.nodup_append.mp ok.1.1.2
  have base : p.base.contract.method e.name = none := by
    apply List.find?_eq_none.mpr
    intro x member eq
    exact apart x.name (List.mem_map_of_mem member) _ (List.mem_map_of_mem mem) (eq_of_beq eq)
  have selected : p.method e.name = some e := by
    unfold Program.method
    cases eq : p.methods.find? (·.name == e.name) with
    | none => exact False.elim (List.find?_eq_none.mp eq e mem (by simp))
    | some y =>
      have name := List.find?_some eq
      exact congrArg some (byKey Entry.name uniq (List.mem_of_find?_eq_some eq) mem (eq_of_beq name))
  simp [Program.payable,base,selected]

private theorem linked (c : ServiceTrades.Execution raw deps code q ts receiver hs rs query locks)
    (src : Translation raw deps p) (mem : r ∈ rs) (member : h ∈ hs)
    (bound : h.matchesSource p ts r.endpoint = true) :
    r.endpoint ∈ p.endpoints ∧ h.width = 4 + 32*r.endpoint.types.length ∧
    h.payable = r.ether ∧ h.before = none := by
  have routes := c.parsed
  have names := c.admitted.matched
  unfold ServiceTrades.linked at routes
  unfold headers at names
  rw [translated src] at routes names
  obtain ⟨s,proof,valid,_⟩ := c.admitted.router.elaborated
  cases Translation.unique src proof
  obtain ⟨matches',recorded⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp routes).2 r mem)
  obtain ⟨e,method,checks⟩ := List.any_eq_true.mp matches'
  obtain ⟨g,mg,good⟩ := List.any_eq_true.mp recorded
  obtain ⟨key,_,width,pay⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp bound).1
  simp only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at good
  have eq := byKey Header.name (of_decide_eq_true (Bool.and_eq_true_iff.mp names).1).2
    member mg (key.trans good.1.1.symm)
  unfold Route.matchesEntry at checks
  simp only [Id.run,pure] at checks
  split at checks <;> try contradiction
  split at checks <;> try contradiction
  obtain ⟨name,inputs,_,permission,_⟩ := of_decide_eq_true checks
  refine ⟨List.mem_append_right _ (List.mem_map.mpr
    ⟨e,method,by simp [Route.endpoint,Entry.canonical,name,inputs]⟩),width,?_,eq ▸ good.2⟩
  change h.payable = p.payable r.name at pay
  rw [pay,name,payment valid method,permission]
  cases dir : r.ether <;> simp [Trade.Build.entry,Route.order,dir,Trade.Order.payable]

private theorem passesEach {gs : List Guard} (ok : passes d gs) : ∀ g ∈ gs, g.holds d := by
  induction gs with
  | nil => simp
  | cons a gs ih =>
    intro g member
    rcases List.mem_cons.mp member with rfl | later
    · exact ok.1
    · exact ih ok.2 g later

private theorem decode (ok : accepted (some r) d) :
    DSL.Service.decode r.endpoint.types ((d.input.data.drop 4).map UInt8.toNat) =
      some (order (some r) d).args ∧ (order (some r) d).Valid := by
  obtain ⟨size,_,clean,_⟩ := ok
  rw [ServiceRoute.decode_iff (Nat.le_trans (Nat.le_add_right _ _) size)]
  have args : (order (some r) d).args =
      ServiceRoute.values d.input.data 4 r.endpoint.types.length := by
    cases dir : r.ether <;> cases recipient : r.transfer <;>
      simp [Route.endpoint,Trade.Build.entry,Trade.Build.types,Route.order,order,
        Route.index,Trade.Order.args,dir,recipient] <;> rfl
  refine ⟨⟨size,?_,args⟩,?_⟩
  · rw [←args]
    cases dir : r.ether <;> cases recipient : r.transfer <;>
      simp [Route.endpoint,Trade.Build.entry,Trade.Build.types,Route.order,Route.index,
        order,Trade.Order.args,dir,recipient,DSL.Ty.fits,arg,full,
        -List.all_eq_true, -Nat.reducePow] at clean ⊢ <;> assumption
  · cases dir : r.ether <;> cases recipient : r.transfer <;>
      simp [order,Trade.Order.Valid,dir,recipient,arg,full, -Nat.reducePow] at clean ⊢ <;>
      assumption

/-- Normalize independently of calldata evaluation. Keeping the words abstract
    also avoids repeated kernel reductions of full-width EVM reads. -/
private theorem normalize (ether : Bool) (side : Exact) (transfer : Bool)
    (a : DSL.Ambient) (sender n limit deadline to : Nat)
    (caller : sender < 2^160) :
    let addr := if transfer then some to else none
    let o : Trade.Order := if ether then .ether side n limit addr else .token side n limit deadline addr
    let t := o.trade a sender
    let recipient := if transfer then to else sender
    t.direction = (if ether then .ethToToken else .tokenToEth) ∧ t.exact = side ∧
    ServicePriceLimits.saved t.direction t.exact t.limit t.recipient =
      (if ether && side == .input then [n,recipient] else [recipient]) ∧
    ((ether = true ∨ a.value = 0) → (transfer = true → to < 2^160) →
    t.amount = (if ServicePriceInputs.fromValue t.direction t.exact then a.value else n) ∧
    t.recipient < 2^160 ∧ (t.direction = .tokenToEth → a.value = 0) ∧
    (t.direction = .tokenToEth → t.limit = limit) ∧
    (t.direction = .ethToToken → t.exact = .output → t.limit = a.value) ∧
    t.silent = false) := by
  cases ether <;> cases side <;> cases transfer <;>
    simp [Trade.Order.trade,ServicePriceInputs.fromValue,ServicePriceLimits.saved,caller,-Nat.reducePow] <;>
    exact fun zero fits => ⟨fits,zero⟩

theorem reach (c : ServiceTrades.Execution raw deps code q ts receiver hs rs query locks)
    (src : Translation raw deps p) (sel : Selected rs call f)
    (img : j.ledger.code f.codeAt = code) (native : World.Calls.precompile f.codeAt = false)
    (asset : (project j f.owner).current 0 = token.val) :
    let d := snapshot (start j f)
    ToQuery j f token query (site locks call d) (stack call d) (accepted call d) ∧
      (accepted call d → Arguments p call d) := by
  intro d
  have caller : d.caller < 2^160 := f.sender.isLt
  cases call with
  | none =>
    refine ⟨c.fallback j f token img native sel asset,?_⟩
    intro ok
    refine ⟨ok, ServiceRoute.empty sel, trivial, ?_, rfl, ok, caller, ?_, ?_, ?_, rfl⟩
    · simpa [guards,Guard.holds,accepted] using ok
    all_goals simp [trade,order,Trade.Order.trade]
  | some r =>
    obtain ⟨mem,hit⟩ := sel
    obtain ⟨h,m,bound,path⟩ := c.methods src r mem j f token img native hit asset
    obtain ⟨member,width,pay,before⟩ := linked c src mem m bound
    have shape :
        (trade (some r) d).direction = (if r.ether then .ethToToken else .tokenToEth) ∧
        (trade (some r) d).exact = r.exact ∧ stack (some r) d = r.stack d ∧ _ :=
      normalize r.ether r.exact r.transfer ⟨d.owner,d.balance,d.time,d.input.value⟩ d.caller
        (arg d 0) (arg d 1) (arg d 2) (arg d r.index) caller
    obtain ⟨dir,side,stk,operands⟩ := shape
    have eq : (h.accepts d = true ∧ r.valid d) = accepted (some r) d := by
      simp [Header.accepts,width,pay,before,accepted,and_assoc]
    constructor
    · change ToQuery j f token query
        (locks (trade (some r) d).direction (trade (some r) d).exact)
        (stack (some r) d) (accepted (some r) d)
      rw [dir,side,stk,←eq]
      exact path
    · intro ok
      obtain ⟨s,proof,valid,_,_,_,link⟩ := c.admitted.router.elaborated
      cases Translation.unique src proof
      obtain ⟨decoded,validOrder⟩ := decode ok
      obtain ⟨amt,rcpt,free,tl,el,silent⟩ := operands ok.2.1 ok.2.2.1
      refine ⟨ok,?_,validOrder,passesEach ok.2.2.2,amt,?_,rcpt,free,tl,el,silent⟩
      · exact (ServiceRoute.named_iff valid (GatedService.distinct c.admitted.router.checked link)
          member).mpr ⟨Nat.le_trans (Nat.le_add_right _ _) ok.1,hit,decoded⟩
      · have price : (trade (some r) d).amount =
            ServicePriceInputs.amount d (trade (some r) d).direction (trade (some r) d).exact := amt
        rw [price,dir,side]
        exact c.positive r mem d ok.2.2

theorem Arguments.pricePositive (a : Arguments p call d) :
    0 < ServicePriceInputs.amount d (trade call d).direction (trade call d).exact := by
  rw [← a.amount]
  exact a.positive

theorem stack_width (call : Call) (d : Snapshot) : (stack call d).tail.length ≤ 1016 := by
  unfold stack
  dsimp only
  unfold ServicePriceLimits.saved
  split <;> simp

theorem stack_restore (call : Call) (d : Snapshot) :
    (stack call d).head! :: (stack call d).tail = stack call d := by
  unfold stack
  dsimp only
  unfold ServicePriceLimits.saved
  split <;> rfl

theorem Arguments.strict {i : Nat} (a : Arguments p call d) (g : .after i ∈ guards call) :
    d.time < arg d i := a.holds _ g

theorem Arguments.inclusive {i : Nat} (a : Arguments p call d) (g : .until i ∈ guards call) :
    d.time ≤ arg d i := a.holds _ g

theorem Arguments.silent_iff (h : Arguments p call d) (empty : call = none → d.input.data = []) :
    (trade call d).silent = true ↔ d.input.data.length = 0 := by
  rw [h.silent]
  cases call with
  | none => simp [empty rfl]
  | some r =>
    have size := h.admitted.1
    change false = true ↔ _
    simp only [Bool.false_eq_true,false_iff]
    omega

theorem Ready.silent_iff {b : Process} (h : Ready code query reject locks p call j f token b)
    (sel : Selected rs call f) :
    (trade call (snapshot b)).silent = true ↔ (snapshot b).input.data.length = 0 := by
  refine h.toArguments.silent_iff ?_
  intro eq
  subst call
  rw [h.view]
  exact sel

def ambient (d : Snapshot) : DSL.Ambient := ⟨d.owner,d.balance,d.time,d.input.value⟩

/-- The same quote and decision as the bytecode continuation, interpreted
    over DSL replies. Quantification includes unavailable and extra replies. -/
def Agrees (call : Call) (d : Snapshot) : Prop :=
  let t := trade call d
  ∀ (s : DSL.State) (static : Bool) (answers : List Answer) (tr : Liquidity.Trace) (reserve : Nat),
    Trade.priceThen s answers tr (fun x =>
      (ServicePriceLimits.choose d.input x t.limit t.direction t.exact).2.interpret
        (ambient d) s d.caller t.recipient d.input static answers tr)
      (ServiceQuoteResult.quote d t.direction t.exact reserve) =
    Trade.priced (ambient d) s d.caller t static answers tr
      (DSL.Exchange.ordered t.direction t.exact (d.balance - d.input.value) reserve t.amount)

theorem Arguments.agree (h : Arguments p call d) (empty : call = none → d.input.data = []) :
    Agrees call d := by
  unfold Agrees
  intro t s static answers tr reserve
  have price : ServiceQuoteResult.quote d t.direction t.exact reserve =
      DSL.Exchange.ordered t.direction t.exact (d.balance - d.input.value) reserve t.amount :=
    congrArg (DSL.Exchange.ordered t.direction t.exact (d.balance - d.input.value) reserve) h.amount.symm
  rw [← price]
  cases ServiceQuoteResult.quote d t.direction t.exact reserve with
  | failure => rfl
  | success x =>
    exact ServicePriceLimits.matchesTrade _ _ _ _ _ h.amount h.positive h.tokenLimit h.etherLimit
      (h.silent_iff empty) static answers tr x

/-- Resume at acquire, including static violation, failure, child invocation
    and every gas boundary of the reserve request. -/
theorem Ready.reserve {b : Process} (h : Ready code query reject locks p call j f token b) :
    eval j b = ServiceReserve.outcome j b token query (site locks call (snapshot b))
      (stack call (snapshot b)).head! (stack call (snapshot b)).tail := by
  have cpu := h.cpu
  rw [←stack_restore] at cpu
  exact h.checked.eval h.img cpu h.asset (stack_width _ _) j

/-- A continuation can use the whole decoded order and pre-write state.
    Rejected calls, blocked reads and low budgets are discharged here. -/
structure Certificate (raw : List Nat) (deps : Imports) (code : Bytes)
    (q : Bucket.Plan) (ts : Targets) (receiver : Nat) (hs : List Header) (rs : List Route)
    (query : Nat) (locks : ServiceReserve.Sites) : Prop extends
    ServiceTrades.Execution raw deps code q ts receiver hs rs query locks where
  enter : ∀ {p : Program} {call : Call} {j : State} {f : World.Frame} {token : Address},
    Translation raw deps p → Selected rs call f → j.ledger.code f.codeAt = code →
    World.Calls.precompile f.codeAt = false → (project j f.owner).current 0 = token.val →
    ∀ k : Process → Option World.Execution.Outcome,
    (∀ b, Ready code query (GatedBucket.rejectPC q) locks p call j f token b → eval j b = k b) →
    Entered j f (accepted call (snapshot (start j f))) fun g => k (entry j f locks call g)

theorem certify (c : ServiceTrades.Execution raw deps code q ts receiver hs rs query locks) :
    Certificate raw deps code q ts receiver hs rs query locks := by
  refine ⟨c,?_⟩
  intro p call j f token src sel img native asset k follow
  obtain ⟨⟨g,run⟩,args⟩ := reach c src sel img native asset
  refine ⟨g,run.trans ?_⟩
  split
  next ok =>
    split
    · rfl
    next free =>
      split
      · rfl
      · let b := entry j f locks call g
        have ready : Ready code query (GatedBucket.rejectPC q) locks p call j f token b :=
          ⟨args ok,c.reserves.site _ _,img,asset,rfl,rfl,rfl,rfl,free,rfl,rfl⟩
        exact ready.reserve.symm.trans (follow b ready)
  next => rfl

end FormalEVM.IR.Auto.ServiceTradeEntry
