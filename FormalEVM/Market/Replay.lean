import FormalEVM.DSL.Exchange.Full
import FormalEVM.World.CodeProgress
import FormalEVM.IR.Auto.ServiceTradeFrame
import FormalEVM.IR.Auto.ServiceTradeTiming
import FormalEVM.IR.Auto.ServiceLiquidityFunding
import FormalEVM.IR.Auto.ServiceRouteTiming
import FormalEVM.IR.Auto.ServiceRouteFrame
import FormalEVM.IR.Auto.ServiceRouteCosts
import FormalEVM.IR.Auto.ServiceRouteModel
import FormalEVM.IR.Auto.ServiceEntry
import FormalEVM.IR.Auto.ServiceRefusalGas
import FormalEVM.IR.Auto.ServiceEarly
import FormalEVM.IR.Auto.ServiceBranchGuard
import FormalEVM.DSL.Exchange.Liquidity.Add
import FormalEVM.IR.Auto.ServiceLiquidityRefusal
import FormalEVM.IR.Auto.ServiceReserveResult
import FormalEVM.IR.Auto.ServiceQuoteGas
import FormalEVM.IR.Auto.ServiceLPResult
import FormalEVM.IR.Auto.ServicePaymentResult
import FormalEVM.IR.Auto.ServiceTradeRefusal
import FormalEVM.IR.Auto.ServiceCollection
import FormalEVM.IR.Auto.ServiceLiquidityHistory
import FormalEVM.IR.Auto.ServiceRouteReserve
import FormalEVM.IR.Auto.ServiceFind
import FormalEVM.IR.Auto.ServicePeerQuote
import FormalEVM.IR.Auto.ServiceRouteSettlement
import FormalEVM.IR.Auto.ServiceFirstIssue
import FormalEVM.IR.Auto.ServiceMoreIssue
import FormalEVM.IR.Auto.ServiceRedemption
import FormalEVM.IR.Auto.ServiceLiquidityPay
import FormalEVM.IR.Auto.ServiceProportion
import FormalEVM.Market.SetupReplay

/-! Independent obligations for a recompiled Market. These are linked
    slices of execution, not the history theorem for the reference image.
    The compiler may propose any layout. All proofs use one witness and
    the exact same user-supplied source and deployment images. -/
namespace FormalEVM.Market.Replay
open IR IR.Auto DSL.Exchange.Full

structure Witness where
  plan : Bucket.Plan
  targets : ServiceReplay.Targets
  receiver : Nat
  gates : List ServiceReplay.Header
  readers : List ServiceReplay.Decoder
  refusalCap : Nat
  quotes : List QuoteReplay.Route
  trades : List ServiceTrades.Route
  guardCosts : ServiceTrades.GuardCosts
  locks : ServiceReserve.Sites
  priceSites : ServicePriceInputs.Sites
  limits : ServicePriceLimits.Targets
  query : Nat
  reply : Nat
  priceExit : Nat
  perform : Nat
  transferGas : Nat
  tokenPaid : Nat
  sendEth : Nat
  collect : Nat
  ethPaid : Nat
  done : Nat
  hops : List ServiceRoutes.Hop
  routeCosts : ServiceTrades.GuardCosts
  routePrices : ServiceTrades.GuardCosts
  find : Nat
  peerSites : ServiceRoutes.Sites
  settlements : ServiceRoutes.Settlements
  factoryGas : Nat
  peerQuote : Nat
  peerInput : Nat
  peerOutput : Nat
  adds : List ServiceLimits.Bound
  removes : List ServiceLimits.Bound
  registry : Nat
  acquireFirst : Nat
  payShares : Nat
  addReserve : ServiceReserve.Site
  removeReserve : ServiceReserve.Site
  removed : Nat
  addPriced : Nat
  issued : Nat
  removePriced : Nat
  refundShares : Nat
  issueName : String
  burnName : String
  floor : Liquidity.Term.Floor
  lpLayout : ServiceLiquidityEntry.Layout
  lpCosts : ServiceLiquidityEntry.Costs

inductive Role where
  | getter (m : Exchange.Method)
  | update (m : Exchange.Method)
  | quote (r : QuoteReplay.Route)
  | direct (r : ServiceTrades.Route)
  | routed (r : ServiceRoutes.Hop)
  | liquidity (m : ServiceLiquidityEntry.Method)

def Witness.roles (w : Witness) : List Role :=
  GetterReplay.methods.map Role.getter ++ UpdateReplay.methods.map Role.update ++
  w.quotes.map Role.quote ++ w.trades.map Role.direct ++ w.hops.map Role.routed ++
  [.liquidity .issue, .liquidity .burn]

def Witness.describe (w : Witness) : Role → DSL.Service.Endpoint
  | .getter m | .update m => ServiceRoute.endpoint (Exchange.method m)
  | .quote r => ServiceRoute.endpoint r.method
  | .direct r => r.endpoint
  | .routed r => r.endpoint
  | .liquidity m => m.endpoint w.issueName w.burnName

def Witness.covered (w : Witness) (actions : List Nat) :=
  ServiceReplay.aligned actions imports w.roles w.describe

/-- One entry threshold per certified selector. The allowance for the
    actual child call is a hypothesis, independent of the ABI. -/
def Witness.quoteFunding (w : Witness) (body : EVM.Bytes) : Prop :=
  ∀ (r : QuoteReplay.Route), r ∈ w.quotes →
  ∀ (j : World.Execution.State) (f : World.Frame) (token : World.Address),
    j.ledger.code f.codeAt = body → World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = EVM.methodID r.method.toSignature.canonical →
    (World.Execution.project j f.owner).current 0 = token.val → j.ledger.balance f.owner < EVM.modulus →
    ∀ child, ServiceQuotes.budget w.plan r child ≤ f.gas →
    ServiceQuotes.Peer j f w.plan token r w.query w.reply child →
    ServiceQuotes.Funded child (ServiceQuotes.budget w.plan r child) f.gas (World.Execution.run j f)

def Witness.early (w : Witness) : List ServiceReplay.Early :=
  ⟨none,[.value]⟩ ::
    ((w.trades.map fun r => ⟨some r.endpoint,r.guards⟩) ++
     (w.hops.map fun r => ⟨some r.endpoint,r.reader.guards⟩) ++
     ([ServiceLiquidityEntry.Method.issue,.burn].map fun m =>
       ⟨some (m.endpoint w.issueName w.burnName),m.guards w.lpLayout⟩))

/-- Extract both sides of a conditional from the same reference program as
    the LP rules. Every row is rechecked against the submitted DSL. -/
def Witness.lpChecks (w : Witness) (m : ServiceLiquidityEntry.Method) :
    ServiceReplay.BranchGuard.Checks :=
  let model := match m with
    | .issue => Liquidity.issueWith w.issueName Liquidity.Term.funded w.floor
    | .burn => { Liquidity.Term.redemption with name := w.burnName }
  ServiceReplay.BranchGuard.collect [] model.body

def Witness.lpRules (w : Witness) :=
  ServiceReplay.BranchGuard.rules w.issueName (w.lpChecks .issue) ++
  ServiceReplay.BranchGuard.rules w.burnName (w.lpChecks .burn)

abbrev Witness.reject (w : Witness) := GatedBucket.rejectPC w.plan

/-- Preconditions needed by the full LP model. The entry certificate alone
    admits other floors and deadlines. Require the exact effective payment
    threshold and recover the necessary tests independent of their order. -/
def liquidityGuards (w : Witness) : Bool :=
  let l := w.lpLayout
  decide ([.after 2, .positive 1, .value] ⊆ ServiceLiquidityEntry.Method.issue.guards l ∧
    [.positive 0] ⊆ l.funded ∧ w.floor.minimum = l.minimum ∧
    [.positive 0, .after 3, .positive 1, .positive 2] ⊆ l.redeemed ∧
    (∀ g ∈ w.gates, g.name = w.burnName → g.payable = false) ∧
    ServiceLiquidityEntry.Method.issue.guards l ⊆ [.after 2, .positive 1, .value] ∧
    l.funded ⊆ [.positive 0] ∧ l.redeemed ⊆ [.positive 0, .after 3, .positive 1, .positive 2])

structure Stages (actions : List Nat) (boot body : EVM.Bytes) (base total : Nat) (w : Witness) : Prop where
  opcodes : World.Execution.Coverage.accepts body = true
  covered : w.covered actions = true
  earlyLinked : ServiceReplay.Early.linked actions imports w.early = true
  entry : ServiceReplay.Entry actions imports boot body base total
  views : GetterReplay.Certificate actions body w.plan w.targets w.receiver w.gates w.readers
  refusalCosts : ServiceReplay.DeniedCosts body w.plan w.readers w.refusalCap
  updates : UpdateReplay.Certificate actions body w.plan w.targets w.receiver w.gates w.readers
  prices : ServiceQuotes.Execution actions imports body w.plan w.targets w.receiver
    w.gates w.readers w.quotes w.query w.reply w.priceExit
  direct : ServiceTrades.Execution actions imports body w.plan w.targets w.receiver
    w.gates w.trades w.query w.locks
  guardTiming : ServiceTrades.Priced body w.receiver w.reject w.trades w.locks w.guardCosts
  directLimits : ServiceTradeHistory.linked actions imports w.trades w.limits = true
  settlement : ServiceSettlement.Certificate actions imports body w.query w.reject w.priceExit
    w.locks w.priceSites w.limits w.perform w.transferGas w.sendEth w.collect w.ethPaid w.tokenPaid w.done w.reply
  routed : ServiceRoutes.Execution actions imports body w.plan w.targets w.receiver w.gates w.readers
    w.hops w.find w.peerSites w.query w.collect w.settlements
  routeTiming : ServiceRoutes.Priced body w.reject w.hops w.routeCosts
  routeLimits : ∀ h ∈ w.hops, ServiceRoutes.pricedAt h body w.reject w.collect
    (w.settlements h.exact) (ServiceRoutes.priceCost w.routePrices h)
  routedBounds : w.hops.all ServiceRouteSource.bounded = true
  factory : ServiceFind.Certificate body w.reject w.find w.factoryGas (w.peerSites .input).1 (w.peerSites .output).1
  peerQuote : ServicePeerQuote.Certificate body w.query w.reject (w.peerSites .output).2
    w.peerQuote (w.settlements .output).reserve
  routedPrice : ServiceRoutedPrice.Certificate body w.reject w.priceExit
    (w.settlements .input).reserve (w.settlements .output).reserve
    (w.settlements .input).price (w.settlements .output).price
  payment : ServicePeerPayment.Certificate body w.reject w.ethPaid
    ⟨(w.settlements .input).collected, w.peerInput⟩ ⟨(w.settlements .output).collected, w.peerOutput⟩
  moreIssueAt : ServiceMoreIssue.ExecutionAt actions body w.adds w.query w.reject w.addReserve
    w.addPriced w.collect w.issued w.perform w.transferGas
    w.lpCosts.addGuard w.lpCosts.overflow (some w.lpCosts.addWrite)
  redemptionAt : ServiceRedemption.ExecutionAt actions body w.removes w.query w.reject w.removeReserve
    w.removePriced w.refundShares w.perform w.transferGas w.removed
    w.lpCosts.removeGuard w.lpCosts.owner w.lpCosts.funds (some w.lpCosts.removeWrite)
  lpSource : ServiceLiquidityEntry.linked actions imports w.lpLayout w.issueName w.burnName = true
  lpGuards : liquidityGuards w = true
  lpLinked : ServiceReplay.BranchGuard.linked actions imports w.lpRules = true
  lpPaths : ServiceLiquidityEntry.Paths body w.gates w.readers w.acquireFirst
    w.addReserve.acquire w.removeReserve.acquire w.reject w.issueName w.burnName w.lpLayout
  seed : ServiceSeed.Certificate body w.reject
    ⟨w.acquireFirst, w.find, w.factoryGas, w.registry, w.collect, w.issued⟩
  lpPrice : ServiceProportion.Certificate body w.query w.reject w.addReserve w.removeReserve
    w.addPriced w.removePriced
  lpPay : ServiceLiquidityPay.Certificate actions imports body w.reject w.perform w.transferGas
    w.refundShares w.payShares w.issued w.removed w.done w.reply
  liquidity : Market.Liquidity.Replay.Certificate actions body w.adds w.removes w.addPriced w.collect
    w.issued w.removePriced w.refundShares w.reject w.issueName w.burnName w.floor

open World.Execution ServiceTradeEntry

def Witness.swapBudget (w : Witness) (actions : List Nat) (body : EVM.Bytes)
    (call : ServiceTradeEntry.Call) (c : ServiceSwapGas.Limits) : Nat :=
  frameBudget w.plan w.receiver w.gates w.guardCosts actions imports body w.priceExit
    w.limits w.ethPaid w.tokenPaid call c

def Witness.routeSuffix (w : Witness) (actions : List Nat) (body : EVM.Bytes)
    (r : ServiceRoutes.Hop) (a : ServiceRouteGas.Budgets) : Nat :=
  ServiceRouteGas.suffix r a w.reject w.priceExit (ServiceRoutes.priceCost w.routePrices r)
    (ServiceSwapGas.ethTail actions imports body w.ethPaid)

def Witness.routeBudget (w : Witness) (actions : List Nat) (body : EVM.Bytes)
    (r : ServiceRoutes.Hop) (a : ServiceRouteGas.Budgets) : Nat :=
  ServiceRoutes.frameBudget w.plan w.gates w.routeCosts r a.factory (w.routeSuffix actions body r a)

def Witness.swapFunding (w : Witness) (actions : List Nat) (body : EVM.Bytes) : Prop :=
  ∀ {p : DSL.Service.Program} {call : ServiceTradeEntry.Call} {j : State} {f : World.Frame} {token : World.Address},
    DSL.Service.Translation actions imports p → Selected w.trades call f →
    j.ledger.code f.codeAt = body → World.Calls.precompile f.codeAt = false →
    (project j f.owner).current 0 = token.val → f.codeAt = f.owner →
    j.ledger.balance f.owner < EVM.modulus → f.value ≤ j.ledger.balance f.owner →
    ∀ c, ServiceSwapGas.Funded c token (start j f)
      (w.swapBudget actions body call c) (World.Execution.run j f)

theorem Stages.lpEntry {actions boot body base total w} (h : Stages actions boot body base total w) :
    ServiceLiquidityEntry.Certificate actions imports body w.plan w.targets w.receiver
      w.gates w.readers w.acquireFirst w.addReserve.acquire w.removeReserve.acquire w.issueName w.burnName :=
  ⟨h.views.decoding,w.lpLayout,h.lpSource,h.lpPaths⟩

theorem Stages.early {actions boot body base total w} (h : Stages actions boot body base total w) :
    ServiceReplay.Early.Failures actions imports body w.early := by
  apply ServiceReplay.Early.certify h.views.decoding.admission.router h.earlyLinked
  intro p src row mem j f img native hit bad
  let d := snapshot (start j f)
  have finish (path : ServiceReplay.Reach body d ⟨5,[],[]⟩ w.reject) :=
    path.reverted (GatedBucket.installed h.views.decoding.admission.router.checked) img native
  simp only [Witness.early,List.mem_cons,List.mem_append,List.mem_map] at mem
  rcases mem with rfl | (⟨r,m,rfl⟩ | ⟨r,m,rfl⟩) | ⟨m,_,rfl⟩
  · exact finish ((h.direct.toCertificate.empty d hit).denied fun yes => bad ⟨yes,trivial⟩)
  · obtain ⟨_,_,_,_,path⟩ := h.direct.toCertificate.named src m d hit
    exact finish (path.denied fun yes => bad yes.2.2)
  · obtain ⟨_,_,_,_,path⟩ :=
      ServiceRoutes.timedPrefix (d := d) h.routed.toCertificate src m hit h.routeTiming
    exact finish (path.forget.denied fun yes => bad yes.2.2)
  · exact h.lpPaths.refused h.views.decoding h.lpSource src m img native hit bad

/-- The public input determines the direction, quantity, limit, recipient,
    and return convention. Only the cost of the prefix depends on layout. -/
def Witness.swap (w : Witness) (actions : List Nat) (body : EVM.Bytes) (j : State)
    (token : World.Address) (call : ServiceTradeEntry.Call) (b : Process) :=
  let d := snapshot b
  let t := trade call d
  let to : World.Address := ⟨t.recipient % 2^160, Nat.mod_lt _ (by decide)⟩
  let args := stack call d
  ServiceQuoteResult.outcome j b token w.query w.reject w.priceExit (site w.locks call d)
    (w.priceSites t.direction t.exact).resume t.direction t.exact args.head! args.tail
    (ServiceSettlement.outcome actions imports body w.reject w.limits w.perform w.transferGas
      w.sendEth w.collect w.ethPaid w.tokenPaid j token to t.direction t.exact t.limit)

/-- The child condition uses the actual gas and journal of the selected
    entry, including the transient lock. Only the child run is a premise. -/
def Witness.directRefusals (w : Witness) (actions : List Nat) (prog : DSL.Service.Program)
    (body : EVM.Bytes) (j : State) (f : World.Frame) (token : World.Address)
    (call : ServiceTradeEntry.Call) : Prop :=
  let d := snapshot (start j f)
  let args := stack call d
  accepted call d → ¬ Gate.locked j f.owner → f.readOnly = false →
    ServiceReplay.Resumed j f
      (fun g => w.swap actions body j token call (ServiceTradeEntry.entry j f w.locks call g))
      (fun g => ServiceTradeRefusal.Refusals j f prog w.limits call
        (ServiceTradeEntry.entry j f w.locks call g) token w.query w.reject w.priceExit
        (site w.locks call d) args.head! args.tail)

def Witness.priced (w : Witness) (actions : List Nat) (prog : DSL.Service.Program) (body : EVM.Bytes) (j : State)
    (token : World.Address) (call : ServiceTradeEntry.Call) (b : Process) (o : Outcome) : Prop :=
  let d := snapshot b
  let t := trade call d
  let to : World.Address := ⟨t.recipient % 2^160, Nat.mod_lt _ (by decide)⟩
  let args := stack call d
  ServiceQuoteResult.Priced body b token w.query w.reject w.priceExit (site w.locks call d)
    (w.priceSites t.direction t.exact).resume t.direction t.exact args.head! args.tail
    (ServiceSettlement.outcome actions imports body w.reject w.limits w.perform w.transferGas
      w.sendEth w.collect w.ethPaid w.tokenPaid j token to t.direction t.exact t.limit) o
    (fun q n _ => ∀ st, DSL.Exchange.token st = token.val →
      ServiceTradeHistory.Executed actions imports prog w.limits call b token q n o st)

def Witness.routedSwap (w : Witness) (actions : List Nat) (body : EVM.Bytes) (j : State)
    (token : World.Address) (r : ServiceRoutes.Hop) (fee : ServiceRouteSettlement.Fee) :
    ServiceRoutes.Continue := fun p peer to =>
  let settle : ServiceRoutePrice.Continue := fun b x n =>
    ServiceRouteSettlement.outcome actions imports body w.settlements w.collect w.perform
      w.transferGas w.ethPaid w.peerInput w.peerOutput j b r x n token peer to
      (fee (snapshot b) x n peer to b.cpu.memory)
  match r.exact with
  | .input => ServiceRoutePrice.input j p w.query w.reject w.priceExit
      w.settlements token peer to settle
  | .output => ServiceRoutePrice.output j p w.query w.reject w.priceExit w.peerQuote
      w.settlements token peer to settle

/-- One meter per route, shared over all callers, gas budgets and peer replies.
    The goal uses the statements of the two extractions, never their generators. -/
def Stages.RoutedSwap {actions boot body base total w}
    (h : Stages actions boot body base total w) : Prop :=
  ∀ r, ∀ mem : r ∈ w.hops,
  ∃ fee, ServiceRouteSettlement.Paths body w.reject w.collect w.settlements r fee ∧
    ∀ {p}, DSL.Service.Translation actions imports p →
    ∀ (j : State) (f : World.Frame) (token factory : World.Address),
    j.ledger.code f.codeAt = body → World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = ServiceRoute.tag r.endpoint →
    f.codeAt = f.owner → j.ledger.balance f.owner < EVM.modulus →
    (project j f.owner).current 0 = token.val →
    (r.lookup = true → (project j f.owner).current Market.Find.slot = factory.val) →
    ∃ g ∈ w.gates, g.matchesSource p w.targets r.endpoint = true ∧ g.before = none ∧
      let d := snapshot (start j f)
      ServiceReplay.Entered j f (g.accepts d = true ∧ r.valid d) (fun cost =>
        (h.routed.paths r mem).outcome j
          (ServiceReplay.atEntry j f cost r.reader.finish (r.stack d)) w.factoryGas factory
          (w.routedSwap actions body j token r fee))

set_option maxRecDepth 14000 in
set_option maxHeartbeats 450000 in
theorem Stages.routeEval {actions boot body base total w} (h : Stages actions boot body base total w)
    {j : State} {f : World.Frame} {r : ServiceRoutes.Hop} {token peer to : World.Address}
    {fee : ServiceRouteSettlement.Fee} {b : Process}
    (settle : ServiceRouteSettlement.Settles actions imports body w.settlements w.collect w.perform
      w.transferGas w.ethPaid w.peerInput w.peerOutput r fee)
    (ready : ServiceRoutes.Ready body w.peerSites j f r token peer to b)
    (hit : Region.sig (snapshot b).input = ServiceRoute.tag r.endpoint) :
    eval j b = w.routedSwap actions body j token r fee b peer to := by
  have ctx : ServiceRoutePrice.Site body token b :=
    ⟨ready.img,ready.slot,ready.balance,ready.rw,ready.size,ready.busy,ready.owner⟩
  have prices : ServiceRoutePrice.Certificate body w.peerSites w.settlements w.query w.reject
      w.priceExit w.peerQuote := ⟨h.routed.reserve,h.peerQuote,h.routedPrice⟩
  have cpu := ready.cpu
  unfold Witness.routedSwap
  dsimp only
  cases side : r.exact <;> rw [side] at cpu
  · apply prices.input ctx cpu (ready.positive side)
    intro a x ok
    exact settle a x _ token peer to a.cpu.memory ok.img (by rw [side]; exact ok.cpu)
      ok.sizeEq ok.fit ok.slot ok.rw (by rw [ok.snap]; exact hit) j
  · apply prices.output ctx cpu
    intro a x n ok
    exact settle a x n token peer to a.cpu.memory ok.img (by rw [side]; exact ok.cpu)
      ok.sizeEq ok.fit ok.slot ok.rw (by rw [ok.snap]; exact hit) j

set_option maxRecDepth 14000 in
set_option maxHeartbeats 450000 in
theorem Stages.route {actions boot body base total w} (h : Stages actions boot body base total w) :
    h.RoutedSwap := by
  intro r mem
  obtain ⟨fee,path,settle⟩ := ServiceRouteSettlement.eval (sites := w.settlements)
    (h.routed.priced r mem) h.settlement.ether.charge h.payment h.settlement.ether.logs
  refine ⟨fee,path,?_⟩
  intro prog src j f token factory img native hit owner cash slot reg
  apply (h.routed.resolve h.factory).methods src r mem j f token factory img native hit owner cash slot reg
  intro b peer to ready
  exact h.routeEval settle ready (by rw [ready.snap]; exact hit)

def Witness.routeFunding (w : Witness) (actions : List Nat) (body : EVM.Bytes) : Prop :=
  ∀ {prog : DSL.Service.Program} {r : ServiceRoutes.Hop} {j : State} {f : World.Frame}
      {token factory : World.Address},
    DSL.Service.Translation actions imports prog → r ∈ w.hops →
    Region.sig (World.Pure.input f) = ServiceRoute.tag r.endpoint →
    j.ledger.code f.codeAt = body → World.Calls.precompile f.codeAt = false →
    f.codeAt = f.owner → j.ledger.balance f.owner < EVM.modulus →
    (project j f.owner).current 0 = token.val →
    (r.lookup = true → (project j f.owner).current Market.Find.slot = factory.val) →
    ∀ a : ServiceRouteGas.Budgets,
    ServiceRouteGas.Meters r (snapshot (start j f)) a (World.Execution.run j f) →
    (r.lookup = true → ServiceStaticGas.Metered a.factory factory (World.Execution.run j f)) →
    ServiceSwapGas.Funded (a.policy r) token (start j f)
      (w.routeBudget actions body r a) (World.Execution.run j f)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 750000 in
theorem Witness.fundTail {w : Witness} {actions : List Nat} {body : EVM.Bytes}
    {r : ServiceRoutes.Hop} {fee : ServiceRouteSettlement.Fee}
    (bound : ServiceRouteSettlement.Capped fee (ServiceRoutes.priceCost w.routePrices r))
    (j : State) (p : Process) (token peer to : World.Address) (a : ServiceRouteGas.Budgets)
    (paid : ServicePeerGas.Metered a.payment peer (w.routedSwap actions body j token r fee p peer to))
    (read : r.exact = .output →
      ServiceStaticGas.Metered a.quote peer (w.routedSwap actions body j token r fee p peer to)) :
    ServiceSwapGas.Funded (a.policy r) token p (w.routeSuffix actions body r a)
      (w.routedSwap actions body j token r fee p peer to) := by
  let k : ServiceRoutePrice.Continue := fun b x n =>
    ServiceRouteSettlement.outcome actions imports body w.settlements w.collect w.perform
      w.transferGas w.ethPaid w.peerInput w.peerOutput j b r x n token peer to
      (fee (snapshot b) x n peer to b.cpu.memory)
  let tail := ServiceRoutes.priceCost w.routePrices r +
    ServicePeerGas.budget (a.policy r) a.payment (ServiceSwapGas.ethTail actions imports body w.ethPaid)
  have go : ∀ q x n, ServicePeerGas.Metered a.payment peer (k q x n) →
      ServiceSwapGas.Funded (a.policy r) token q tail (k q x n) := by
    intro q x n observed
    refine ServiceSwapGas.Funded.weaken ?_ (Nat.add_le_add_right (bound (snapshot q) x n peer to q.cpu.memory) _)
    exact ServicePeerGas.settled (fun known => ((a.bounded r).mp known).2.1) observed
  unfold Witness.routedSwap at paid read ⊢
  unfold Witness.routeSuffix ServiceRouteGas.suffix
  dsimp only at paid read ⊢
  cases side : r.exact <;> rw [side] at paid read
  · exact ServiceRouteGas.input (k:=k) go paid
  · exact ServiceRouteGas.output (k:=k) (fun known => ((a.bounded r).mp known).2.2.2 side)
      go paid (read rfl)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 650000 in
theorem Stages.routeFunding {actions boot body base total w} (h : Stages actions boot body base total w) :
    w.routeFunding actions body := by
  intro prog r j f token factory src mem hit img native owner cash slot reg a meter reads
  obtain ⟨fee,path,bound⟩ := ServiceRouteSettlement.cappedPaths (sites:=w.settlements) (h.routeLimits r mem)
  have settle := path.eval h.settlement.ether.charge h.payment h.settlement.ether.logs
  refine ServiceRoutes.frameFunded (b:=a.factory) (factory:=factory) (r:=r)
    (P:=ServiceRouteGas.Meters r (snapshot (start j f)) a) (tail:=w.routeSuffix actions body r a)
    h.routed h.routeTiming h.factory src mem hit img native owner cash slot reg
    (fun lookup known => ((a.bounded r).mp known).2.2.1 lookup) ?_ meter reads
  intro b peer to ready sig cond
  obtain ⟨paid,read⟩ := ServiceRouteGas.selectedPeer ready cond
  rw [h.routeEval settle ready sig] at paid read ⊢
  exact Witness.fundTail bound j b token peer to a paid read

theorem Stages.program {actions boot body base total w} (h : Stages actions boot body base total w)
    {p} (src : DSL.Service.Translation actions imports p) :
    p.valid = true ∧ p.base.contract = DSL.Exchange.contract := by
  constructor
  · obtain ⟨_,parsed,verified,_⟩ := h.entry.source
    rw [src.unique parsed]
    exact verified
  · have parsed := h.views.parsed
    unfold GetterReplay.source at parsed
    rw [ServiceReplay.translated src] at parsed
    have base : p.base = DSL.Exchange.program := of_decide_eq_true (Bool.and_eq_true_iff.mp parsed).1
    rw [base]
    rfl

/-- Every successful routed swap must have one witness for the registry,
    quotation, reserve, limit checks, payments, log and return data.
    The DSL consumes the replies recorded by the same World.run. -/
def Stages.RoutedResult {actions boot body base total w}
    (_h : Stages actions boot body base total w) : Prop :=
  ∀ {p}, DSL.Service.Translation actions imports p →
    ∀ r ∈ w.hops, ∀ (j : State) (f : World.Frame) (token factory : World.Address),
    j.ledger.code f.codeAt = body → World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = ServiceRoute.tag r.endpoint →
    f.codeAt = f.owner → j.ledger.balance f.owner < EVM.modulus →
    (project j f.owner).current 0 = token.val →
    (r.lookup = true → (project j f.owner).current Market.Find.slot = factory.val) →
    ∀ {o}, run j f = some o → o.exit.success = true →
    ¬ Gate.locked j f.owner ∧ f.readOnly = false ∧
    ServiceRouteSource.Arguments p r (snapshot (start j f)) ∧
    ∃ b peer to, ServiceRoutes.Ready body w.peerSites j f r token peer to b ∧
      ServiceRoutePrice.Finished j f b r token peer o fun q reserve x n =>
        ∀ st, ServiceRouteSource.sameFactory j f r st → DSL.Exchange.token st = token.val →
          ServiceRouteModel.Executed actions imports p r b token peer to q reserve x n o st

set_option maxRecDepth 15000 in
set_option maxHeartbeats 450000 in
theorem Stages.routedResult {actions boot body base total w}
    (h : Stages actions boot body base total w) : h.RoutedResult := by
  intro p src r mem j f token factory img native hit owner cash slot reg o ran ok
  obtain ⟨verified,baseEq⟩ := h.program src
  have resolve := h.routed.resolve h.factory
  have source := (resolve.source.pricing h.routedBounds).history
  have prices : ServiceRoutePrice.Certificate body w.peerSites w.settlements w.query w.reject
      w.priceExit w.peerQuote := ⟨h.routed.reserve,h.peerQuote,h.routedPrice⟩
  obtain ⟨g,_,matched,accepted,free,b,peer,to,ready,step⟩ :=
    resolve.success src mem img native hit owner cash slot reg ran ok
  obtain ⟨_,_,_,decode⟩ := source.entries src r mem
  have valid := ready.valid
  rw [ready.snap] at valid
  have args := decode (d := snapshot (start j f)) hit matched accepted f.sender.isLt valid
  have rw := ready.rw
  rw [ready.frame] at rw
  refine ⟨free,rw,args,b,peer,to,ready,prices.history.follow ready step ok _ ?_⟩
  rw [← ready.snap] at args
  intro a reserve x n atPrice nf rf amount price same outcome st registry coin
  obtain ⟨_,_,settle⟩ := ServiceRouteSettlement.eval (sites := w.settlements)
    (h.routed.priced r mem) h.settlement.ether.charge h.payment h.settlement.ether.logs
  obtain ⟨opened,fit,cpu,size,asset⟩ := atPrice
  rw [settle a x n token peer to _ opened.img cpu size fit asset opened.rw
    (by rw [same,ready.snap]; exact hit) j] at outcome
  obtain ⟨limits,delivered⟩ := ServiceRouteSettlement.settle_success
    h.settlement.ether.charge h.settlement.ether.logs opened coin fit outcome ok
  have env : (ServiceRouteSource.ambient (snapshot b)).Valid := by
    have empty := args.free
    rw [ready.snap] at empty ⊢
    refine ⟨f.owner.isLt,cash,j.ledger.state.timestamp.isLt,?_⟩
    change (snapshot (start j f)).input.value ≤ (snapshot (start j f)).balance
    rw [empty]
    exact Nat.zero_le _
  exact ServiceRouteModel.execute source src mem verified baseEq args ready env nf rf amount price
    same registry coin limits delivered

def Witness.seedSite (w : Witness) : ServiceSeed.Site :=
  ⟨w.acquireFirst,w.find,w.factoryGas,w.registry,w.collect,w.issued⟩

section
open ServiceLiquidityEntry ServiceLiquidityGas ServiceSwapGas
open ServiceQuotes (ChildBudget)

def Witness.firstCost (w : Witness) (actions : List Nat) (body : EVM.Bytes)
    (c : Limits) (factory : ChildBudget) :=
  seedBudget actions imports body w.issued c factory

def Witness.addCost (w : Witness) (actions : List Nat) (body : EVM.Bytes) (c : Limits) :=
  readBudget c (addBudget actions body w.issued w.lpCosts.addGuard w.lpCosts.overflow w.lpCosts.addWrite c)

def Witness.removeCost (w : Witness) (actions : List Nat) (body : EVM.Bytes) (c : Limits) :=
  readBudget c (removeBudget actions body w.removed w.lpCosts.removeGuard w.lpCosts.owner
    w.lpCosts.funds w.lpCosts.removeWrite c)

def Witness.liquidityBudget (w : Witness) (actions : List Nat) (body : EVM.Bytes)
    (m : Method) (c : Limits) (factory : ChildBudget) :=
  ServiceLiquidityEntry.frameBudget w.plan w.gates w.issueName w.burnName w.lpLayout m
    (m.ceiling (w.firstCost actions body c factory) (w.addCost actions body c) (w.removeCost actions body c))

def Witness.liquidityFunding (w : Witness) (actions : List Nat) (body : EVM.Bytes) : Prop :=
  ∀ {prog : DSL.Service.Program} {m : Method} {j : State} {f : World.Frame}
      {live : LP.Scope} {st : DSL.State},
    DSL.Service.Translation actions imports prog →
    Region.sig (World.Pure.input f) = ServiceRoute.tag (m.endpoint w.issueName w.burnName) →
    j.ledger.code f.codeAt = body → World.Calls.precompile f.codeAt = false →
    Exchange.Represents live (project j f.owner) st → ∀ v : DSL.Exchange.Valid st,
    j.ledger.balance f.owner < EVM.modulus → f.value ≤ j.ledger.balance f.owner →
    ∀ (c : Limits) (b : ChildBudget),
    let branch := m.branch (project j f.owner)
    (branch = .seed → ServiceStaticGas.Metered b ⟨DSL.Exchange.factory st,v.metadata.factory⟩ (World.Execution.run j f)) →
    Funded (branch.policy c b) ⟨DSL.Exchange.token st,v.metadata.token⟩ (start j f)
      (w.liquidityBudget actions body m c b) (World.Execution.run j f)

set_option maxRecDepth 18000 in
attribute [local irreducible] ServiceRedemption.quote ServiceMoreIssue.quote ServiceRedemption.Result ServiceMoreIssue.Result in
set_option maxHeartbeats 750000 in
theorem Stages.liquidityFunding {actions boot body base total w} (h : Stages actions boot body base total w) :
    w.liquidityFunding actions body := by
  intro prog m j f live st src hit img native rep v bound paid c b
  dsimp only
  intro meter
  refine h.lpPaths.frameFunded h.views.decoding h.lpSource src img native hit
    (P:=fun out => m.branch (project j f.owner) = .seed →
      ServiceStaticGas.Metered b ⟨DSL.Exchange.factory st,v.metadata.factory⟩ out) ?_ meter
  intro header p r observed
  refine Funded.weaken ?_ (m.covers (project j f.owner) _ _ _)
  have stack := r.stack rep
  have state := r.represented rep
  have width : (snapshot p).balance < EVM.modulus := by rw [r.snap]; exact bound
  have cash : (snapshot p).input.value ≤ (snapshot p).balance := by rw [r.snap]; exact paid
  let token : World.Address := ⟨DSL.Exchange.token st,v.metadata.token⟩
  cases branch : m.branch (project j f.owner) <;> rw [branch] at stack
  · exact seedEval (token:=token) (factory:=⟨DSL.Exchange.factory st,v.metadata.factory⟩) h.seed h.settlement.ether.charge h.lpPay.logs
      r.img stack state.token state.factory j c (observed branch)
  · obtain ⟨read,post⟩ := h.moreIssueAt p token live st r.img stack state.token state v width cash
    exact fundRead (c:=c) (read j) fun _ _ ans => addResult (post _ _ ans)
  · obtain ⟨read,post⟩ := h.redemptionAt p token live st r.img stack state.token state v width
    exact fundRead (c:=c) (read j) fun _ _ ans => removeResult (post _ _ ans)

end

/-- These conclusions are part of the requested proposition. Certificates
    for disconnected segments alone do not satisfy it. -/
structure Checked (actions : List Nat) (boot body : EVM.Bytes) (base total : Nat) (w : Witness) : Prop
    extends Stages actions boot body base total w where
  safety : ServiceReplay.Safety actions imports body
  earlyFailures : ServiceReplay.Early.Failures actions imports body w.early
  dispatch : ServiceReplay.Dispatch actions imports body w.plan w.targets w.receiver w.roles w.describe
  quotes : ServiceQuotes.History actions imports body w.plan w.targets w.receiver
    w.gates w.readers w.quotes w.query w.reply w.priceExit
  quoteFunding : w.quoteFunding body
  swapFunding : w.swapFunding actions body
  routeFunding : w.routeFunding actions body
  liquidityFunding : w.liquidityFunding actions body
  reserve : ServiceReserve.History body w.query w.reject w.locks
  lpResult : ServiceLPResult.Settlements actions imports body w.perform w.transferGas w.issued w.removed
  swap : ∀ {p : DSL.Service.Program} {call : ServiceTradeEntry.Call} {j : State} {f : World.Frame} {token : World.Address},
    DSL.Service.Translation actions imports p → Selected w.trades call f →
    j.ledger.code f.codeAt = body → World.Calls.precompile f.codeAt = false →
    (project j f.owner).current 0 = token.val → f.codeAt = f.owner →
    j.ledger.balance f.owner < EVM.modulus → f.value ≤ j.ledger.balance f.owner →
    let d := snapshot (start j f)
    (accepted call d → Arguments p call d ∧ Agrees call d) ∧
      (ServiceReplay.Entered j f (accepted call d) fun g =>
        w.swap actions body j token call (ServiceTradeEntry.entry j f w.locks call g)) ∧
      w.directRefusals actions p body j f token call ∧
      ∀ {o}, run j f = some o → o.exit.success = true →
        Arguments p call d ∧ Agrees call d ∧ ¬ Gate.locked j f.owner ∧
        f.readOnly = false ∧
        ∃ g, 115 + g ≤ f.gas ∧ w.priced actions p body j token call (ServiceTradeEntry.entry j f w.locks call g) o
  routedSwap : toStages.RoutedSwap
  routedResult : toStages.RoutedResult
  routedSource : ServiceRouteSource.Witness actions imports body w.plan w.targets w.receiver
    w.gates w.readers w.hops w.find w.peerSites w.query w.collect w.settlements w.factoryGas
  routedRefusals : ∀ {p}, DSL.Service.Translation actions imports p →
    ServiceRouteRefusal.Failures p body w.targets w.gates w.hops w.reject w.find w.factoryGas w.collect
        ⟨w.query,w.priceExit,w.peerQuote,w.settlements⟩
  routedCollection : ∀ {p}, DSL.Service.Translation actions imports p →
    ServiceCollection.Failures p body w.targets w.gates w.hops w.reject w.find w.factoryGas w.collect
      w.perform w.transferGas ⟨w.query,w.priceExit,w.peerQuote,w.settlements⟩
  routedPricing : ServiceRoutePrice.History body w.peerSites w.settlements w.query w.reject w.priceExit w.peerQuote
  lpResolution : ServiceLiquidityEntry.Resolution actions imports body w.plan w.targets w.receiver
    w.gates w.readers w.acquireFirst w.addReserve.acquire w.removeReserve.acquire w.issueName w.burnName
  liquidityRun : ServiceLiquidityEntry.History actions body w.plan w.targets w.receiver
    w.gates w.readers w.seedSite w.query w.addReserve w.removeReserve w.addPriced w.removePriced
    w.refundShares w.perform w.transferGas w.removed w.adds w.removes w.issueName w.burnName w.floor
  firstIssue : ∀ {b : Process} {token factory : World.Address},
    image b = body → b.cpu = ⟨w.acquireFirst,[],[]⟩ →
    (ServiceSeed.book b).current 0 = token.val →
    (ServiceSeed.book b).current Market.Find.slot = factory.val →
    ∀ j, eval j b = ServiceFirstIssue.result actions imports body w.seedSite w.perform
      w.transferGas j b factory token

theorem Stages.verify {actions boot body base total w} (h : Stages actions boot body base total w) :
    Checked actions boot body base total w := by
  have payments := ServiceLPResult.certify h.settlement.ether.charge.shared h.lpPay.logs
  have liquidity := h.lpEntry.resolution.execute h.liquidity.parsed h.seed
    h.settlement.ether.charge h.lpPay.logs h.moreIssueAt.forget h.redemptionAt.forget
  have routes := (h.routed.resolve h.factory).source
  refine ⟨h,h.views.decoding.safety,h.early,h.views.decoding.admission.router.dispatch h.covered,h.prices.history,
    h.prices.funded,frameFunded h.direct h.guardTiming h.settlement,h.routeFunding,h.liquidityFunding,
    h.direct.reserves.history,payments,
    ?_,h.route,h.routedResult,(routes.pricing h.routedBounds).history,
    fun {_} src => ServiceRouteRefusal.certify routes
      ⟨h.routed.reserve,h.peerQuote,h.routedPrice⟩ h.routedBounds src (h.program src),
    fun {_} src => ServiceCollection.certify routes
      ⟨h.routed.reserve,h.peerQuote,h.routedPrice⟩ h.settlement.ether.charge h.payment h.settlement.ether.logs
      h.routedBounds src (h.program src),
    ServiceRoutePrice.Certificate.history ⟨h.routed.reserve,h.peerQuote,h.routedPrice⟩,
    h.lpEntry.resolution,liquidity.history payments h.lpPrice,?_⟩
  · intro p call j f token src sel img native asset owner bound paid d
    have decoded := (reach h.direct src sel img native asset).2
    have empty : call = none → d.input.data = [] := by
      intro eq
      subst call
      exact sel
    have model := fun ok => And.intro (decoded ok) ((decoded ok).agree empty)
    have reached : ServiceReplay.Entered j f (accepted call d) fun g =>
        w.swap actions body j token call (ServiceTradeEntry.entry j f w.locks call g) := by
      apply (certify h.direct).enter src sel img native asset (w.swap actions body j token call)
      intro b ready
      let t := trade call (snapshot b)
      let to : World.Address := ⟨t.recipient % 2^160, Nat.mod_lt _ (by decide)⟩
      have addr : to.val = t.recipient := Nat.mod_eq_of_lt ready.recipient
      have cpu := ready.cpu
      rw [← stack_restore call (snapshot b)] at cpu
      exact h.settlement.trade (to:=to) t.direction t.exact t.limit ready.img
        (by rw [ready.frame]; exact owner) cpu (by rw [addr]; exact stack_restore call _)
        ready.asset (by rw [ready.view]; exact bound) (by rw [ready.view]; exact paid)
        ready.free ready.toArguments.pricePositive j
    obtain ⟨verified,shape⟩ := h.program src
    have env : (ambient d).Valid := ⟨f.owner.isLt,bound,j.ledger.state.timestamp.isLt,paid⟩
    have action := fun valid : accepted call d =>
      ServiceTradeHistory.reduce (certify h.direct) src sel valid h.directLimits rfl
    refine ⟨model,reached,?_,?_⟩
    · intro valid free rw
      apply reached.resume valid free
      intro g path
      let t := trade call d
      let to : World.Address := ⟨t.recipient % 2^160, Nat.mod_lt _ (by decide)⟩
      let b := ServiceTradeEntry.entry j f w.locks call g
      have installed : j.ledger.code f.owner = body := by rw [←owner]; exact img
      exact ServiceTradeRefusal.certify (raw := actions) (deps := imports)
        (b := b) (token := token) (to := to) (call := call)
        (resume := (w.priceSites t.direction t.exact).resume) (perform := w.perform)
        (gas := w.transferGas) (sendEth := w.sendEth) (collect := w.collect)
        (ethPaid := w.ethPaid) (tokenPaid := w.tokenPaid)
        (h.direct.reserves.site t.direction t.exact) img installed asset rfl rw
        ⟨action valid,verified,shape,(model valid).1,env,f.sender.isLt,(model valid).2⟩ path
    intro o ran ok
    obtain ⟨valid,free,g,gas,finish⟩ := reached.success ran ok
    refine ⟨(model valid).1,(model valid).2,free,?_⟩
    suffices proof : w.priced actions p body j token call (ServiceTradeEntry.entry j f w.locks call g) o by
      obtain ⟨q,n,x,ready,rest⟩ := proof
      have rw := ready.rw
      rw [ready.frame] at rw
      exact ⟨rw,g,gas,⟨q,n,x,ready,rest⟩⟩
    refine ServiceQuoteResult.outcome_success (h.direct.reserves.site _ _) img owner asset finish ok ?_
    intro b n x ready read price result st coin
    let t := trade call d
    let to : World.Address := ⟨t.recipient % 2^160, Nat.mod_lt _ (by decide)⟩
    have addr : to.val = t.recipient := Nat.mod_eq_of_lt (model valid).1.recipient
    let initial := ServiceTradeEntry.entry j f w.locks call g
    exact (action valid).execute (b := initial) verified shape (model valid).1 env f.sender.isLt coin read
      (h.settlement.deliver (p := initial) (call := call) owner (model valid).2 addr ready price result ok coin)
  · intro b token factory img cpu coin reg j
    exact ServiceFirstIssue.eval h.seed h.settlement.ether.charge h.lpPay.logs img cpu coin reg j

end FormalEVM.Market.Replay
