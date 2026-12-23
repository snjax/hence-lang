"""Check the real five-CREATE certificate and its deployment boundary in Lean."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sys

import lake_build
import verify_market
import service_receipts
import verify_market_history as market

sys.path.insert(0, str(service_receipts.ROOT))
from backend.atomic_factory import build


CONTROLS = """
namespace Hence.Request
open Proof IR.Auto.Batch IR.Auto.ServiceReplay

-- The same theorem delivers the two separate DSL audits and a joint world
-- for calls alternating between the two Market instances in any order.
example (h : NetworkDelivery) : Histories site2 := h.2.2.2.1
example (h : NetworkDelivery) : Histories site3 := h.2.2.2.2.1
example (h : NetworkDelivery) :
    ServiceRoots.Histories [site2,site3] plan launched World.Execution.Coverage.Ordinary :=
  h.2.2.2.2.2.1

-- Choose independent key scopes for the two roots. The shared execution is
-- unconditional on storage stability, which is needed per audit only.
example (h : NetworkDelivery) (scope : World.Address → LP.Scope)
    (xs : List IR.Auto.ServiceReplay.Request)
    (fit : ServiceRoots.Admits [site2,site3] (fun j f => Market.Replay.Inputs (scope f.owner) j f)
      World.Execution.Coverage.Ordinary launched xs) :
    ∃ qs k, driveJournal launched xs = some (qs,k) ∧
      ∀ d ∈ [site2,site3], LP.Separate (scope d.target) →
        ServiceRoots.safeVisits d.target (fun _ => false) qs = true →
        ∃ last u, Market.Audit (scope d.target) DSL.empty
          ((ServiceRoots.selected d.target qs).map (RecordedCall.pack Exchange.Invocation.mk)) u ∧
          DSL.Exchange.Valid u ∧ DSL.Ambient.Clean u ∧ Exchange.Represents (scope d.target) last u ∧
          k.ledger.state.current d.target = last.current := by
  obtain ⟨qs,k,ran,_,_,_,_,each⟩ := h.2.2.2.2.2.2.1 scope xs fit
  refine ⟨qs,k,ran,?_⟩
  intro d mem sep stable
  obtain ⟨last,⟨u,audit,valid,clean,post⟩,slots⟩ := each d mem sep (.inl stable)
  exact ⟨last,u,audit,valid,clean,post,slots⟩

-- The independent account-book witness includes all nested and reverted
-- frames. Removing all but the creator cannot certify this workload.
example (h : NetworkDelivery) :
    Market.Replay.Book.Certified serviceSpec.result serviceRoots plan creator tokenSites
      launched accountBook workload := h.2.2.2.2.2.2.2.2.1

-- No supplied journal, successful run, address list or slot premise.
example (h : NetworkDelivery) (xs : List IR.Auto.ServiceReplay.Request)
    (fit : ServiceRoots.Admits plan (fun _ _ => True) World.Execution.Coverage.Ordinary launched xs) :
    Market.Replay.Results serviceSpec.result serviceRoots plan creator tokenSites launched xs :=
  h.2.2.2.2.2.2.2.1.1.2.1 xs fit

example (h : NetworkDelivery) (xs : List IR.Auto.ServiceReplay.Request)
    (ok : ServiceRoots.admission plan launched xs = true) :
    Market.Replay.Results serviceSpec.result serviceRoots plan creator tokenSites launched xs :=
  h.2.2.2.2.2.2.2.1.1.2.2 xs ok

example (h : NetworkDelivery) : ServiceRoots.Prefixes plan launched
    (Market.Replay.Results serviceSpec.result serviceRoots plan creator tokenSites launched) :=
  h.2.2.2.2.2.2.2.1.2.1

-- The verified account book discharges readiness. No execution hypothesis
-- or conflict alternative remains for future local calls.
example (h : NetworkDelivery) (xs : List IR.Auto.ServiceReplay.Request)
    (pass : Market.Replay.Book.preflight accountBook serviceRoots plan tokenSites xs = true) :
    ∃ qs k, driveJournal launched xs = some (qs,k) ∧
      Market.Replay.Book.Audited serviceSpec.result serviceRoots plan creator tokenSites
        launched accountBook xs qs k :=
  (h.2.2.2.2.2.2.2.1.2.2.1 accountBook h.2.2.2.2.2.2.2.2.1.1).1 xs pass

example (h : NetworkDelivery) (xs : List IR.Auto.ServiceReplay.Request)
    (pass : Market.Replay.Book.budgeted accountBook serviceRoots plan tokenSites launched xs = true) :
    ∃ qs k, driveJournal launched xs = some (qs,k) ∧
      Market.Replay.Book.Audited serviceSpec.result serviceRoots plan creator tokenSites
        launched accountBook xs qs k :=
  (h.2.2.2.2.2.2.2.1.2.2.1 accountBook h.2.2.2.2.2.2.2.2.1.1).2.1 xs pass

example (h : NetworkDelivery) (xs : List IR.Auto.ServiceReplay.Request) {qs k}
    (ran : driveJournal launched xs = some (qs,k))
    (direct : xs.all (ServiceRoots.inPlan plan) = true)
    (pass : Market.Replay.Book.covers accountBook serviceRoots tokenSites qs = true) :
    Market.Replay.Book.Audited serviceSpec.result serviceRoots plan creator tokenSites
      launched accountBook xs qs k :=
  (h.2.2.2.2.2.2.2.1.2.2.1 accountBook h.2.2.2.2.2.2.2.2.1.1).2.2 xs qs k ran direct pass

-- Extract the prediction for any pool, prefix and next call from this delivery.
example (h : NetworkDelivery) (xs : List IR.Auto.ServiceReplay.Request)
    (pass : Market.Replay.Book.covers accountBook serviceRoots tokenSites
      (ServiceRoots.inspect plan launched xs).1 = true) (d) (mem : d ∈ serviceRoots) :
    ∃ s, Market.Replay.Next.Direct accountBook d.target (ServiceRoots.inspect plan launched xs).2 s ∧
      Market.Replay.Next.Swaps accountBook d.target (ServiceRoots.inspect plan launched xs).2 ∧
      Market.Replay.Next.Routes accountBook d.target (ServiceRoots.inspect plan launched xs).2 ∧
      Market.Replay.Next.LiquidityCalls accountBook d.target (ServiceRoots.inspect plan launched xs).2 ∧
      Market.Replay.Next.Quotes accountBook d.target (ServiceRoots.inspect plan launched xs).2 ∧
      Market.Replay.Next.Priced accountBook tokenSites d.target (ServiceRoots.inspect plan launched xs).2 ∧
      Market.Replay.Next.Purchases accountBook tokenSites d.target (ServiceRoots.inspect plan launched xs).2 ∧
      Market.Replay.Next.Sales accountBook tokenSites d.target (ServiceRoots.inspect plan launched xs).2 ∧
      Market.Replay.Next.Transfers accountBook d.target (ServiceRoots.inspect plan launched xs).2 ∧
      Market.Replay.Next.Positions accountBook d.target (ServiceRoots.inspect plan launched xs).2 ∧
      Market.Replay.Next.Changes accountBook tokenSites d.target (ServiceRoots.inspect plan launched xs).2 ∧
      Market.Replay.Next.RouteOrders accountBook tokenSites d.target (ServiceRoots.inspect plan launched xs).2 ∧
      Market.Replay.Next.Routed accountBook d.target (ServiceRoots.inspect plan launched xs).2 ∧
      Market.Replay.Next.Definite accountBook d.target (ServiceRoots.inspect plan launched xs).2 ∧
      IR.Auto.ServiceReplay.Series.Sound (ServiceRoots.inspect plan launched xs).2
        (Market.Replay.Next.interaction accountBook d.target (ServiceRoots.inspect plan launched xs).2) := by
  have prediction := h.2.2.2.2.2.2.2.1.2.2.2.1 xs
  obtain ⟨_,s,_,_,_,_,ready⟩ := prediction accountBook h.2.2.2.2.2.2.2.2.1.1 pass d mem
  exact ⟨s,ready⟩

-- The consumer supplies one next request, with no method or receipt witness.
example {k i} (h : Market.Replay.Next.Definite accountBook site2.target k)
    (pass : Market.Replay.Next.checkNext accountBook site2.target k i = true) :
    ∃ o, Market.Replay.Next.interaction accountBook site2.target k i = some (some o) ∧
      driveJournal k [i] = some ([i.record k o],i.settle k o) := h i pass

-- No receipt or success assumption is needed to get a definite outcome.
example {k i} (h : Market.Replay.Next.Transfers accountBook site2.target k)
    (pass : Market.Replay.Next.checkSwap accountBook site2.target k i = true) :
    ∃ o, Market.Replay.Next.swap accountBook site2.target k i = some (some o) ∧
      driveJournal k [i] = some ([i.record k o],i.settle k o) ∧
      (o.exit.success = false → o.pending = i.credit k) := by
  obtain ⟨o,predicted,ran,exit⟩ := h i pass
  refine ⟨o,predicted,ran,?_⟩
  intro failed
  rcases exit with ⟨bs,ret⟩ | ⟨rollback,_⟩
  · rw [ret] at failed
    contradiction
  · exact rollback

example {k i} (h : Market.Replay.Next.Positions accountBook site2.target k)
    (pass : Market.Replay.Next.checkLiquidity accountBook site2.target k i = true) :
    ∃ o, Market.Replay.Next.liquidity accountBook site2.target k i = some (some o) ∧
      driveJournal k [i] = some ([i.record k o],i.settle k o) ∧ Market.Exact.Terminal (i.credit k) o :=
  h i pass

example {k i} (h : Market.Replay.Next.Routed accountBook site2.target k)
    (pass : Market.Replay.Next.checkRoute accountBook site2.target k i = true) :
    ∃ o, Market.Replay.Next.route accountBook site2.target k i = some (some o) ∧
      driveJournal k [i] = some ([i.record k o],i.settle k o) ∧ Market.Exact.Terminal (i.credit k) o :=
  h i pass

-- The predicate is on inputs alone. No exit, forecast or fee witness.
example {k i} (h : Market.Replay.Next.Purchases accountBook tokenSites site2.target k)
    (pass : Market.Replay.Next.checkPurchase accountBook tokenSites site2.target k i = true) :
    ∃ arm o, Market.Replay.Next.swapArm i.frame = some arm ∧
      Market.Direct.Buy.supported arm = true ∧
      driveJournal k [i] = some ([i.record k o],i.settle k o) ∧
      Market.Replay.Next.Purchased k i arm o := h i pass

example {k i} (h : Market.Replay.Next.Sales accountBook tokenSites site2.target k)
    (pass : Market.Replay.Next.checkSale accountBook tokenSites site2.target k i = true) :
    ∃ arm o, Market.Replay.Next.swapArm i.frame = some arm ∧
      Market.Direct.Sell.supported arm = true ∧
      driveJournal k [i] = some ([i.record k o],i.settle k o) ∧
      Market.Replay.Next.Sold k i arm o := h i pass

example {k i} (h : Market.Replay.Next.Changes accountBook tokenSites site2.target k)
    (pass : Market.Replay.Next.checkChange registry accountBook tokenSites site2.target k i = true) :
    ∃ add o, Market.Replay.Next.liquidityRow i.frame = some (.liquidity add) ∧
      driveJournal k [i] = some ([i.record k o],i.settle k o) ∧
      (Market.Replay.Next.changePlan registry k i add).holds (Market.Replay.Next.Shares.effect k i add) k i o :=
  h registry i pass

example {k i} (h : Market.Replay.Next.RouteOrders accountBook tokenSites site2.target k)
    (pass : Market.Replay.Next.checkRouteOrder registry accountBook tokenSites site2.target k i = true) :
    ∃ kind o, Market.Replay.Next.routeRow i.frame = some (.routed kind) ∧
      Market.Replay.Next.route accountBook site2.target k i = some (some o) ∧
      driveJournal k [i] = some ([i.record k o],i.settle k o) ∧
      Market.Replay.Next.RoutedOrder registry k i kind o := h registry i pass

-- A successful price compels actual execution with that exact ABI word.
example {k d e i n}
    (h : Market.Replay.Next.Priced accountBook tokenSites site2.target k)
    (pass : Market.Replay.Next.checkQuote accountBook tokenSites site2.target k d e i = true)
    (want : Market.Replay.Next.quotePrice k d e i = .success n) :
    ∃ o, driveJournal k [i] = some ([i.record k o],i.settle k o) ∧
      o.exit = .returned (EVM.write 32 n) ∧
      i.frame.gas ≤ o.gasLeft + Market.Replay.Next.quoteGas := by
  obtain ⟨o,ran,ex,spent⟩ := h _ _ _ pass
  rw [want] at ex
  exact ⟨o,ran,ex,spent⟩

example (h : NetworkDelivery) :
    Market.Replay.Next.Sequences serviceSpec.result serviceRoots plan creator tokenSites launched ∧
    Market.Replay.Next.Mixed serviceSpec.result serviceRoots plan creator tokenSites launched :=
  h.2.2.2.2.2.2.2.1.2.2.2.2

-- Check the real mixed requests from the post-CREATE ledger. Only the
-- deployment guarantee is needed, independently of replay and admission.
private theorem schedulePassed :
    workload.any (Market.Replay.Next.checkCovered accountBook serviceRoots plan creator tokenSites launched)
      = true := by native_decide

theorem scheduleRuns
    (h : Market.NetworkHistories.Deployed serviceRoots plan creator tokenSites launched) :
    ∃ xs qs k, workload = some xs ∧ driveJournal launched xs = some (qs,k) ∧
      Market.Replay.Book.Audited serviceSpec.result serviceRoots plan creator tokenSites
        launched accountBook xs qs k := by
  obtain ⟨xs,input,pass⟩ := (Option.any_eq_true _ _).mp schedulePassed
  obtain ⟨_,qs,k,ran,audit⟩ := h.covered accountBook xs pass
  exact ⟨xs,qs,k,input,ran,audit⟩

-- Run the actual CREATE images. Keep separate allowances on the pool and
-- token, discard a successful overwrite and read both original amounts.
private def payload (m : Exchange.Method) (args : List Nat) :=
  EVM.write 4 (Exchange.entry m).tag ++ args.flatMap (EVM.write 32)

private def call (site : Bundle.Item) (m : Exchange.Method) (args : List Nat) :
    IR.Auto.ServiceReplay.Request :=
  {frame := ⟨site.target,site.target,creator,0,payload m args,100000,false⟩,opening := some {}}

private def mixed := [
  call site2 .approve [site3.target.val,17],call site0 .approve [site3.target.val,23],
  {call site2 .approve [site3.target.val,99] with keep := false},
  call site0 .allowance [creator.val,site3.target.val],
  call site2 .allowance [creator.val,site3.target.val]]

-- The quote enters the token and then reverts. Its token balance read
-- still matters even though neither parent request uses an allowance.
private def interacting := [call site2 .setup [site0.target.val],
  call site2 .getEthToTokenInputPrice [1000000000]]

private def inspect (xs : List IR.Auto.ServiceReplay.Request) :=
  match driveJournal launched xs with
  | none => none
  | some (qs,_) => some (qs.map fun (q : RecordedCall) => (q.receipt.exit,q.receipt.observed.length),
      Market.Replay.Book.covers accountBook serviceRoots tokenSites qs,
      Market.Replay.Book.covers [creator.val] serviceRoots tokenSites qs)

example : Market.Replay.Book.preflight accountBook serviceRoots plan tokenSites mixed = true ∧
    Market.Replay.Book.preflight [creator.val] serviceRoots plan tokenSites mixed = false ∧
    inspect mixed = some ([1,1,1,23,17].map (fun n => (.returned (EVM.write 32 n),0)),true,false) := by
  native_decide

example : Market.Replay.Book.preflight accountBook serviceRoots plan tokenSites interacting = false ∧
    inspect interacting = some ([(.returned [],0),(.reverted [],1)],true,false) := by native_decide

-- Two real funded accounts, with a nonpayable token approval that reverts.
-- The payment returns to its sender and both parties still pay for gas.
private def second : World.Address :=
  ((initial.find? fun p => p.1 != creator && p.2 > 0).map Prod.fst).getD creator

private def fundedCall (src : World.Address) (site : Bundle.Item) (m : Exchange.Method)
    (args : List Nat) (gas price : Nat) (value : Nat := 0) :=
  Request.funded src site.target value (payload m args) gas price 0

private def paid := [
  fundedCall creator site0 .approve [second.val,17] 100000 2,
  fundedCall second site2 .approve [creator.val,23] 110000 1,
  fundedCall creator site0 .approve [second.val,99] 50000 2 7,
  fundedCall second site2 .allowance [second.val,creator.val] 50000 1,
  fundedCall creator site0 .allowance [creator.val,second.val] 50000 2].filterMap id

private def paymentResult :=
  match driveJournal launched paid with
  | none => none
  | some (qs,k) => some (
      qs.map (fun (q : RecordedCall) => q.receipt.exit),
      launched.ledger.balance creator - k.ledger.balance creator,
      launched.ledger.balance second - k.ledger.balance second,
      k.ledger.balance site0.target,
      Market.Replay.Book.covers accountBook serviceRoots tokenSites qs)

private def budgeted := Market.Replay.Book.budgeted accountBook serviceRoots plan tokenSites
private def reserves (a b : Nat) :=
  budgeted {launched with ledger.balance := fun x =>
    if x == creator then a else if x == second then b else 0} paid

#guard budgeted launched paid && !Market.Replay.Book.preflight accountBook serviceRoots plan tokenSites paid
#guard budgeted launched mixed && !budgeted launched interacting
#guard !budgeted launched (paid.modify 0 fun i => {i with keep := false})
#guard !Market.Replay.Book.budgeted [creator.val] serviceRoots plan tokenSites launched paid
-- Local pool ABI decoding still requires zero call value, even when funded.
private def valuedPool := (fundedCall creator site2 .approve [second.val,99] 50000 2 7).toList
#guard Budget.check launched valuedPool && !budgeted launched valuedPool
#guard reserves 400007 160000 && !reserves 400006 160001 && !reserves 400008 159999
#guard paymentResult == some ([.returned (EVM.write 32 1),.returned (EVM.write 32 1),
  .reverted [],.returned (EVM.write 32 23),.returned (EVM.write 32 17)],183046,70034,0,true)

private def allLocal := (Exchange.rows.take 12).filterMap fun m =>
  fundedCall creator site2 m [creator.val,second.val,1] 100000 2

#guard allLocal.length == 12 && budgeted launched allLocal &&
  (driveJournal launched allLocal).any (fun pair => pair.1.length == 12)

open Market.Replay
set_option maxRecDepth 180000

-- Funded requests with canonical ABI lengths, at the sufficient budget and above.
private def localRows := (Exchange.rows.take 12).map fun m =>
  (m,[creator.val,second.val,1].take (Exchange.method m).inputs.length)

private def priced (m : Exchange.Method) (args : List Nat) (cap : Nat) :=
  fundedCall creator site2 m args (Request.intrinsic (payload m args) + cap) 2

-- Both pools have just accepted initial liquidity. The prefix includes
-- nested setups, earlier failed quotes, approvals and token transfers.
private def prices : Bool := Id.run do
  let some xs := workload | return false
  let (qs,k) := ServiceRoots.inspect plan launched (xs.take 36)
  if qs.length != 36 || !Book.covers accountBook serviceRoots tokenSites qs then return false
  for site in [site2,site3] do
    let eligible := Next.checkQuote accountBook tokenSites site.target k
    for (d,e) in Next.quoteRows do
      for (amount,success) in [(10,true),(0,false),(2^256-1,false)] do
        let data := payload (Exchange.quoteMethod d e) [amount]
        for (bytes,cap) in [(data,Next.quoteGas),(data ++ [19,23],Next.quoteGas*2)] do
          let some i := Request.funded creator site.target 0 bytes
            (Request.intrinsic bytes + cap) 2 0 | return false
          if !eligible d e i then return false
          let want := Exchange.Answer.discharge (some (Next.quotePrice k d e i))
          let some ([q],_) := driveJournal k [i] | return false
          if !(want.success == success && q.receipt.exit == want &&
              q.receipt.observed.length == (if amount == 0 then 0 else 1) &&
              cap ≤ q.receipt.gasLeft + Next.quoteGas) then return false
  let some i := priced .getEthToTokenInputPrice [10] Next.quoteGas | return false
  let check := fun who tokens j => Next.checkQuote who tokens site2.target j .ethToToken .input
  let eligible := check accountBook tokenSites k
  let smaller := {i with frame.gas := Next.quoteGas - 1}
  let low := {i with frame.gas := 6000}
  let some ([paid],_) := driveJournal k [smaller] | return false
  let some ([poor],_) := driveJournal k [low] | return false
  return eligible i && !eligible smaller && paid.receipt.exit.success &&
    !eligible low && !poor.receipt.exit.success &&
    !check [] tokenSites k i && !check accountBook [site1.target] k i &&
    !check accountBook tokenSites launched i &&
    !check accountBook tokenSites {k with ledger.balance := fun _ => 0} i &&
    !Next.checkQuote accountBook tokenSites site2.target k .ethToToken .output i &&
    !eligible {i with fee := none, opening := none} &&
    !eligible {i with frame.value := 1} && !eligible {i with frame.data := i.frame.data.take 35} &&
    !eligible {i with fee := none, frame.codeAt := site3.target}

example : prices = true := by native_decide

-- Advance the DSL and EVM independently, comparing every exit and charge.
private def agrees (cap : Nat) (k : World.Execution.State) (s : DSL.State) :
    List (Exchange.Method × List Nat) → Bool
  | [] => true
  | (m,args)::rest => Id.run do
    let some i := priced m args cap | return false
    let r := Next.forecast s m i.frame
    let some ([q],k') := driveJournal k [i] | return false
    return Next.check accountBook site2.target k m i && q.receipt.exit == Next.predicted m r &&
      q.receipt.observed.isEmpty && i.frame.gas - q.receipt.gasLeft ≤ Next.gas &&
      agrees cap k' r.2 rest

-- The second prefix includes a child, a revert and an inadmissible suffix.
private def afterInteraction :=
  let stray := call {site2 with target := creator} .setup [site0.target.val]
  let (qs,k) := ServiceRoots.inspect plan launched (interacting ++ [stray])
  qs.length == 2 && Book.covers accountBook serviceRoots tokenSites qs &&
    agrees (Next.gas * 2) k (DSL.Exchange.installed DSL.empty creator.val site0.target.val) localRows

#guard localRows.length == 12 && agrees Next.gas launched DSL.empty localRows
#guard afterInteraction

-- A smaller cap can suffice. A much smaller one changes the actual exit.
private def boundary (cap : Nat) := do
  let i ← priced .approve [second.val,17] cap
  let ([q],_) ← driveJournal launched [i] | none
  return (Next.check accountBook site2.target launched .approve i,q.receipt.exit)

#guard boundary Next.gas == some (true,.returned (EVM.write 32 1))
#guard boundary (Next.gas - 1) == some (false,.returned (EVM.write 32 1))
#guard boundary 1000 == some (false,.exception)

private def invalidNext : Bool := Id.run do
  let some i := priced .approve [second.val,17] Next.gas | return false
  let check := Next.check accountBook site2.target launched
  return !check .approve {i with opening := none} && !check .allowance i &&
    !check .approve {i with frame.data := []} && !check .approve {i with frame.value := 1} &&
    !check .approve {i with frame.codeAt := site3.target} &&
    !check .getEthToTokenInputPrice (call site2 .getEthToTokenInputPrice [1]) &&
    !Next.check [creator.val] site2.target launched .approve i &&
    !Next.check accountBook site2.target {launched with ledger.balance := fun _ => 0} .approve i

private def staticWrite : Bool := Id.run do
  let i := {call site2 .approve [second.val,17] with frame.readOnly := true}
  let some ([q],_) := driveJournal launched [i] | return false
  return Next.check accountBook site2.target launched .approve i &&
    Next.predicted .approve (Next.forecast DSL.empty .approve i.frame) == .exception &&
    q.receipt.exit == .exception && q.receipt.gasLeft == 0

#guard invalidNext && staticWrite

private def interactions (k : World.Execution.State) (xs : List IR.Auto.ServiceReplay.Request) :=
  Next.series accountBook serviceRoots tokenSites k xs

-- The predicted settlement advances the next request, including all
-- twelve local methods and calls to non-pool members of the CREATE plan.
private def mixedInputs (k : World.Execution.State) (xs : List IR.Auto.ServiceReplay.Request) :=
  Next.mixed accountBook serviceRoots plan tokenSites k xs

-- Validate the economic prediction against an independently executed frame.
private def saleControls (k : World.Execution.State) (i : IR.Auto.ServiceReplay.Request)
    (arm : Market.Direct.Arm) (o : World.Execution.Outcome) : Bool := Id.run do
  let f := i.frame
  let x := Market.Direct.Meter.token k f.owner
  let sell := Next.checkSale accountBook tokenSites f.owner
  let wrong := {k with ledger.code := fun a => if a == x then [] else k.ledger.code a}
  if sell wrong i || sell k {i with keep := false} || Next.checkSale accountBook [] f.owner k i then
    return false
  -- The reverting recipient returns unused stipend gas. The full CALL fee
  -- must be available before the child returns, even on this failure.
  let spent := f.gas - o.gasLeft
  let mut cap := spent
  if let [_,receiver] := o.observed then
    if receiver.exit != .reverted [] || receiver.gasLeft != 2251 || spent != 17082 then return false
    cap := spent + (receiver.gasLeft - 21)
    for g in [cap-1,cap] do
      let some ([y],_) := driveJournal k [{i with frame.gas := g}] | return false
      if y.receipt.exit != (if g == cap then .reverted [] else .exception) then return false
  if !sell k {i with frame.gas := cap} || sell k {i with frame.gas := cap-1} then return false
  let after := i.settle k o
  let dst := Next.saleRecipient k i arm
  let before := k.ledger.state.current
  match Next.saleFill k i arm with
  | none =>
    let fee := i.used o (i.before k) * i.fee.getD 0
    return o.exit == .reverted [] && [f.owner,f.sender,dst].all (fun a =>
      after.ledger.balance a + (if a == f.sender then fee else 0) == k.ledger.balance a &&
      IR.Auto.TokenPeers.reserve after a x == IR.Auto.TokenPeers.reserve k a x) &&
      Market.Direct.Sell.allowance after f x == Market.Direct.Sell.allowance k f x
  | some a =>
    let out := Market.Direct.Sell.exactOutput arm
    let fee := i.used o o.pending * i.fee.getD 0
    if o.exit != .returned (EVM.write 32 a.result) || o.observed.map (·.frame.value) != [0,a.bought,0] ||
        (if out then a.sold else a.bought) != a.result || (if out then a.bought else a.sold) != 10^15 ||
        sell k {i with frame.readOnly := true} || !decide (Market.Direct.Sell.pulled k after f x a.sold) ||
        after.ledger.balance f.owner + a.bought != k.ledger.balance f.owner ||
        after.ledger.balance dst + (if dst == f.sender then fee else 0) != k.ledger.balance dst + a.bought ||
        after.ledger.balance f.sender + fee != k.ledger.balance f.sender + (if dst == f.sender then a.bought else 0)
        then return false
    let slot := Token.allowanceSlot f.sender.val f.owner.val
    -- Check the allowance boundary, infinite approval and insufficient balance.
    for (key,v) in [(slot,a.sold-1),(slot,a.sold),(slot,EVM.modulus-1),(Token.balanceSlot f.sender.val,a.sold-1)] do
      let m := {k with ledger.state.current := fun t s => if t == x && s == key then v else before t s}
      let some ([y],b) := driveJournal m [i] | return false
      let expected := if v < a.sold then World.Exit.reverted [] else o.exit
      let allowance := if v == a.sold then 0 else Market.Direct.Sell.allowance m f x
      if !sell m i || (Next.saleFill m i arm).isSome != (v >= a.sold) || y.receipt.exit != expected ||
          Market.Direct.Sell.allowance b f x != allowance then return false
    return true

-- Compare independent reserve and LP predictions to the actual frame.
private def changeControls (k : World.Execution.State) (i : IR.Auto.ServiceReplay.Request)
    (add : Bool) (o : World.Execution.Outcome) : Bool := Id.run do
  let f := i.frame
  let x := Market.Direct.Meter.token k f.owner
  let check := Next.checkChange registry accountBook tokenSites f.owner
  let want := Next.changePlan registry k i add
  let spent := f.gas - o.gasLeft
  if !check k i || !check k {i with frame.gas := spent} || check k {i with frame.gas := spent-1} ||
      check k {i with keep := false} || Next.checkChange registry accountBook [] f.owner k i ||
      want.calls != o.observed.map Next.Reply.read then return false
  let some a := want.fill | do
    let b := i.settle k o
    let fee := i.used o (i.before k) * i.fee.getD 0
    return o.exit == .reverted [] && decide (Next.Shares.units k b f 0) &&
      b.ledger.balance f.owner == k.ledger.balance f.owner &&
      b.ledger.balance f.sender + fee == k.ledger.balance f.sender &&
      [f.owner,f.sender].all (fun h => IR.Auto.TokenPeers.reserve b h x == IR.Auto.TokenPeers.reserve k h x)
  if !decide (Next.Shares.effect k i add a o) || check k {i with frame.readOnly := true} then return false
  if !add then return o.observed.map (·.frame.value) == [0,a.eth,0]
  -- transferFrom can fail after the parent has already written LP slots.
  let slot := Token.allowanceSlot f.sender.val f.owner.val
  let short := {k with ledger.state.current := fun t s =>
    if t == x && s == slot then a.tokens-1 else k.ledger.state.current t s}
  let some ([y],b) := driveJournal short [i] | return false
  if !check short i || (Next.changePlan registry short i add).fill.isSome ||
      y.receipt.exit != .reverted [] || !decide (Next.Shares.units short b f 0) ||
      Market.Direct.Sell.allowance b f x != a.tokens-1 then return false
  -- The same outer REVERT can mask an exceptional halt. Leave one gas
  -- less than the transfer spent before the 46-gas parent rejection tail.
  let poor := {k with ledger.state.current := fun t s =>
    if t == x && s == Token.balanceSlot f.sender.val then a.tokens-1 else k.ledger.state.current t s}
  let some ([v],_) := driveJournal poor [i] | return false
  let low := {i with frame.gas := f.gas - v.receipt.gasLeft - 46 - 1}
  let some ([w],_) := driveJournal poor [low] | return false
  if !check poor i || check poor low || v.receipt.exit != .reverted [] || w.receipt.exit != v.receipt.exit ||
      w.receipt.observed.getLast?.map (·.exit) != some .exception then return false
  let other := {registry with poolA := registry.poolB, poolB := registry.poolA}
  let swapped := Next.checkChange other accountBook tokenSites f.owner
  if DSL.LP.supply (Next.projected k f) != 0 then return swapped k i
  -- A mismatched registry is unconfirmed. A matching installation returning
  -- another pool instead gives a checked logical rejection after the lookup.
  let changed := {k with ledger.code := fun t => if t == site4.target then other.runtime else k.ledger.code t}
  let some ([r],_) := driveJournal changed [i] | return false
  if swapped k i || check changed i || !swapped changed i || r.receipt.exit != .reverted [] ||
      r.receipt.observed.length != 1 || (Next.changePlan other changed i add).fill.isSome then return false
  -- A pre-funded empty pool issues against its entire ETH balance, even
  -- when the ignored minimum exceeds the issue amount.
  let prefunded := {k with ledger.balance := fun h => k.ledger.balance h + if h == f.owner then 17 else 0}
  let data := f.data.take 4 ++ EVM.write 32 (EVM.modulus-1) ++ f.data.drop 36
  let call := {i with frame.data := data}
  let expected := {a with shares := a.shares + 17}
  let some ([z],_) := driveJournal prefunded [call] | return false
  return check prefunded call && (Next.changePlan registry prefunded call add).fill == some expected &&
    z.receipt.exit == .returned (expected.result add)

private def compareAll : Bool := Id.run do
  let some xs := workload | return false
  let some (some (rows,next)) := mixedInputs launched xs | return false
  let some (actual,last) := driveJournal launched xs | return false
  if rows.length != 168 || rows.length != actual.length then return false
  let pools := rows.filter fun p => (Bundle.sites serviceRoots).contains p.frame.owner
  let localTags := (Exchange.rows.take 12).map (fun m => (Exchange.entry m).tag)
  let localRows := (pools.map fun p => IR.Region.sig (World.Pure.input p.frame)).filter localTags.contains
  if pools.length != 160 || localRows.length != 49 || !localTags.all localRows.contains then
    return false
  let mut k := launched
  let mut classified : List Next.Group := []
  let mut narrowLocal := 0
  let mut narrowPrice := 0
  let mut purchases := 0
  let mut sales := 0
  let mut sold : List Nat := []
  let mut exactOutputs := 0
  let mut refunds : List Nat := []
  let mut receipts : List Nat := []
  let mut covered := 0
  let mut routedCount := 0
  let mut positions := 0
  let mut changes : List Nat := []
  let mut initial := 0
  let mut registryRejected := false
  let mut rolledBack := false
  for ((p,q),i) in (rows.zip actual).zip xs do
    let f := p.frame
    if (Bundle.sites serviceRoots).contains f.owner && (Next.swapArm f).isSome then
      let some arm := Next.swapArm f | return false
      let buy := Next.checkPurchase accountBook tokenSites f.owner
      let sell := Next.checkSale accountBook tokenSites f.owner
      if buy k i != Market.Direct.Buy.supported arm || sell k i != Market.Direct.Sell.supported arm then
        return false
      if Market.Direct.Sell.supported arm then
        sales := sales + 1
        if !saleControls k i arm q.receipt then return false
        if let some a := Next.saleFill k i arm then sold := a.result :: sold
      if Market.Direct.Buy.supported arm then
        purchases := purchases + 1
        let x := Market.Direct.Meter.token k f.owner
        let wrong := {k with ledger.code := fun a => if a == x then [] else k.ledger.code a}
        -- Use the measured cost only as a boundary test on this workload.
        let spent := f.gas - q.receipt.gasLeft
        if buy wrong i || buy k {i with keep := false} || Next.checkPurchase accountBook [] f.owner k i ||
            !buy k {i with frame.gas := spent} || buy k {i with frame.gas := spent - 1} then return false
        let dst := Next.purchaseRecipient k i arm
        let before := k.ledger.state.current
        let full := {k with ledger.state.current := fun t slot =>
          if t == x && slot == Token.balanceSlot dst.val then EVM.modulus - 1 else before t slot}
        let after := i.settle k q.receipt
        match Next.purchaseFill k i arm with
        | some a =>
          let data := if f.data.isEmpty then [] else EVM.write 32 a.result
          receipts := a.result :: receipts
          let fee := i.used q.receipt q.receipt.pending * i.fee.getD 0
          if q.receipt.exit != .returned data || buy full i ||
              buy k {i with frame.gas := 12000} || buy k {i with frame.readOnly := true} ||
              !decide (Market.Direct.Buy.moved k after f.owner x dst a.bought) ||
              after.ledger.balance f.sender + a.sold + fee != k.ledger.balance f.sender ||
              after.ledger.balance f.owner != k.ledger.balance f.owner + a.sold then return false
          if Market.Direct.Buy.exactOutput arm then
            exactOutputs := exactOutputs + 1
            if a.sold != a.result || a.bought != 1000000000000000 then return false
            let diff := f.value - a.sold
            if diff > 0 then refunds := diff :: refunds
            let expected := if diff == 0 then [0,0] else [0,diff,0]
            if q.receipt.observed.map (·.frame.value) != expected then return false
            -- Test the positive refund guard independently from Request.payable.
            let j := i.credit k
            let bad := {j with ledger.code := fun t => if t == f.sender then [0xfe] else j.ledger.code t}
            if Market.Direct.Buy.check bad f arm != (diff == 0) ||
                (diff > 0 && Market.Direct.Buy.check j {f with sender := ⟨1, by decide⟩} arm) then return false
            -- One wei below the price, equality, then one wei of excess.
            for v in [a.sold - 1,a.sold,a.sold + 1] do
              let m := {i with frame.value := v}
              let some ([y],_) := driveJournal k [m] | return false
              let ans := if v < a.sold then World.Exit.reverted [] else World.Exit.returned data
              let calls := if v < a.sold then [0] else if v == a.sold then [0,0] else [0,1,0]
              if !buy k m || (Next.purchaseFill k m arm).isSome != (v >= a.sold) ||
                  y.receipt.exit != ans || y.receipt.observed.map (·.frame.value) != calls then return false
          else if a.result != a.bought || a.sold != f.value then return false
        | none =>
          -- A failed price or order must not require a successful transfer.
          if q.receipt.exit != .reverted [] || !buy full i ||
              ![f.owner,dst].all (fun a => IR.Auto.TokenPeers.reserve after a x ==
                IR.Auto.TokenPeers.reserve k a x) then return false
      if Next.checkSwap accountBook f.owner k i then
        covered := covered + 1
        let some (some o) := Next.swap accountBook f.owner k i | return false
        if o.exit != q.receipt.exit || o.gasLeft != q.receipt.gasLeft ||
            o.observed != q.receipt.observed then return false
        -- The ETH payout succeeded before transferFrom failed.
        if let [_,paid,failed] := o.observed then
          if paid.exit.success && !failed.exit.success && o.exit == .reverted [] then
            let last := i.settle k o
            let fee := (i.limit - o.gasLeft) * i.fee.getD 0
            rolledBack := paid.frame.owner == f.sender && paid.frame.value != 0 &&
              last.ledger.balance f.owner == k.ledger.balance f.owner &&
              last.ledger.balance f.sender + fee == k.ledger.balance f.sender
        -- The registry's dynamic CALL is unreachable on an empty ETH payout.
        if o.observed.any (fun a => a.frame.codeAt == site4.target && a.frame.data.isEmpty &&
            a.frame.value != 0 && a.exit == .reverted []) then
          registryRejected := o.exit == .reverted []
      else return false
    if (Bundle.sites serviceRoots).contains f.owner then
      let check := Next.checkNext accountBook f.owner
      if !check k i || check k {i with frame.codeAt := site4.target} ||
          check k {i with frame.value := k.ledger.balance f.sender + 1} then return false
      let arm := Next.classify (i.credit k) f
      classified := arm :: classified
      if arm == .localCall then
        if (Exchange.rows.take 12).any (fun m => Next.check accountBook f.owner k m i) then
          narrowLocal := narrowLocal + 1
      if arm == .quote then
        if Next.quoteRows.any (fun x => Next.checkQuote accountBook tokenSites f.owner k x.1 x.2 i) then
          narrowPrice := narrowPrice + 1
        let asset := Market.Direct.Meter.token (i.credit k) f.owner
        let broken := {k with ledger.code := fun a => if a == asset then [0xf1] else k.ledger.code a}
        if check broken i then return false
      if (Next.routeRow f).isSome then
        if arm != .route then return false
        routedCount := routedCount + 1
        let some (some o) := Next.route accountBook f.owner k i | return false
        if o.exit != q.receipt.exit || o.gasLeft != q.receipt.gasLeft ||
            o.observed != q.receipt.observed then return false
        if o.exit.success then
          -- These trades actually enter the other pool. Unsupported bytecode
          -- there or insufficient prefix fuel must invalidate the check.
          let peer := if f.owner == site2.target then site3.target else site2.target
          let broken := {k with ledger.code := fun a => if a == peer then [0x41] else k.ledger.code a}
          if check broken i || World.Execution.Coverage.Suffix.checks 1 (i.credit k) f then
            return false
      if let some (.liquidity add) := Next.liquidityRow f then
        let check := fun w => Next.checkLiquidity accountBook f.owner w i
        if !check k then return false
        if !changeControls k i add q.receipt then return false
        if let some a := (Next.changePlan registry k i add).fill then changes := a.shares :: changes
        positions := positions + 1
        let s := Next.projected (i.credit k) f
        let fresh := add && DSL.LP.supply s == 0
        if fresh then initial := initial + 1
        -- The lookup returns via MSTORE at PC 158. Mutating it to CALL
        -- should matter exactly when the registry is a dependency.
        let patch := fun target (bytes : World.Bytes) =>
          {k with ledger.code := fun a => if a = target then bytes else k.ledger.code a}
        let asset := Market.Route.Costed.address (DSL.Exchange.token s)
        -- A funded request always requires an EOA. Drop its fee to
        -- isolate the receiver check from that independent restriction.
        let noFee := fun w => Next.checkLiquidity accountBook f.owner w {i with fee := none}
        if check (patch site4.target (site4.image.set 158 0xf1)) == fresh ||
            check (patch asset [0xf1]) || !noFee k || noFee (patch f.sender [0xf1]) != add then
          return false
    k := i.settle k q.receipt
    if !(p.receipt.exit == q.receipt.exit && p.receipt.gasLeft == q.receipt.gasLeft &&
      p.receipt.observed == q.receipt.observed && p.keep == q.keep) then return false
    let slots := [0,1,Exchange.factorySlot,LP.units f.sender.val]
    if !slots.all (fun slot => p.after.current slot == q.after.current slot &&
        p.after.warm slot == q.after.warm slot) then return false
    if p.after.refund != q.after.refund || p.after.logs != q.after.logs then return false
  let balances := accountBook.all fun addr =>
    let a : World.Address := ⟨addr % 2^160,Nat.mod_lt _ (by decide)⟩
    next.ledger.balance a == last.ledger.balance a
  if classified.count .receive != 2 || classified.count .swap != 37 ||
      classified.count .localCall != 49 || classified.count .quote != 21 ||
      classified.count .route != 33 || classified.count .liquidity != 18 ||
      narrowLocal != 48 || narrowPrice != 20 || pools.countP (·.receipt.exit.success) != 74 then
    return false
  if sales != 18 || sold.reverse != [9980990375996,9980954116087,100209214399833411,100245702170038503] then
    return false
  if purchases != 21 || exactOutputs != 4 || refunds != [12345,12345] ||
      receipts.reverse != [99681930384619369,99645749918694345,99609589157097050,
        10041037013187,10041073601002,10041110189017,10041146777232] then return false
  if changes.reverse != [5*10^18,10^19,10^18,5*10^17,5*10^17+14,10^19,10^9] then return false
  if routedCount != 33 || positions != 18 || initial != 5 then return false
  if !balances || covered != 39 || !rolledBack || !registryRejected then return false
  let summary := pools.map fun p =>
    (IR.Region.sig (World.Pure.input p.frame),p.receipt.exit.success,p.receipt.observed.length)
  let group := fun (tags : List Nat) (total wins children : Nat) =>
    let selected := summary.filter fun row => tags.contains row.1
    let passed := (selected.filter (·.2.1)).map Prod.fst
    selected.length == total && passed.length == wins && (selected.map (·.2.2)).sum == children &&
      tags.all passed.contains
  return group (0 :: Next.swapRows.map (·.row.tag)) 39 11 41 &&
    group (Next.routeRows.map (·.row.tag)) 33 8 109 &&
    group (Next.liquidityRows.map (·.row.tag)) 18 7 22 &&
    group (Next.quoteRows.map (fun q => (Next.quoteOp q).row.tag)) 21 8 16

example : compareAll = true := by native_decide

-- Payouts can invoke the ETH recipient. ERC-20 transfers need no recipient
-- code check. Test a second pool, a precompile and a reverting receiver.
private def receiverControls : Bool := Id.run do
  let some xs := workload | return false
  let (qs,k) := ServiceRoots.inspect plan launched (xs.take 36)
  if qs.length != 36 || !Book.covers accountBook serviceRoots tokenSites qs then return false
  let data := fun (op : Market.Operation) (args : List Nat) =>
    EVM.write 4 op.row.tag ++ args.flatMap (EVM.write 32)
  let sell := fun dst => data (.direct .tokenToEth .input true) [1000,1,2^256-1,dst]
  let buy := fun dst => data (.direct .ethToToken .input true) [1,2^256-1,dst]
  let request := fun value payload => Request.funded creator site2.target value payload 500000 1 0
  let some bad := request 0 (sell 1) | return false
  let some pool := request 0 (sell site3.target.val) | return false
  let some tokenOnly := request 1000 (buy site3.target.val) | return false
  let some registry := request 0 (sell site4.target.val) | return false
  let some i := request 0 (sell second.val) | return false
  let check := Next.checkSwap accountBook site2.target
  let patch := fun (bytes : World.Bytes) =>
    {k with ledger.code := fun a => if a = second then bytes else k.ledger.code a}
  let reject := patch [0x5f,0x5f,0xfd]
  let pricedSale := Next.checkSale accountBook tokenSites site2.target
  if !pricedSale k registry || !pricedSale reject i || pricedSale k bad || pricedSale k pool ||
      pricedSale (patch [0]) i || pricedSale (patch [0xfe]) i || pricedSale (patch [0xf1]) i ||
      pricedSale (patch (site4.image.set 13 0x16)) i then return false
  -- Never extend the empty-input result to ERC-20 calldata. Replacing
  -- the guard's final OR with AND also invalidates the payout check.
  if Market.Exact.leaf k.ledger.code site4.target || !check k registry ||
      check (patch (site4.image.set 13 0x16)) i then return false
  let some ([q],last) := driveJournal reject [i] | return false
  let some (some o) := Next.swap accountBook site2.target reject i | return false
  return !check k bad && !check k pool && check k tokenOnly && check k i &&
    !check (patch [0xf1]) i && check reject i &&
    q.receipt.observed.length == 2 && q.receipt.exit == .reverted [] &&
    q.receipt.observed.any (fun a => a.frame.codeAt == second && a.exit == .reverted []) &&
    q.receipt.exit == o.exit && q.receipt.gasLeft == o.gasLeft &&
    q.receipt.observed == o.observed &&
    [second,site2.target].all (fun a => last.ledger.balance a == k.ledger.balance a)

example : receiverControls = true := by native_decide

-- A valid setup may point at a precompile. A cheap failure is still an
-- execution. Enough frame gas to enter that child exposes the obstruction.
private def swapControls : Bool := Id.run do
  let setup := call site2 .setup [1]
  let (qs,k) := ServiceRoots.inspect plan launched [setup]
  let pay := fun gas => Request.funded creator site2.target 1 [] gas 1 0
  let some low := pay 21003 | return false
  let some high := pay 1000000 | return false
  let predict := Next.swap accountBook site2.target k
  let eligible := Next.checkSwap accountBook site2.target k
  let some (some o) := predict low | return false
  let some ([q],_) := driveJournal k [low] | return false
  let some none := predict high | return false
  let some none := interactions k [low,high] | return false
  let some (some ([cheap],_)) := interactions k [low] | return false
  let some method := Next.swapRows.head? | return false
  let short := {setup with frame.data := EVM.write 4 method.row.tag}
  let some (some malformed) := predict short | return false
  let some ([bad],_) := driveJournal k [short] | return false
  let unknown := {setup with frame.data := [1,2,3]}
  let some (some ([_,miss],_)) := interactions k [low,unknown] | return false
  let some (some ([_,mixed],_)) := mixedInputs k [low,unknown] | return false
  let some ([_,real],_) := driveJournal k [low,unknown] | return false
  return qs.length == 1 && qs.all (·.receipt.exit.success) &&
    Book.covers accountBook serviceRoots tokenSites qs && decide (high.payable k) &&
    cheap.receipt.exit == q.receipt.exit && miss.receipt.exit == .reverted [] &&
    [miss,mixed].all (fun z => z.receipt.exit == real.receipt.exit &&
      z.receipt.gasLeft == real.receipt.gasLeft && z.receipt.observed.isEmpty) &&
    eligible low && eligible short && !eligible high && !eligible setup && !eligible unknown &&
    !eligible {low with frame.codeAt := site3.target} &&
    !Next.checkSwap accountBook site2.target {k with ledger.balance := fun _ => 0} low &&
    (driveJournal k [low,high]).isNone && o.exit == .exception && o.gasLeft == 0 &&
    o.exit == q.receipt.exit && o.gasLeft == q.receipt.gasLeft &&
    malformed.exit == .reverted [] && malformed.exit == bad.receipt.exit &&
    malformed.gasLeft == bad.receipt.gasLeft && (predict setup).isNone &&
    (predict {low with frame.codeAt := site3.target}).isNone &&
    (Next.swap accountBook site3.target k low).isNone &&
    (Next.swap accountBook site2.target {k with ledger.balance := fun _ => 0} low).isNone

#guard swapControls

example : workload.any (Market.Replay.Book.check [creator.val] serviceRoots plan tokenSites launched)
    = false := by native_decide

-- The pools have identical constructor and runtime images. Swapping the two
-- roles must still break both the receipt binding and the CREATE derivation.
def swapped := [site0,site1,site3,site2,site4]
example : ¬ Bundle.Placed creator 0 swapped := by unfold Bundle.Placed; native_decide
example : matchesPlan trace swapped = false := by native_decide
example : matchesPlan (trace.take 4) plan = false := by native_decide

def altered (f : ValueReplay.Transaction → ValueReplay.Transaction) :=
  matchesPlan (trace.modify 0 f) plan

example : [
    altered (fun t => {t with sender := site1.target}),
    altered (fun t => {t with input := [0]}),
    altered (fun t => {t with access := [(site0.target.val,[0])]}),
    altered (fun t => {t with value := 1}),
    altered (fun t => {t with deploy := some 0}),
    altered (fun t => {t with limit := t.limit + 1}),
    altered (fun t => {t with used := t.used + 1}),
    altered (fun t => {t with logs := []}),
    altered (fun t => {t with result := .returned []})
  ].all (!·) = true := by native_decide
end Hence.Request
"""


LIVE_FACTORY = """
namespace Hence.Request
open IR.Auto.Batch Proof IR.Auto.ServiceReplay Market.Replay World World.Execution
set_option maxRecDepth 160000
set_option maxHeartbeats 80000000

-- Separate from the five-CREATE history. Start with its funded token holder
-- and install a factory at the registry address. CREATE and setup determine
-- the new pool, then real approval and deposit requests exercise the lookup.
private def liveSeed (code : Bytes) : Bool := Id.run do
  let asset := site0.target
  let target := site4.target
  let image := {launched with ledger.code := fun u =>
    if u == target then code else launched.ledger.code u}
  let pool := EVM.Create.address target (image.ledger.nonce target)
  let config := {registry with poolA := pool}
  let create := EVM.write 4 0x1648f38e ++ EVM.write 32 asset.val
  let some d := LocalCreate.run image ⟨target,target,creator,0,create,1100000,false⟩ | return false
  if d.exit != .returned (EVM.write 32 pool.val) || d.pending.ledger.code pool != site2.image then
    return false
  let approve := EVM.write 4 0x095ea7b3 ++ EVM.write 32 pool.val ++ EVM.write 32 2000
  let some grant := Request.funded creator asset 0 approve 250000 1 0 | return false
  let some ([approved],k) := driveJournal d.pending [grant] | return false
  if !approved.receipt.exit.success then return false
  let data := EVM.write 4 (Market.Operation.liquidity true).row.tag ++
    [1,2000,EVM.modulus-1].flatMap (EVM.write 32)
  let some i := Request.funded creator pool (10^9) data 500000 1 0 | return false
  let some ([q],_) := driveJournal k [i] | return false
  let who := pool.val :: accountBook
  let check := Next.checkChange config who tokenSites pool
  let spent := i.frame.gas - q.receipt.gasLeft
  let some (some o) := Next.liquidity who pool k i | return false
  if !check k i || !check k {i with frame.gas := spent} || check k {i with frame.gas := spent-1} ||
      o.exit != .returned (EVM.write 32 (10^9)) || o.exit != q.receipt.exit ||
      o.observed != q.receipt.observed || o.gasLeft != q.receipt.gasLeft ||
      !decide (Next.Shares.effect k i true ⟨10^9,10^9,2000⟩ o) then return false
  -- A dirty high bit or stale entry invalidates the proposed address.
  let alter := fun n => {k with ledger.state.current := fun a s =>
    if a == target && s == asset.val then n else k.ledger.state.current a s}
  if check (alter (pool.val + 2^160)) i || check (alter 0) i ||
      Next.checkChange registry who tokenSites pool k i then return false
  -- Force an unrelated slot holding the very same word. The receipt
  -- succeeds but this is not a confirmed token-keyed registry lookup.
  let changed := [0x61,0x12,0x34] ++ code.drop 3
  let wrong := {k with
    ledger.code := fun a => if a == target then changed else k.ledger.code a
    ledger.state.current := fun a s =>
      if a == target && s == 0x1234 then pool.val else k.ledger.state.current a s}
  let some ([r],_) := driveJournal wrong [i] | return false
  return Next.checkLiquidity who pool wrong i && r.receipt.exit == o.exit &&
    !Next.registryMatches config wrong target asset && !check wrong i

"""


def factory_controls(init):
    source = LIVE_FACTORY
    for compact, name in ((True, "compactFactory"), (False, "sharedFactory")):
        _, code = build(init, compact=compact)
        source += verify_market.literal(name, "EVM.Bytes", code)
        source += f"#guard liveSeed {name}\n"
    return source + "end Hence.Request\n"


def main():
    files = verify_market.emit(service_receipts.ROOT / "examples/historical")
    directory = service_receipts.ROOT / "bench/results/v1-market/replay"
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "History.lean"
        _, report, trust = market.certify(files, directory, path)
        network = report["serviceNetwork"]
        assert network["deployments"] == 5 and network["roots"] == ["poolA", "poolB"]
        assert not network["oneRootPerHistory"] and not network["transactionFees"]
        assert network["auditScope"] == "singleRootAndStableProjections"
        assert network["interleaved"]["auditGuarantees"] == ["Market.Audit", "Exchange.Represents"]
        assert "LP.Separate" in network["interleaved"]["auditRequires"]
        assert network["interleaved"]["projectionRequires"] == ["ServiceRoots.Stable"]
        assert "Coverage.Network" in network["interleaved"]["guarantees"]
        inputs = network["interleaved"]["universal"]
        assert inputs["participants"] == verify_market.history_report()["funded"]["participants"]
        next_local = inputs["participants"]["nextLocal"]
        assert next_local["theorem"] == "Market.Replay.Next.AfterPrefixes"
        assert next_local["methods"] == 12 and next_local["sufficientFrameGas"] == 76115
        assert not next_local["minimumClaimed"] and not next_local["children"]
        swap = inputs["participants"]["nextSwap"]
        assert swap["rule"] == "Market.Replay.Next.Swaps" and swap["theorem"] == next_local["theorem"]
        assert swap["requires"] == ["directPoolEntry", "Request.payable", "Replay.inBook",
                                    "swapSelectorOrEmptyData"]
        purchase = inputs["participants"]["pricedPurchase"]
        assert purchase["rule"] == "Market.Replay.Next.Purchases" and purchase["theorem"] == swap["theorem"]
        assert purchase["methods"] == 4 and purchase["receive"] and purchase["sufficientOnly"]
        assert purchase["checkRunsFrames"] and purchase["replayChild"] and not purchase["replayParent"]
        assert not purchase["minimumClaimed"] and purchase["frameGas"] == "meteredPerRequest"
        assert purchase["forecast"] == "Market.Replay.Next.purchaseFill"
        assert purchase["fields"] == ["soldETH", "boughtTokens", "resultWord"]
        assert purchase["children"] == ["balanceOf", "possibleEthRefund", "transfer"]
        assert "codeFreeNonPrecompileSenderOnPositiveRefund" in purchase["requires"]
        assert purchase["guarantees"] == ["tokenBalanceDeltasAfterSettlement", "ethRefundSeparateFromGasSettlement",
                                          "unchangedStorageOnRevert"]
        sale = inputs["participants"]["pricedSale"]
        assert sale["rule"] == "Market.Replay.Next.Sales" and sale["theorem"] == swap["theorem"]
        assert sale["methods"] == 4 and not sale["receive"] and sale["sufficientOnly"]
        assert sale["checkRunsFrames"] and sale["replayChild"] and not sale["replayParent"]
        assert not sale["minimumClaimed"] and sale["frameGas"] == "meteredPerRequest"
        assert sale["forecast"] == "Market.Replay.Next.saleFill"
        assert sale["fields"] == ["soldTokens", "boughtETH", "resultWord"]
        assert sale["children"] == ["balanceOf", "ethPayout", "transferFrom"]
        assert sale["ethCoverage"] == "Market.Exact.receiver"
        assert sale["lateRevertRequires"] == "childRevertWithEnoughGasForRollback"
        assert sale["guarantees"] == ["tokenBalanceDeltasAfterSettlement", "finiteOrUnlimitedAllowance",
                                     "ethPayoutSeparateFromGasSettlement", "unchangedStorageOnRevert",
                                     "noEthPayoutOnRevert"]
        covered = inputs["participants"]["coveredSwap"]
        assert covered["rule"] == "Market.Replay.Next.Transfers" and covered["theorem"] == swap["theorem"]
        assert covered["forecast"] == swap["forecast"] and covered["methods"] == 8 and covered["receive"]
        assert covered["requires"] == [*swap["requires"], "earlyExitOrCoveredChildren"]
        assert covered["sufficientOnly"] and not covered["checkRunsFrames"]
        assert covered["coverage"] == "Market.Exact.leaf"
        assert covered["ethCoverage"] == "Market.Exact.receiver"
        assert covered["guarantees"] == ["exactReceiptAndSettlement", "rollbackOnFailure"]
        route = inputs["participants"]["nextRoute"]
        routed = inputs["participants"]["coveredRoute"]
        assert routed["rule"] == "Market.Replay.Next.Routed" and routed["theorem"] == swap["theorem"]
        assert routed["requires"] == [*route["requires"], "boundedProbe"]
        assert routed["check"] == "Market.Replay.Next.checkRoute" and routed["methods"] == 8
        assert routed["forecast"] == route["forecast"] and not routed["receive"]
        assert routed["sufficientOnly"] and routed["checkRunsFrames"] and routed["mayRunEntireFrame"]
        assert routed["coverage"] == "World.Execution.Coverage.Suffix.checks"
        assert routed["replay"] == "concretePrefixIncludingCompletedChildren"
        assert routed["prefixFuelPerPath"] == 1024 and routed["suffixInstructionsPerPath"] == 96
        assert routed["suffixConditionalsPerPath"] == 5 and routed["guarantees"] == covered["guarantees"]
        orders = inputs["participants"]["pricedRoute"]
        assert orders["rule"] == "Market.Replay.Next.RouteOrders" and orders["theorem"] == route["theorem"]
        assert orders["check"] == "Market.Replay.Next.checkRouteOrder" and orders["methods"] == 8
        assert orders["forecast"] == "Market.Replay.Next.routePrediction"
        assert orders["postcondition"] == "Market.Replay.Next.RoutedOrder"
        assert orders["fields"] == ["sold", "bought", "result", "ether"]
        assert orders["sufficientOnly"] and orders["replayChild"] and not orders["replayParent"]
        assert orders["effect"] == "Market.Route.Trade.Delivered"
        assert "confirmedRegistryLookupOnTokenRoute" in orders["requires"]
        assert orders["registryCheck"] == "Market.Replay.Next.registryMatches"
        assert orders["registryAlternatives"] == ["immutableRuntime", "tokenKeyAndCurrentWord"]
        positions = inputs["participants"]["coveredLiquidity"]
        liquidity = inputs["participants"]["nextLiquidity"]
        assert positions["rule"] == "Market.Replay.Next.Positions" and positions["theorem"] == swap["theorem"]
        assert positions["requires"] == [*liquidity["requires"], "coveredChildren"]
        assert positions["check"] == "Market.Replay.Next.checkLiquidity" and positions["methods"] == 2
        assert positions["forecast"] == liquidity["forecast"] and not positions["receive"]
        assert positions["sufficientOnly"] and positions["purePathReplay"] and not positions["checkRunsFrames"]
        assert positions["registryCoverage"] == "Market.Exact.factoryRead"
        assert positions["storageRead"] == "IR.Auto.ReadWord.analyze" and positions["maxStepsToLoad"] == 64
        assert positions["guarantees"] == covered["guarantees"]
        changes = inputs["participants"]["pricedChange"]
        assert changes["rule"] == "Market.Replay.Next.Changes" and changes["theorem"] == swap["theorem"]
        assert changes["check"] == "Market.Replay.Next.checkChange" and changes["methods"] == 2
        assert changes["forecast"] == "Market.Replay.Next.changePlan" and changes["parent"] == liquidity["forecast"]
        assert changes["sufficientOnly"] and changes["replayChild"] and not changes["replayParent"]
        assert changes["fields"] == ["shares", "eth", "tokens"] and not changes["initialMinimumLP"]
        assert changes["initialShares"] == "fullCreditedEthBalance" and changes["initialTokens"] == "maximum"
        assert "confirmedRegistryLookupForZeroSupplyDeposit" in changes["requires"]
        assert changes["registryCheck"] == "Market.Replay.Next.registryMatches"
        assert changes["registryAlternatives"] == ["immutableRuntime", "tokenKeyAndCurrentWord"]
        assert changes["checkFailure"] == "unconfirmed" and changes["checkedMissingFill"] == "emptyRevert"
        definite = inputs["participants"]["nextDefinite"]
        assert definite["rule"] == "Market.Replay.Next.Definite" and definite["theorem"] == swap["theorem"]
        assert definite["partition"] == "Market.Replay.Next.partition" and definite["methods"] == 34
        assert definite["check"] == "Market.Replay.Next.checkNext" and definite["receive"]
        assert definite["forecast"] == "Market.Replay.Next.interaction" and definite["sufficientOnly"]
        assert definite["requires"] == [*swap["requires"][:-1], "selectedGroupCoverage"]
        assert definite["dispatchOrder"] == ["locked", "receive", "selector", "miss"]
        assert definite["coverage"]["quote"] == "Market.Exact.leaf"
        assert definite["coverage"]["route"] == "coveredRoute"
        assert definite["checkRunsFrames"] and definite["mayRunEntireFrame"]
        assert definite["coverage"]["swap"] == "coveredSwapOrSelectedSuffix"
        assert definite["coverage"]["receive"] == "coveredSwap"
        assert definite["replayGroups"] == ["route", "swap"]
        assert definite["guarantees"] == ["exactReceiptAndSettlement"]
        schedule = inputs["participants"]["nextSchedule"]
        assert schedule["theorem"] == definite["theorem"] + "At.schedule"
        assert schedule["deployed"] == "Market.NetworkHistories.Deployed.schedule"
        assert schedule["rule"] == "Market.Replay.Next.Schedule"
        assert schedule["check"] == "Market.Replay.Next.checkSchedule"
        assert schedule["forecast"] == "Market.Replay.Next.withPeers"
        assert schedule["poolCheck"] == "Market.Replay.Next.checkNextWith"
        assert schedule["poolFallback"] == definite["check"] and schedule["peerCheck"] == routed["coverage"]
        static = schedule["staticRoute"]
        assert static["check"] == "Market.Replay.Next.checkRouteInput" and static["methods"] == 8
        assert static["theorem"] == definite["theorem"] + "At.checkNextWith"
        assert static["registryHint"] == "Market.Replay.Next.registryHint"
        assert static["registryCheck"] == "Market.Replay.Next.registryMatches"
        assert not static["checkRunsFrames"] and static["sufficientOnly"]
        assert schedule["peerPrefixFuelPerPath"] == 1024
        assert schedule["checkRunsFrames"] and schedule["mayRunEntireFrame"]
        assert schedule["sufficientOnly"] and not schedule["finalForecastRequired"]
        assert schedule["requires"] == ["Book.ready", "ServiceRoots.inPlan plan", "Request.payable",
                                        "stepCoverage", "Book.covers each nonfinal record"]
        assert schedule["guarantees"] == ["definiteStepReceipts", "completeJournal"]
        covered = inputs["participants"]["nextCovered"]
        assert covered["theorem"] == schedule["rule"] + ".covered"
        assert covered["deployed"] == "Market.NetworkHistories.Deployed.covered"
        assert covered["check"] == "Market.Replay.Next.checkCovered"
        assert covered["finalCheck"] == "Market.Replay.Book.checkFrames"
        assert covered["prefixFuelPerPath"] == 1024
        assert covered["mayRunEntireFrame"] and covered["sufficientOnly"]
        assert not covered["finalForecastRequired"]
        assert covered["requires"] == ["nextSchedule", "finalFrameCoverage"]
        assert covered["guarantees"] == schedule["guarantees"] + ["Market.Replay.Book.Audited"]
        quotes = inputs["participants"]["nextQuote"]
        assert quotes["rule"] == "Market.Replay.Next.Quotes" and quotes["methods"] == 4
        assert quotes["parent"] == "Exchange.Answer.answer" and not quotes["receive"]
        priced = inputs["participants"]["pricedQuote"]
        assert priced["theorem"] == next_local["theorem"] and priced["methods"] == 4
        assert priced["rule"] == "Market.Replay.Next.Priced" and priced["sufficientFrameGas"] == 7549
        assert not priced["minimumClaimed"] and not priced["replayChild"] and not priced["replayParent"]
        assert "tokenInCertifiedList" in priced["requires"] and "poolInBook" in priced["requires"]
        assert priced["outcomes"] == ["exactReturnBytes", "emptyRevert"]
        series = inputs["participants"]["nextSeries"]
        assert series["theorem"] == "Market.Replay.Next.Sequences"
        assert series["methods"] == 34 and series["receive"] and not series["replayParent"]
        assert series["locals"] == "Market.Replay.Next.locals" and series["peers"] is None
        mixed = inputs["participants"]["nextMixed"]
        assert mixed["theorem"] == "Market.Replay.Next.Mixed"
        assert mixed["forecast"] == "Market.Replay.Next.mixed"
        assert mixed["methods"] == 34 and not mixed["replayParent"]
        assert mixed["peers"] == "World.Execution.run"
        assert inputs["funded"]["checked"] == "Market.Replay.fundingCheck"
        assert inputs["prefixes"] == dict(theorem="ServiceRoots.Prefixes", inputs="allFiniteLists",
            checked="ServiceRoots.inspect", stop="ServiceRoots.Blocked")
        assert inputs["admission"] == dict(theorem="ServiceRoots.Decides",
            check="ServiceRoots.admission", workloadAccepted=True, inputs=168,
            checkedInputs="Market.Replay.CheckedInputs")
        assert any(".networkDelivery." in f["name"] and "fundingCheck" in f["claim"]
                   for f in trust["additional"])
        book = network["interleaved"]["book"]
        assert book["workloadAccepted"] and not book["conflictFallback"]
        assert any(".networkDelivery." in f["name"] and "Book.check" in f["claim"]
                   for f in trust["additional"])
        assert any(".networkDelivery." in f["name"] for f in trust["additional"])
        assert {f["provider"] for f in trust["additional"]} == {"native_decide"}
        # Recompile only the shared definitions for the negative controls.
        pairs = service_receipts.read_images(files, directory)
        replay = service_receipts.Replay(directory, market.ROLES, "Market", pairs)
        data, _ = market.request(files, pairs, replay)
        path = Path(tmp) / "Controls.lean"
        path.write_text(data + CONTROLS + factory_controls(pairs[0][0]))
        lake_build.run(service_receipts.ROOT, "env", "lean", "--trust=0", path, check=True)
    print("Verified both Market roots and rejected changed CREATE receipts")


if __name__ == "__main__":
    main()
