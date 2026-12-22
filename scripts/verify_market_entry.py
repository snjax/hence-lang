"""Recompile Market and verify its linked execution slices against source and deployment bytes."""
import argparse
from collections import Counter
import hashlib
import json
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_trust
import lake_build
import market_replay as replay
import verify
import verify_market as package

ENTRY = replay.HISTORY
ABI = "Hence.DSL.Service.Json"
TOKEN_HISTORY = "Hence.Market.TokenHistory"
INTERACTION_FAILURE = "Hence.Market.InteractionFailure"
STATIC = "Hence.IR.Auto.ServiceTail"

TAIL_BINDING = """
namespace Hence.Candidate
theorem suffixCheck :
    IR.Auto.ServiceReplay.staticCheck raw DSL.Exchange.Full.imports code targets = true := by native_decide
end Hence.Candidate
"""

SOURCE_BINDING = """
namespace Hence.Candidate
theorem sources : DSL.Exchange.Full.Sources Request.shares Request.base Request.actions raw where
  token := ⟨by native_decide⟩
  market := ⟨by native_decide⟩
  linked := by native_decide
end Hence.Candidate
"""


# One quantified obligation per role covers every member of the checked
# list, without assuming a successful execution or individual DSL proofs.
# The reported caps must be the very same numbers checked in Lean.
LOCAL_FRAME_CAPS = {"views": 2942, "updates": 76115}


def _local_coverage(role, cap):
    update = role == "update"
    separate = "(sep : LP.Separate live)" if update else ""
    argument = " sep" if update else ""
    return f"""
example {{p : DSL.Service.Program}} {{live : LP.Scope}} {{j : World.Execution.State}}
    {{f : World.Frame}} {{s : DSL.State}} {{m : Exchange.Method}}
    (src : DSL.Service.Translation actions (DSL.Exchange.Full.dependencies shares base) p)
    (mem : m ∈ Market.{role.title()}Replay.methods)
    (selected : Market.Replay.Chosen p (World.Pure.input f) (Candidate.witness.describe (.{role} m)))
    (allowed : ¬ IR.Auto.ServiceReplay.denied p (World.Pure.input f))
    (img : j.ledger.code f.codeAt = body) (native : World.Calls.precompile f.codeAt = false)
    (free : ¬ World.Execution.Gate.locked j f.owner)
    (fit : Market.Replay.Inputs live j f)
    (st : Market.Replay.StateAt p live (World.Execution.project j f.owner) s)
    {separate} (gas : {cap} ≤ f.gas) : Market.Replay.LocalOutcomes p live j f s m {cap} :=
  delivered.localOutcomes src (.{role} mem{argument}) selected allowed img native free fit st gas
"""


# Inspect the same witness that closes Required. A new role forces this
# match to be updated, and every signature is checked against Expected.
COVERAGE = (_local_coverage("getter", LOCAL_FRAME_CAPS["views"]) +
            _local_coverage("update", LOCAL_FRAME_CAPS["updates"])) + """
example : IR.Auto.ServiceReplay.Safety actions (DSL.Exchange.Full.dependencies shares base) body :=
  delivered.safety

example : Candidate.witness.quoteFunding body :=
  Candidate.stages.verify.quoteFunding

example : Candidate.witness.swapFunding Candidate.raw body :=
  Candidate.stages.verify.swapFunding

example : Candidate.witness.routeFunding Candidate.raw body :=
  Candidate.stages.verify.routeFunding

example : Candidate.witness.liquidityFunding Candidate.raw body :=
  Candidate.stages.verify.liquidityFunding

example : IR.Auto.ServiceReplay.Early.Failures actions (DSL.Exchange.Full.dependencies shares base) body
    Candidate.witness.early :=
  fun {_} src => Candidate.stages.verify.earlyFailures (Candidate.sources.translation.mp src)

example {p : DSL.Service.Program} {call : IR.Auto.ServiceTradeEntry.Call}
    {j : World.Execution.State} {f : World.Frame} {token : World.Address}
    (src : DSL.Service.Translation actions (DSL.Exchange.Full.dependencies shares base) p)
    (sel : IR.Auto.ServiceTradeEntry.Selected Candidate.witness.trades call f)
    (img : j.ledger.code f.codeAt = body) (native : World.Calls.precompile f.codeAt = false)
    (asset : (World.Execution.project j f.owner).current 0 = token.val) (owner : f.codeAt = f.owner)
    (bound : j.ledger.balance f.owner < EVM.modulus) (paid : f.value ≤ j.ledger.balance f.owner) :
    Candidate.witness.directRefusals Candidate.raw p body j f token call :=
  (Candidate.stages.verify.swap (Candidate.sources.translation.mp src) sel img native asset owner bound paid).2.2.1

example {p : DSL.Service.Program}
    (src : DSL.Service.Translation actions (DSL.Exchange.Full.dependencies shares base) p) :
    let w := Candidate.witness
    IR.Auto.ServiceRouteRefusal.Failures p body w.targets w.gates w.hops w.reject w.find w.factoryGas w.collect
        ⟨w.query,w.priceExit,w.peerQuote,w.settlements⟩ ∧
    IR.Auto.ServiceCollection.Failures p body w.targets w.gates w.hops w.reject w.find w.factoryGas w.collect
      w.perform w.transferGas ⟨w.query,w.priceExit,w.peerQuote,w.settlements⟩ := by
  have translated := Candidate.sources.translation.mp src
  exact ⟨Candidate.stages.verify.routedRefusals translated, Candidate.stages.verify.routedCollection translated⟩

-- Check both the concrete reporting witness and the public certificate.
example {p : DSL.Service.Program}
    (src : DSL.Service.Translation actions (DSL.Exchange.Full.dependencies shares base) p) :
    ∃ w : Market.Replay.Witness,
      IR.Auto.ServiceReplay.Early.Failures actions (DSL.Exchange.Full.dependencies shares base) body w.early ∧
      IR.Auto.ServiceRouteRefusal.Failures p body w.targets w.gates w.hops w.reject w.find w.factoryGas w.collect
        ⟨w.query,w.priceExit,w.peerQuote,w.settlements⟩ ∧
      IR.Auto.ServiceCollection.Failures p body w.targets w.gates w.hops w.reject w.find w.factoryGas w.collect
        w.perform w.transferGas ⟨w.query,w.priceExit,w.peerQuote,w.settlements⟩ := by
  obtain ⟨_,w,_,_,early,late,charge⟩ := delivered.toRequired.routedRefusals src
  exact ⟨w,early,late,charge⟩

-- No selector, valid decode or per-call protection premise in either certificate.
example {p : DSL.Service.Program} {live : LP.Scope}
    (src : DSL.Service.Translation actions (DSL.Exchange.Full.dependencies shares base) p)
    (sep : LP.Separate live) :
    IR.Auto.ServiceReplay.RevertHistory body p (Market.Replay.Inputs live)
      (Market.Replay.StateAt p live) Candidate.witness.protection := by
  have parsed := Candidate.sources.translation.mp src
  intro owner qs access last q bs record mem stop
  exact (Candidate.stages.verify.stateHistory parsed sep).reverts
    (Candidate.stages.verify.classifiedRule parsed sep) record mem stop

example {p : DSL.Service.Program} {live : LP.Scope}
    (src : DSL.Service.Translation actions (DSL.Exchange.Full.dependencies shares base) p)
    (sep : LP.Separate live) :
    ∃ w : Market.Replay.Witness, IR.Auto.ServiceReplay.RevertHistory body p (Market.Replay.Inputs live)
      (Market.Replay.StateAt p live) w.protection := by
  obtain ⟨_,w,_,_,history⟩ := delivered.toRequired.classifiedHistory src
  exact ⟨w,history sep⟩

-- Failed LP checks use the actual storage image, including the supply
-- that selected the branch. No completed external call is required.
example {p : DSL.Service.Program} {live : LP.Scope} {j : World.Execution.State}
    {f : World.Frame} {s : DSL.State} {m : IR.Auto.ServiceLiquidityEntry.Method}
    (src : DSL.Service.Translation actions (DSL.Exchange.Full.dependencies shares base) p)
    (selected : Market.Replay.Chosen p (World.Pure.input f)
      (m.endpoint Candidate.witness.issueName Candidate.witness.burnName))
    (img : j.ledger.code f.codeAt = body) (native : World.Calls.precompile f.codeAt = false)
    (rep : Exchange.Represents live (World.Execution.project j f.owner) s)
    (bad : ¬ Market.Replay.LPGuards Candidate.witness.floor.minimum j f s
      (m.branch (World.Execution.project j f.owner))) :
    IR.Auto.ServiceReplay.RejectedAt p j f s :=
  Candidate.stages.verify.liquidityRefused (Candidate.sources.translation.mp src) selected img native rep bad

-- The success report is a projection of the same history relation as
-- Request.delivered, for every accepted deployment and generated witness.
example {p : DSL.Service.Program} {live : LP.Scope} {w : Market.Replay.Witness}
    {j f s o t} (step : Market.Replay.Applied actions w p live j f s o t) :
    ∃ words : List Nat, o.exit = .returned (words.flatMap (EVM.write 32)) :=
  step.returnBytes

example {p : DSL.Service.Program} {live : LP.Scope} {w : Market.Replay.Witness}
    {j f s o t} (step : Market.Replay.Applied actions w p live j f s o t) :
    IR.Auto.ServiceReplay.Returned p j f s o t :=
  step.result

example {p : DSL.Service.Program} {live : LP.Scope} {w : Market.Replay.Witness}
    {j f s o t} (step : Market.Replay.Applied actions w p live j f s o t) :
    (w.protection f).holds j f.owner o.observed :=
  step.protected

example {p : DSL.Service.Program} {live : LP.Scope}
    (src : DSL.Service.Translation actions (DSL.Exchange.Full.dependencies shares base) p)
    (sep : LP.Separate live) :
    ∃ w : Market.Replay.Witness,
      IR.Auto.ServiceReplay.AllOutcomes body (Market.Replay.Inputs live) w.protection := by
  obtain ⟨_,w,_,_,history⟩ := delivered.toRequired.protectedHistory src
  exact ⟨w,history sep⟩

example {p : DSL.Service.Program} {live : LP.Scope}
    (src : DSL.Service.Translation actions (DSL.Exchange.Full.dependencies shares base) p)
    (sep : LP.Separate live) :
    IR.Auto.ServiceReplay.AllOutcomes body (Market.Replay.Inputs live)
      Candidate.witness.protection :=
  Candidate.stages.verify.allOutcomes (Candidate.sources.translation.mp src) sep

-- The interface and the witness used to print budgets both discharge
-- the same theorem on every supported history, including discarded frames.
example {p : DSL.Service.Program} {live : LP.Scope}
    (src : DSL.Service.Translation actions (DSL.Exchange.Full.dependencies shares base) p)
    (sep : LP.Separate live) :
    Candidate.witness.fundedHistory Candidate.raw body p live :=
  Candidate.stages.verify.fundedHistory (Candidate.sources.translation.mp src) sep

example {p : DSL.Service.Program} {live : LP.Scope}
    (src : DSL.Service.Translation actions (DSL.Exchange.Full.dependencies shares base) p)
    (sep : LP.Separate live) :
    ∃ raw w, Market.Replay.Witness.fundedHistory w raw body p live := by
  obtain ⟨raw,w,_,_,history⟩ := delivered.toRequired.fundedHistory src
  exact ⟨raw,w,history sep⟩

example {p : DSL.Service.Program} {live : LP.Scope}
    (src : DSL.Service.Translation actions (DSL.Exchange.Full.dependencies shares base) p)
    (sep : LP.Separate live) :
    ∃ raw w, History raw w p live := by
  obtain ⟨raw,w,_,run⟩ := delivered.executes src
  exact ⟨raw,w,run sep⟩

example {p : DSL.Service.Program}
    (src : DSL.Service.Translation actions (DSL.Exchange.Full.dependencies shares base) p) :
    ∃ raw w, DSL.Exchange.Full.Sources shares base actions raw ∧ Verified raw w p :=
  delivered.verified src

theorem verifyBatch {p : DSL.Service.Program}
    (src : DSL.Service.Translation actions (DSL.Exchange.Full.dependencies shares base) p) :
    Verified Candidate.raw Candidate.witness p :=
  Candidate.stages.verify.verified (Candidate.sources.translation.mp src)

example {p : DSL.Service.Program} {live : LP.Scope}
    (src : DSL.Service.Translation actions (DSL.Exchange.Full.dependencies shares base) p)
    (sep : LP.Separate live) : History Candidate.raw Candidate.witness p live :=
  ⟨Candidate.stages.verify.execution (Candidate.sources.translation.mp src) sep,
   Candidate.stages.verify.journal (Candidate.sources.translation.mp src) sep,
   Candidate.stages.verify.active (Candidate.sources.translation.mp src) sep⟩

example {j : World.Execution.State} {f : World.Frame} (img : j.ledger.code f.codeAt = body)
    (native : World.Calls.precompile f.codeAt = false) (children : World.Execution.Coverage.Children j f) :
    ∃ o, World.Execution.run j f = some o :=
  World.Execution.Coverage.run_total Candidate.stages.opcodes img native children

private def condition : IR.Auto.ServiceReplay.Guard → String
  | .nonzero i => s!"arg[{i}] != 0"
  | .notSelf i => s!"arg[{i}] != self"
  | .after i => s!"arg[{i}] > block.timestamp"
  | .until i => s!"arg[{i}] >= block.timestamp"
  | .positive i => s!"arg[{i}] > 0"
  | .value => "msg.value > 0"
  | .bound i lower strict n =>
    let arg := match i with | none => "msg.value" | some j => s!"arg[{j}]"
    let op := if lower then (if strict then ">" else ">=") else (if strict then "<" else "<=")
    s!"{arg} {op} {n}"

private def routedCondition : IR.Auto.ServiceRoutes.Test → String
  | .input g => condition g
  | .nonzero => "peer != 0"
  | .notSelf => "peer != self"

private def routedBound (g : IR.Auto.ServiceLimits.Bound) : String :=
  let value := if g.second then "peerQuote" else "price"
  let op := if g.lower then (if g.strict then ">" else ">=") else (if g.strict then "<" else "<=")
  let bound := match g.literal with
    | some n => toString n
    | none => s!"arg[{g.idx}]"
  s!"{value} {op} {bound}"

private def coverageField : Market.Replay.Role → String
  | .getter _ => "views"
  | .update _ => "updates"
  | .quote _ => "quotes.observed"
  | .direct _ => "swap"
  | .routed _ => "routedResult"
  | .liquidity _ => "liquidityRun.success"

#eval show IO Unit from do
  let w := Candidate.witness
  let rows := w.roles.map fun r => ((w.describe r).canonical, coverageField r)
  let signatures := fun mode : IR.Auto.ServiceReplay.Protection =>
    (w.roles.filter (fun r => r.protection == mode)).map fun r => (w.describe r).canonical
  let classified := (signatures .gated ++ ["receive()"],signatures .snapshot)
  let budget := w.roleBudget Candidate.raw body
  let caps := ("receive()",budget none) :: w.roles.map fun r =>
    ((w.describe r).canonical,budget (some r))
  let reads := (w.roles.filter (·.isView)).map fun r => (w.describe r).canonical
  IO.println ("HENCE_FRAME_GAS " ++ (Lean.toJson
    (caps,reads,Market.Replay.lockBudget,w.refusalBudget)).compress)
  let methods := [IR.Auto.ServiceLiquidityEntry.Method.issue,.burn]
  let guards := w.early.map fun r =>
    (((r.entry.map (·.canonical)).getD "receive()"), r.guards.map condition)
  let price := w.trades.map fun r =>
    (r.endpoint.canonical, (r.exact matches .input), r.strict)
  let empty := (w.limits.rules .ethToToken .input).select 0 true
  let floor := (w.floor.strict, w.floor.amount, w.lpLayout.minimum)
  let lp := methods.map fun m =>
    ((m.endpoint w.issueName w.burnName).canonical, (w.lpChecks m).length)
  let routes := w.hops.map fun r => (r.endpoint.canonical, r.lookup, (r.exact matches .input), r.shared.map routedCondition, r.limits.map routedBound)
  let allExits := "receive()" :: w.roles.map fun r => (w.describe r).canonical
  IO.println ("HENCE_ROLES " ++ (Lean.toJson ((rows,classified,allExits),guards,("receive()",true,empty) :: price,floor,lp,routes)).compress)
"""


class MarketAudit(auto_trust.Audit):
    def __init__(self):
        super().__init__("native", ("Candidate",))
        self.all_exits = None
        self.rows = self.classified = self.guards = self.prices = self.floor = self.lp = self.routes = None
        self.frame_gas = self.reads = self.locked = self.refusal = None

    def collect(self, used, certificate, binding):
        super().collect(used, certificate, binding)

        def extract(field):
            tag = "HENCE_" + field.replace(" ", "_").upper() + " "
            entries = [line.removeprefix(tag) for line in binding.splitlines() if line.startswith(tag)]
            if len(entries) != 1:
                raise ValueError(f"Missing or ambiguous Market {field}")
            return json.loads(entries[0])

        self.frame_gas, (self.reads, (self.locked, self.refusal)) = extract("frame gas")
        (self.rows, (self.classified, self.all_exits)), rest = extract("roles")
        self.guards, (self.prices, (self.floor, (self.lp, self.routes))) = rest

    def coverage(self, abi):
        methods = [item["name"] + "(" + ",".join(a["type"] for a in item["inputs"]) + ")"
                   for item in abi if item["type"] == "function"]
        if Counter(name for name, _ in self.rows) != Counter(methods) or len(set(methods)) != len(methods):
            raise ValueError("Market roles differ from the independent ABI")
        groups = {}
        for signature, field in self.rows:
            groups.setdefault(field, []).append(signature)
        if sum(item["type"] == "receive" for item in abi) != 1:
            raise ValueError("Expected a single Market receive endpoint")
        groups.setdefault("swap", []).append("receive()")
        # Match all roles covered by Applied.result to the independently emitted ABI.
        admitted = [sig for role in ("views", "updates", "quotes.observed", "swap",
                                     "routedResult", "liquidityRun.success")
                    for sig in groups.get(role, ())]
        liquidity = groups["liquidityRun.success"]
        if Counter(name for name, _ in self.lp) != Counter(liquidity):
            raise ValueError("Market LP refusals differ from the checked method roles")
        if Counter(name for name, _ in self.routes) != Counter(groups["routedResult"]):
            raise ValueError("Market routed guard coverage differs from the checked method roles")
        returns = methods + ["receive()"]
        if "receive()" in methods or Counter(admitted) != Counter(returns):
            raise ValueError("Market success coverage differs from the independent ABI")
        gated, snapshot = self.classified
        if (Counter(gated) != Counter(groups["views"] + groups["updates"] + groups["swap"] + groups["routedResult"] + liquidity)
                or Counter(snapshot) != Counter(groups["quotes.observed"])):
            raise ValueError("Market REVERT classifier differs from the checked method roles")
        # A single table is shared by all projections. Check the multiset before
        # converting to a dict so a duplicate cannot silently replace an entry.
        if Counter(name for name, _ in self.frame_gas) != Counter(returns):
            raise ValueError("Market gas coverage differs from the independent ABI")
        if Counter(self.reads) != Counter(groups["views"] + snapshot):
            raise ValueError("Market static gas coverage differs from the checked roles")
        caps = dict(self.frame_gas)
        if any(type(gas) is not int or not 0 < gas < 2**64
               for gas in (*caps.values(), self.locked, self.refusal)):
            raise ValueError("Invalid Market frame budget")
        local = {name: caps[name] for role in LOCAL_FRAME_CAPS for name in groups[role]}
        if any(local[name] != cap for role, cap in LOCAL_FRAME_CAPS.items() for name in groups[role]):
            raise ValueError("Market local budget differs from the checked outcomes")

        def costs(role):
            return {name: caps[name] for name in groups[role]}

        funded = dict(calldata="arbitrary", requires=["admissibleSequence", "separateKeys"],
                      lockedEntry=self.locked, invalidABIOrNonpayableValue=self.refusal,
                      admitted=caps, staticAdmitted=self.reads, boundsConsumption=False,
                      outcomes=["sourceReturn", "sourceRevert", "gateRefusal"])
        protection = dict(blocked=gated, sameEntryLedger=snapshot)
        successes = dict(returnBytes=returns, programAdmits=admitted, liquiditySettlement=liquidity,
                         reentry=protection)
        if Counter(self.all_exits) != Counter(returns):
            raise ValueError("Market all-exit coverage differs from the independent ABI")
        strict, (amount, minimum) = self.floor
        if minimum != (amount + 1 if strict else max(1, amount)):
            raise ValueError("Market initial payment differs from the source condition")
        seed = dict(comparison=">" if strict else ">=", amount=amount, effectiveMinimum=minimum)
        expected = groups["swap"] + groups["routedResult"] + liquidity
        if Counter(name for name, _ in self.guards) != Counter(expected):
            raise ValueError("Market guard coverage differs from the checked method roles")
        if Counter(name for name, _ in self.prices) != Counter(groups["swap"]):
            raise ValueError("Market direct price coverage differs from the checked method roles")
        bounds = {name: (">" if exact_input else "<") + ("" if strict else "=")
                  for name, (exact_input, strict) in self.prices}
        # An empty guard list has no failing instance. Count each condition
        # once per signature, even if it occurs twice along the same path.
        empty = [name for name, conditions in self.guards if not conditions]
        early = dict(entriesWithConditions=len(self.guards) - len(empty),
                     conditionCount=sum(len(set(gs)) for _, gs in self.guards),
                     entriesWithoutConditions=empty)
        # Conditions in earlyRequirements are checked before any interaction.
        # Lookup routes can run the next checks only after the actual child
        # returns an ABI address. Keep the two phases distinct in the report.
        stages = {name: dict(stage="afterFactory" if lookup else "afterLock", conditions=checks)
                  for name, (lookup, (_, (checks, _))) in self.routes}
        limits = {name: tests for name, (_, (_, (_, tests))) in self.routes}
        first_read = {name: "balanceOf" if exact_input else "getEthToTokenOutputPrice"
                      for name, (_, (exact_input, _)) in self.routes}
        second_read = {name: "balanceOf" for name, (_, (exact_input, _)) in self.routes if not exact_input}
        pricing = {name: "input" if exact_input else "output"
                   for name, (_, (exact_input, _)) in self.routes}
        payment = {name: "ethToTokenTransferInput" if exact_input else "ethToTokenTransferOutput"
                   for name, (_, (exact_input, _)) in self.routes}
        lookup = [name for name, (find, _) in self.routes if find]
        read_requires = ["gasToStaticCall", "completedChildIfLaunched"]
        child_failures = ["revert", "exception", "empty", "short"]
        read_reasons = ["depthLimit", *child_failures]
        routed = dict(bySignature=stages, rollback="meteredParentFrame",
                      requires=["admittedUnlockedWritableFrame", "gasToReachChecks"],
                      completedReverts=dict(signatures=list(stages),
                                            requires=["admittedUnlockedWritableFrame", "matchingStorage"],
                                            proves=["emptyRevertData", "restoredJournal", "sourceFailure",
                                                    "exactReplyConsumption", "observedCallTree", "unchangedSourceState"]),
                      factoryRefusals=dict(signatures=lookup, requires=read_requires,
                                           reasons=read_reasons + ["dirtyAddress"]),
                      firstPriceReadRefusals=dict(bySignature=first_read, requires=read_requires,
                                                  reasons=read_reasons),
                      secondPriceReadRefusals=dict(bySignature=second_read,
                                                   requires=["decodedPeerQuote", "gasToStaticCall",
                                                             "completedChild"], reasons=child_failures),
                      priceFailures=dict(bySignature=pricing, requires=["gasToStaticCall", "decodedPricingReads"],
                                         reasons=["invalidReserves", "arithmeticOverflow"]),
                      priceLimitFailures=dict(bySignature=limits, requires=["decodedPricingReads", "successfulPrice"]),
                      collectionFailures=dict(bySignature=dict.fromkeys(stages, "transferFrom"),
                                              requires=["successfulPrice", "passedLimits", "gasToCall", "completedChild"],
                                              reasons=child_failures + ["false", "dirtyBool"]),
                      peerPaymentFailures=dict(bySignature=payment,
                                               requires=["successfulPrice", "passedLimits", "fundedTransferFromTrue",
                                                         "gasToCall", "completedChildIfLaunched"],
                                               reasons=["localRefusal", *child_failures]))
        frame_support = dict(
            signatures=returns, calldata="arbitrary", check="IR.Auto.FrameSupport.inspect",
            theorem="Required.frameSupport", requires=["installedRuntime", "nonPrecompile"],
            fuel="frame.gas+1", exhausted="impossible",
            completed=["exactOutcome", "Coverage.Children"],
            missing=["differentCodeAddress", "reachedPrecompileOrUnsupportedInstruction", "noOutcome"])
        frame_aborts = dict(
            signatures=returns, calldata="arbitrary", lockedEntry=True,
            check="IR.Auto.FrameAbort.probe", demand="IR.Auto.FrameAbort.demand",
            theorem="Required.interactionFailures", exhausted="inconclusive",
            completeFor="modeledExceptionalExits", fuel="frame.gas+1",
            requires=["matchingState", "liveKeys", "separateKeys", "installedDirectRuntime", "validAmbient"],
            symbolic=["Coverage.Reached", "demandFails"],
            proves=["exactInstructionThresholdOrPermanentFault", "parentException", "zeroRemainingGas",
                    "restoredJournal", "noNewObservation", "notFunded"])
        interactions = dict(
            signatures=groups["swap"] + groups["routedResult"] + liquidity + snapshot,
            firstChildOnly=snapshot, check="Market.Replay.rejectedCall", theorem="Required.interactionFailures",
            parentResultAssumed=False, exhausted="inconclusive",
            requires=["admittedUnlockedFrame", "matchingState", "liveKeys", "separateKeys",
                      "installedDirectRuntime", "validAmbient"],
            executable=["supportedPrefix", "rejectedCall", "localTail"],
            symbolic=["Coverage.Children", "Coverage.Reached", "rejectedCall"],
            callAbort=dict(check="IR.Auto.CallAbort.probe", bridge="IR.Auto.CallAbort.inferred",
                           reasons=["stackUnderflow", "insufficientGas", "staticValueTransfer"],
                           executable=["supportedPrefix", "callException"],
                           symbolic=["Coverage.Reached", "callException"],
                           proves=["parentException", "zeroRemainingGas", "restoredJournal",
                                   "noNewObservation", "staticWriteOrBelowBudget"]),
            handlerRejection=dict(bridge="ServiceLocalRefusal.Covers.returned",
                                  check="Market.Replay.childRejection",
                                  executable=["supportedPrefix", "completedChild", "checkedHandler"],
                                  symbolic=["Coverage.Reached", "enteredCall", "completedChild"],
                                  allHandlers=["zeroStatus"], word=["shortReply"],
                                  boolean=["shortReply", "loadedWordNotOne"],
                                  copiedWord=dict(offset=0, minimumWidth=32, minimumReply=32),
                                  proves=["childAndDescendants", "exactRejectionGas",
                                          "restoredJournal", "revertOrException"]),
            localRefusal=dict(check="Market.Replay.localRefusal", reasons=["depth", "balance"],
                              executable=["supportedPrefix", "refusedStep", "checkedHandler"],
                              symbolic=["Coverage.Reached", "refusedStep"],
                              scan=dict(theorem="Required.coveredCalls", policy="allInstructionBoundaries",
                                        opcodes=["CALL", "STATICCALL"], forbidden=["DELEGATECALL"],
                                        dynamic=[], bridge="ServiceLocalRefusal.Covers.refused"),
                              handlerGas=dict(status=21, word=32, boolean="46 + expand(memory, 0, 32)"),
                              proves=["reachedCall", "refusalCause", "noNewObservation", "exactRejectionGas",
                                      "restoredJournal", "revertOrException"]),
            rejected=dict(balanceOf=child_failures, peerQuote=child_failures,
                          factory=child_failures + ["dirtyAddress"],
                          transfer=child_failures + ["false", "dirtyBool"],
                          transferFrom=child_failures + ["false", "dirtyBool"],
                          peer=child_failures, send=["revert", "exception"]),
            proves=["observedChild", "restoredJournal", "revertOrException"],
            fundedWritableOrView=["emptyRevert", "sourceFailure", "exactReplyConsumption", "unchangedSourceState"])
        execution = dict(inputs="framesWithoutReceipts", parentResultAssumed=False,
                         carries="ownerPersistentStorage", orderedReceipts=True,
                         requires=["deploymentGas", "installedDirectRuntime", "nonPrecompile",
                                   "validAmbient", "liveKeys", "separateKeys", "completedChildIfLaunched"])
        journal = dict(inputs="initialJournalAndRequests", carries="fullReversibleJournal",
                       orderedReceipts=True, parentResultAssumed=False,
                       openings=["sameTransaction", "newTransaction"],
                       credit="beforeEntry", rollback=["failed", "discarded"],
                       requires=["deploymentGas", "initialCodeAndSlots", "nonPrecompile", "directFrames",
                                 "payableRequests", "validAmbient", "liveKeys", "separateKeys",
                                 "completedChildIfLaunched"], transactionFees=False)
        active = dict(inputs="ledgerBeforeCreateAndRequests", address="createSenderNonce",
                      activation="constructorPostState", carries="fullReversibleJournal",
                      parentResultAssumed=False, childResultAssumed=False, transactionFees=False,
                      requires=["nonceBound", "nonPrecompile", "vacant", "deploymentGas", "directFrames",
                                "payableRequests", "validAmbient", "liveKeys", "separateKeys", "perFrameCoverage"],
                      preflight=dict(theorem="verifyBatch", inputs="ledgerBeforeCreateAndRequests",
                                     keys="derivedFromDecodedLPCalls", separation="distinctComputedSlots",
                                     intermediate="boundedExecutionOnce", last="inputOrMachinePrefix",
                                     exhausted="inconclusive", assumesReceipts=False),
                      perFrameCoverage=dict(
                          local=groups["views"] + groups["updates"],
                          early=["lockedEntry", "invalidABI", "nonpayableValue"],
                          preCall=dict(signatures=groups["swap"] + groups["routedResult"] + groups["liquidityRun.success"],
                                       conditions=["static", "gasBelow115", "checkedPrefixRefusal"]),
                          dynamic=dict(method="boundedMachinePrefix", fuel="verifierOnly",
                                       stopAtLocalTail=True, exhausted="inconclusive"),
                          tokenReadIfEntered=groups["quotes.observed"],
                          tokenRequires=["nonPrecompile", "FrameSupport.localOnly"],
                          externalScan=dict(check="IR.Auto.FrameSupport.accepts", entries=["pcZero", "everyJumpdest"],
                                            cuts=["STOP", "JUMP", "RETURN", "REVERT", "INVALID"],
                                            alternative="literalTargetsInClosedPrefix"),
                          fallback=["checkedRuntimeTable", "reachedImagesListedOrEmpty", "noReachedPrecompile"]))
        history = dict(scope="admissibleSequences", journal=journal, active=active, fromDeployment=True,
                       funded=funded, execution=execution,
                       frames=["kept", "discarded"], rollback=["failed", "discarded"],
                       classifiedReverts=dict(calldata="arbitrary", signatures=gated + snapshot, requires=["separateKeys"],
                                              reentry=protection,
                                              locked="gateRefusal", unlocked="sourceFailureWithObservedCallTree"),
                       allExitReentry=dict(calldata="arbitrary", signatures=self.all_exits, reentry=protection,
                                           otherFrames=["lockedEntry", "invalidABI", "nonpayableValue"]),
                       successfulCalls=successes, liquidityTransitions=liquidity,
                       swapsPreservingStorage=groups["swap"] + groups["routedResult"])
        admission = ["Request.payable", "directEntry", "Coverage.Ordinary"]
        networks = dict(theorem="Market.Replay.Deployments", requests="arbitrary",
                        deployment=["Bundle.Installed", "ServiceNetwork", "freshPools", "TokenPeers.Origin"],
                        inputs=[*admission, "Exchange.Ambient.Valid"],
                        funded=dict(theorem="Market.Replay.FundedDeployments", inputs=admission,
                                    additional=["Funds.total < EVM.modulus", "Funds.noDelegate"]),
                        admission=dict(theorem="Market.Replay.CheckedDeployments",
                                       deployment="coverage.networks.funded",
                                       check="ServiceRoots.admission", assumesReceipts=False,
                                       freeClosed="Coverage.Direct", dynamic="Coverage.Probe",
                                       fuel="frame.gas + 1", reachedPrecompile="reject"),
                        guarantees=["driveJournal", "order", "codePreserved", "ServiceNetwork.Observed"],
                        pools=dict(check="Market.Replay.poolKeys", failure="Market.Replay.PoolConflict",
                                   result="ServiceRoots.Checks.Projected"),
                        tokens=dict(check="TokenPeers.separate", failure="Market.Replay.TokenConflict",
                                    result="TokenPeers.Accounted"))
        return dict(checkedFields=groups, lifetime=False, externalBehavior="ABI", storageHistory=history,
                    networks=networks,
                    earlyRequirements=dict(self.guards), earlySummary=early, directPriceBounds=bounds,
                    initialPayment=seed, routedGuardFailures=routed, interactionFailures=interactions,
                    frameAborts=frame_aborts, frameSupport=frame_support, localFrameGasCaps=local,
                    quoteFrameGas=dict(sufficient=costs("quotes.observed"), boundsConsumption=False,
                                       requires=["matchingTokenSlot", "representableBalance",
                                                 "completedChildIfLaunched"],
                                       outcomes=["returnWord", "emptyRevert"]),
                    directFrameGas=dict(sufficient=costs("swap"), boundsConsumption=False,
                                        requires=["nonPrecompile", "completedChildIfLaunched", "writableFrame", "ownerCode",
                                                  "matchingTokenSlot", "representableBalance", "valueCredited"],
                                        outcomes=["return", "emptyRevert"]),
                    routedFrameGas=dict(sufficient=costs("routedResult"), boundsConsumption=False,
                                        requires=["nonPrecompile", "completedChildIfLaunched", "writableFrame", "ownerCode",
                                                  "matchingTokenSlot", "representableBalance",
                                                  "matchingFactorySlotIfUsed"],
                                        outcomes=["return", "emptyRevert"]),
                    liquidityFrameGas=dict(sufficient=costs("liquidityRun.success"), boundsConsumption=False,
                                           requires=["nonPrecompile", "completedChildIfLaunched", "writableFrame", "representedState",
                                                     "validState", "representableBalance", "valueCredited"],
                                           outcomes=["return", "emptyRevert"]),
                    liquidityRefusals=dict(scope="beforeFirstInteraction", requires="representedState",
                                           sourceDemands=dict(self.lp), rollback="meteredParentFrame"),
                    directRefusals=dict(signatures=groups["swap"], requires="completedBalanceOf",
                                        reasons=["invalidReserveReply", "quoteFailure", "priceLimit"],
                                        rollback="meteredParentFrame"),
                    checkedFailures=["invalidABI", "nonpayableValue", "lockedEntry"],
                    rollback="completedFramesAndChildren", completeFailureCoverage=False, sufficientGasForCalls=True)


def token_history(history):
    return history is not None and "certifiedTokens" in json.loads(history.decode("utf-8"), object_pairs_hook=verify.unique)


def profile(history, receipts, compare):
    name = "market-entry"
    if history is not None:
        name += "-tokens" if token_history(history) else "-history"
    if receipts is not None:
        name += "-receipts" + ("-compare" if compare else "")
    return name


def request(files, base, total, *, history=None, receipts=None):
    extra = discharge = ""
    main = "delivered"
    module = replay.TOTAL_HISTORY
    if history is not None:
        import market_history
        main = "contractCertified"
        rendered = market_history.render(history)
        relation, theorem, tokens = "Replayed", "replay", ""
        if token_history(history):
            module = TOKEN_HISTORY
            relation, theorem, tokens = "TokenHistory", "replayTokens", " replayTokens"
        extra = rendered + f"""
def Delivery : Prop :=
  Required ∧ Market.Replay.{relation} shares base actions boot body {base} {total} replayBatch{tokens}
"""
        discharge = f"""
theorem delivered : Delivery :=
  ⟨contractCertified, Candidate.stages.verify.{theorem} Candidate.sources Candidate.historyAccepted⟩
"""
    more = ""
    if receipts is not None:
        from service_receipts import SLICES_MODULES
        more = "".join(f"import {name}\n" for name in SLICES_MODULES)
        prior = "Required"
        if history is not None:
            prior = "Delivery"
            discharge = discharge.replace("theorem delivered :", "theorem withHistory :")
            previous = "withHistory"
        else:
            main = previous = "contractCertified"
        extra += receipts.expected + f"\ndef WithReceipts : Prop := {prior} ∧ Receipts\n"
        discharge += f"""
theorem delivered : WithReceipts := ⟨{previous}, Candidate.receiptsAccepted⟩
"""
    # Expected is independent of the compiler witness, including any concrete history.
    expected = more + f"""import {ENTRY}
import {replay.FRAME_GAS}
import {module}
import {ABI}
import Hence.Market.RootInputs
import {INTERACTION_FAILURE}
import {STATIC}
namespace Hence.Request
set_option maxRecDepth 160000
set_option maxHeartbeats 80000000
{package.literals(files)}
structure Required : Prop extends
    Market.Replay.NetworkCertified shares base actions boot body {base} {total} where
  frameSupport : IR.Auto.FrameSupport.Covers body
  suffixes : ∀ {{p}}, DSL.Service.Translation actions (DSL.Exchange.Full.dependencies shares base) p →
    IR.GatedService.TailIndependent body p
  coveredCalls : ∃ reject, World.Execution.Gate.Installed body reject ∧
    IR.Auto.ServiceLocalRefusal.Covers body reject
  interactionFailures : ∀ {{p}}, DSL.Service.Translation actions (DSL.Exchange.Full.dependencies shares base) p →
    ∃ raw w, DSL.Exchange.Full.Sources shares base actions raw ∧
      Market.Replay.Checked raw boot body {base} {total} w ∧
        w.interactionFailures raw body p ∧ w.localRefusals raw body p ∧ w.childRejections raw body p ∧
        w.callAborts raw body p ∧ w.frameAborts raw body p
def History (raw : List Nat) (w : Market.Replay.Witness) (p : DSL.Service.Program) (live : LP.Scope) :=
  w.execution raw boot body {base} {total} p live ∧ w.journal raw boot body {base} {total} p live ∧
  w.active raw boot body {base} {total} p live
def Verified (raw : List Nat) (w : Market.Replay.Witness) (p : DSL.Service.Program) :=
  w.verified raw boot body {base} {total} p
{extra}

def exportABI : IO Unit := do
  match DSL.Service.parse actions (DSL.Exchange.Full.dependencies shares base) with
  | .ok p => IO.println ("ABI " ++ p.abiJson.compress)
  | .error _ => throw (IO.userError "Invalid service")
#eval exportABI
end Hence.Request
"""
    binding = f"""import Expected
import Certificate
namespace Hence.Request
set_option maxRecDepth 160000
set_option maxHeartbeats 80000000
theorem {main} : Required where
  toNetworkCertified := (Candidate.stages.verify.deliver Candidate.sources).withNetworks
  frameSupport := IR.Auto.FrameSupport.covers Candidate.stages.opcodes
  suffixes := fun {{_}} src =>
    Candidate.dispatch.staticTails Candidate.suffixCheck (Candidate.sources.translation.mp src)
  coveredCalls := ⟨_, Candidate.stages.verify.coveredCalls Candidate.imageChecks.2⟩
  interactionFailures := fun {{_}} src =>
    ⟨Candidate.raw, Candidate.witness, Candidate.sources, Candidate.stages.verify,
      Candidate.stages.verify.interactionFailures (Candidate.sources.translation.mp src),
      Candidate.stages.verify.localRefusals Candidate.imageChecks.2 (Candidate.sources.translation.mp src),
      Candidate.stages.verify.childRejections Candidate.imageChecks.2 (Candidate.sources.translation.mp src),
      Candidate.stages.verify.callAborts (Candidate.sources.translation.mp src),
      Candidate.stages.verify.frameAborts (Candidate.sources.translation.mp src)⟩
example : Market.Replay.Deployments shares base actions boot body {base} {total} :=
  {main}.networks
theorem fundedNetworks : Market.Replay.FundedDeployments shares base actions boot body {base} {total} :=
  Market.Replay.Deployments.funded {main}.networks
theorem checkedNetworks : Market.Replay.CheckedDeployments shares base actions boot body {base} {total} :=
  Market.Replay.FundedDeployments.checkedInputs fundedNetworks
""" + COVERAGE.replace("delivered.", main + ".") + discharge + """
end Hence.Request
"""
    return expected, binding


def regenerate(files, *, export):
    # Prevent changes in byte ranges outside the partial proof.
    sources, plan, code, labels, init = package.compile_images(files, export=export)
    proof = replay.certificate(sources[-1], plan, code, labels, init=init, standalone=False)
    return proof + SOURCE_BINDING + TAIL_BINDING


def certify(files, *, export=False, history=None, trace=None, compare=False):
    proof = regenerate(files, export=export)
    inputs = {}
    if not export:
        inputs["abi.json"] = files["abi.json"].decode("utf-8")
    init, code = package.images(files)
    base, total = replay.pricing(init, code)
    receipts = None
    if trace is not None:
        import service_receipts
        receipts = service_receipts.batch(files, trace, base=base, total=total, compare=compare)
        proof += receipts.certify
    expected, binding = request(files, base, total, history=history, receipts=receipts)
    if history is not None:
        check, tokens = "witness.replay", ""
        if token_history(history):
            check, tokens = "Market.Replay.replayTokens", " Request.replayTokens"
        proof += f"""
namespace Hence.Candidate
theorem historyAccepted :
    {check} Request.shares Request.base Request.actions Request.body
      {base} {total} Request.replayBatch Request.replayFuel{tokens} = true := by native_decide
end Hence.Candidate
"""
    inputs["Certificate.lean"] = proof
    plain = binding
    binding, _ = auto_trust.instrument(binding, "native", ("Candidate",))
    audit = MarketAudit()
    with TemporaryDirectory(dir=verify.WORK) as tmp:
        abi = verify.replay(inputs, Path(tmp), expected, binding, trust_audit=audit,
                            inventory=profile(history, receipts, compare))
    coverage = audit.coverage(json.loads(abi))
    if history is not None:
        if not any(item["name"].startswith("Hence.Candidate.historyAccepted.")
                   for item in audit.report["additional"]):
            raise ValueError("The delivered certificate is missing the concrete history")
        data = json.loads(history)
        coverage["replayed"] = dict(sha256=hashlib.sha256(history).hexdigest(),
                                    requests=len(data["requests"]), verifierFuel=data["fuel"],
                                    source="ledgerBeforeCreate", includesReverts=True)
        if "certifiedTokens" in data:
            import market_history
            materialized = market_history.materialized(data)
            coverage["replayed"]["certifiedTokens"] = dict(
                addresses=[t["address"] for t in data["certifiedTokens"]],
                runtime="Token.code", model="DSL.Examples.Token", activation="installed",
                calls="allEnteredStorageOwnerFrames", storage="seedAndReachedKeys",
                materialized=materialized, transitions="nestedWithRollback",
                includesDiscarded=True, requiresVisit=True)
    if export:
        files["abi.json"] = abi.encode("utf-8")
    from protocol_package import suffix_independence
    report = dict(scope="market-linked-slices", trust=audit.report, intrinsic=base, deployment=total,
                  suffixIndependence=suffix_independence("IR.GatedService.TailIndependent"),
                  coverage=coverage, proofSHA256=hashlib.sha256(proof.encode()).hexdigest(),
                  sha256={key: hashlib.sha256(data).hexdigest() for key, data in files.items()})

    if receipts is not None:
        if not any(item["name"].startswith("Hence.Candidate.receiptsAccepted.")
                   and "checkedService" in item["claim"] for item in audit.report["additional"]):
            raise ValueError("Missing checked DSL replay")
        auto_trust.bind_proof(expected + proof + plain, audit.report)
        report["replay"] = dict(**receipts.summary, certificateSHA256=audit.report["sourceProofSHA256"])
    return report


def run(source, folder, *, export=False, history=None, trace=None, compare=False):
    files = package.read(source, package.SOURCES) if export else package.load(source, folder)
    if export and (folder.exists() or folder.is_symlink()):
        raise FileExistsError(folder)
    verify.WORK.mkdir(exist_ok=True)
    modules = ()
    if trace is not None:
        from service_receipts import SLICES_MODULES
        modules = SLICES_MODULES
    lake_build.build(*replay.REPLAY_MODULES, ABI, "Hence.Market.RootInputs", INTERACTION_FAILURE, STATIC, *modules,
                     *((TOKEN_HISTORY,) if token_history(history) else ()),
                     stdout=subprocess.DEVNULL)
    report = certify(files, export=export, history=history, trace=trace, compare=compare)
    if export:
        folder.mkdir(parents=True)
        for name, data in files.items():
            (folder / name).write_bytes(data)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="directory with the three independent .hence sources")
    parser.add_argument("package", type=Path, help="six data files, no executable proof code")
    parser.add_argument("--export", action="store_true", help="produce a fresh checked package")
    parser.add_argument("--history", type=Path, help="also certify a concrete deployment and request history")
    args = parser.parse_args()
    report = run(args.source, args.package, export=args.export,
                 history=package.bounded(args.history, 1000000) if args.history else None)
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
