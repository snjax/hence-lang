"""Closed Lean inputs for a recompiled service and its recorded network."""
from dataclasses import dataclass

import service_network
import verify
from verify_market import images, literal
from verify_three_pool import peer_image
from value_replay import Replay, comparison_report, render_comparison

ROOT = verify.ROOT
ROLES = dict(tokenA=1, tokenB=1, poolA=0, poolB=0, registry=2)

MODULES = ("Hence.Registry.Certified", "Hence.IR.Auto.Batch.TokenPeer",
           "Hence.IR.Auto.Batch.CompareReplay", "Hence.IR.Auto.Batch.ServiceLeaves")
SLICES_MODULES = (*MODULES, *service_network.MODULES, "Hence.Market.Book",
                  "Hence.Market.RootInputs", "Hence.Market.NetworkForecast")


@dataclass(frozen=True)
class Batch:
    expected: str
    certify: str
    summary: dict


def read_images(files, directory):
    pairs = [tuple(images(files))]
    for parent, name in ((ROOT / "backend", "token"), (directory, "registry")):
        pairs.append(tuple(peer_image(parent / f"{name}.{part}.hex") for part in ("creation", "runtime")))
    return pairs


def original(directory, pairs, replay):
    declarations, summary = original_data(directory, pairs, replay)
    return declarations, render_comparison(summary)


def original_data(directory, pairs, replay):
    source = ROOT / "experiment/uniswap"
    original_pair = tuple(peer_image(source / f) for f in ("upstream/exchange.txt", "original.hex"))
    other = Replay(directory / "v1", ROLES, "V1", [original_pair, *pairs[1:]])
    summary = comparison_report(replay, other)
    declarations = "namespace Original\n"
    declarations += literal("init0", "EVM.Bytes", original_pair[0])
    declarations += literal("image0", "EVM.Bytes", original_pair[1])
    declarations += other.definition() + "end Original\n"
    return declarations, summary


def inputs(pairs, replay, baseline=None):
    peers = "".join(literal(f"{name}{i}", "EVM.Bytes", code)
                    for i, pair in enumerate(pairs[1:], 1)
                    for name, code in zip(("init", "image"), pair, strict=True))
    roles = ", ".join(replay.addresses[k] for k in ("tokenA", "tokenB", "poolA", "poolB"))
    addresses = ", ".join(f'({replay.addresses[k]}, {i})' for k, i in ROLES.items())
    declarations = extra = ""
    proof = "native_decide"
    if baseline:
        declarations, summary = baseline
        extra = f""" ∧
  installed Original.trace ∧
  ValueReplay.firstFailure Original.images initial Original.trace = none ∧
  CompareReplay.summarize initial trace Original.trace = some {summary}"""
        proof = """refine ⟨?_, ?_, ?_, ?_⟩
    · native_decide
    · unfold installed
      native_decide
    · native_decide
    · native_decide"""
    expected = peers + f"""
def init0 := boot
def image0 := body
def registry : Registry.Config := ⟨{roles}⟩
{replay.definition()}
{declarations}
def tokenModel := ServiceTrace.token 1 (initial.map Prod.fst)

def layout : ServiceTrace.Layout where
  slot
    | .scalar "token" => some 0
    | .scalar "shares" => some 1
    | .scalar "factory" => some Exchange.factorySlot
    | .field "units" a => some (LP.units a)
    | .relation "limit" a b => some (LP.limit a b)
    | _ => none
  derived := [.scalar "tokenName",.scalar "tokenSymbol",.scalar "tokenDecimals"]
  observed := [.scalar "factory",.scalar "token",.scalar "shares"] ++
    initial.flatMap fun row => .field "units" row.1.val ::
      initial.map fun col => .relation "limit" row.1.val col.1.val
def installations : List (World.Address × Nat) := [{addresses}]
def installed (txs : List ValueReplay.Transaction) : Prop :=
  (txs.filterMap fun t => t.deploy.map (t.target, ·)) = installations
"""
    return expected, extra, proof


def prepare(files, directory, compare, model):
    pairs = read_images(files, directory)
    replay = Replay(directory, ROLES, "Market", pairs)
    summary = dict(column="Market", transactions=len(replay.steps), nested=replay.nested,
                   gasUsed=replay.gas, addresses=replay.addresses,
                   serviceModel=model,
                   tokenModel=dict(check="ServiceTrace.withLeaves", model="DSL.Examples.Token",
                                   instances=[role for role, idx in ROLES.items() if idx == 1],
                                   scope="supplied trace only, direct and nested, sampled and written slots"))
    baseline = None
    if compare:
        declarations, comparison = original_data(directory, pairs, replay)
        baseline = declarations, render_comparison(comparison)
        summary["comparison"] = comparison
    return pairs, replay, baseline, summary


def funding_candidate(pairs, balances):
    """Untrusted hint only. Lean checks the live plan and CREATE-prefix balances."""
    from auto_proof import opcodes
    return sum(balances.values()) < 2**256 and all(0xf4 not in opcodes(code) for _, code in pairs)


def participants():
    """Tie each token origin to its own certified deployment in the common plan."""
    peers = [i for i, idx in enumerate(ROLES.values()) if idx == 1]
    tokens = ", ".join(f"site{i}.target" for i in peers)
    origins = "(List.forall_mem_nil _)"
    for i in reversed(peers):
        origin = (f"Market.Replay.Book.tokenOrigin (d := site{i}) cert (cert.deployed settled free) "
                  f"(List.getElem_mem (l := Request.plan) (n := {i}) (by decide)) tokenImage rfl")
        origins = f"(List.forall_mem_cons.mpr ⟨{origin}, {origins}⟩)"
    declarations = f"""def tokenSites := [{tokens}]
def accountBook := Market.Replay.Book.accounts initial (trace.drop plan.length)
def workload := FundedInputs.requests (trace.drop plan.length)"""
    claim = ("Market.Replay.Book.Certified serviceSpec.result serviceRoots plan creator "
             "tokenSites launched accountBook workload")
    proof = f"""Market.Replay.Book.certify (result := serviceSpec.result)
      (cert.deployed settled free).installed linked subset rules
      {origins} (by native_decide) (by native_decide)"""
    return peers, origins, declarations, claim, proof


def book_report():
    return dict(
        theorem="Market.Replay.Book.Certified", check="Market.Replay.Book.check",
        accounts="Market.Replay.Book.accounts", requests="arbitrary admitted histories",
        cells=["LP allowances", "token balances", "token allowances"],
        workloadAccepted=True, conflictFallback=False)


def histories(origins, funded_inputs, args):
    """Instantiate one input-only theorem with the result chosen by the verifier."""
    # Keep the more general result for networks with delegation or large allocations.
    target = "serviceSpec.result serviceRoots plan creator tokenSites launched"
    claim = f"Market.Replay.Universal {target}"
    term = f"Market.Replay.universal (result := serviceSpec.result) (cert.deployed settled free).installed linked subset rules {origins}"
    prefixes = f"ServiceRoots.Prefixes plan launched (Market.Replay.Results {target})"
    forecast = f"Market.Replay.LocalAfterPrefixes {args} serviceRoots plan launched"
    images = "(by simp only [serviceRoots,List.forall_mem_cons]; repeat' first | exact List.forall_mem_nil _ | constructor)"
    if funded_inputs:
        claim = f"""({claim} ∧ Market.Replay.Funded {target} ∧ Market.Replay.CheckedInputs {target} ∧
   {prefixes} ∧
   {forecast})"""
        term = f"""Market.Replay.withLocalForecast (cert.deployed settled free).installed linked subset
      {images}
      (Market.Replay.Universal.withFunds ({term}) (cert.deployed settled free)
      linked (fun _ => rfl) (((trace.take Request.plan.length).getLast?.map (·.balances)).getD [])
      rfl (by native_decide))"""
    else:
        # The ordinary entry theorem is insufficient to establish arbitrary prefixes here.
        claim = f"({claim} ∧ ({prefixes} → {forecast}))"
        term = f"⟨{term}, Market.Replay.localAfterPrefixes linked subset {images}⟩"
    return claim, term


def history_report(replay, funded_inputs, conditions, funding):
    funded = None
    if funded_inputs:
        funded = dict(theorem="Market.Replay.Funded", conditions=funding,
                      checked="Market.Replay.fundingCheck", balances="afterCreatePrefix")
    return dict(
        theorem="Market.Replay.Universal", requests="arbitrary", transactionFees=True,
        tokens=[list(ROLES)[i] for i, idx in enumerate(ROLES.values()) if idx == 1], conditions=conditions, funded=funded,
        admission=dict(theorem="ServiceRoots.Decides", check="ServiceRoots.admission",
                       workloadAccepted=True, inputs=len(replay.rows) - len(ROLES),
                       checkedInputs="Market.Replay.CheckedInputs" if funded else None))


def batch(files, directory, *, base, total, compare=False):
    """Bind the replay to the three user-supplied DSL sources, not Candidate.raw."""
    model = "DSL.Service.parse actions (DSL.Exchange.Full.dependencies shares base)"
    pairs, replay, baseline, summary = prepare(files, directory, compare, model)
    values, extra, proof = inputs(pairs, replay, baseline)
    args = f"shares base actions boot body {base} {total}"
    _, origins, declarations, book, checked = participants()
    funded = funding_candidate(pairs, replay.rows[len(ROLES) - 1]["balances"])
    claim, term = histories(origins, funded, args)
    plan, link = service_network.market(replay, ROLES,
        "service.installation.receipt creator {site}.target {site}.limit {site}.access (by decide)",
        extra=f" (service : Market.Replay.Required {args}) (tokenImage : image1 = Token.code)",
        properties=f"""def serviceSpec := Market.Replay.networkSpec {args}
{declarations}
def closingBalances := (trace.getLast?.map (·.balances)).getD []""",
        prove="", root_proof="service.networkRule {site} rfl rfl",
        extension=(f"""Market.Replay.RootSlotAudits {args} serviceRoots plan launched World.Execution.Coverage.Ordinary ∧
  {claim} ∧
  {book} ∧
  Market.Replay.Automatic {args} serviceRoots plan creator tokenSites launched workload closingBalances ∧
  ServiceRoots.Decides plan launched ∧
  workload.any (ServiceRoots.admission plan launched) = true""",
                   f"""service.rootSlotAudits
      (serviceSpec.rootAudits
        (ServiceRoots.certify (cert.deployed settled free).installed linked (fun _ mem => mem)) subset rules)
      (fun d mem => linked d (subset mem))
      (by simp only [serviceRoots,List.forall_mem_cons]; repeat' first | exact List.forall_mem_nil _ | constructor),
    {term},
    {checked},
    Market.Replay.Automatic.withAdmission
      (Market.Replay.automatic (cert.deployed settled free).installed linked subset rules (by native_decide))
      (cert.deployed settled free).installed linked"""))
    summary["serviceNetwork"] = service_network.report(replay, ROLES, audit="ServiceReplay.Audit",
        guarantees=("ServiceReplay.AllOutcomes", "ServiceReplay.RevertHistory",
                    "ServiceReplay.FundedHistory"))
    universal = history_report(replay, funded, "coverage.networks", "coverage.networks.funded")
    if funded:
        universal["prefixes"] = dict(theorem="ServiceRoots.Prefixes", inspect="ServiceRoots.inspect",
                                     requests="all finite lists", stop="ServiceRoots.Blocked")
        universal["localForecast"] = dict(
            theorem="Market.Replay.LocalAfterPrefixes", roles=["getter", "update"],
            inputs=["Market.Replay.poolKeys", "Market.Replay.Witness.localCheck"],
            prediction="Market.Replay.predictLocal", result="exact exit, no child calls",
            allowanceKeys="verified pool footprint")
    summary["serviceNetwork"]["interleaved"]["universal"] = universal
    summary["serviceNetwork"]["interleaved"]["book"] = book_report()
    summary["serviceNetwork"]["interleaved"]["slotPolicy"] = dict(
        theorem="Market.Replay.RootSlotAudits", requires=["ServiceRoots.ChildInputs", "ServiceRoots.safeVisits"],
        permits=["getter", "quote", "direct", "routed", "receive"], scope="persistent storage")
    summary["serviceNetwork"]["interleaved"]["projection"] = dict(
        theorem="Market.Replay.Automatic", inputs=len(replay.rows) - len(ROLES),
        checked=["ServiceRoots.checkRoots", "Market.Replay.keysOk", "FrameReplay.validates",
                 "TokenPeers.deployed"], transactionFees=True, closingBalances=True)
    expected = f"""
open IR.Auto.Batch
{values}
{plan}
def checkedService : Bool :=
  match DSL.Service.parse actions (DSL.Exchange.Full.dependencies shares base) with
  | .error _ => false
  | .ok p => (ServiceTrace.withLeaves images p layout initial trace [tokenModel]).isNone

def Receipts : Prop :=
  TokenPeer.Installed init1 image1 ∧
  TokenPeer.Effects (TokenPeer.entries.map TokenPeer.interface) image1 ∧
  Registry.Certified registry init2 image2 ∧
  NetworkDelivery ∧
  installed trace ∧
  checkedService = true{extra}
"""
    certify = f"""
namespace Hence.Candidate
open Request IR.Auto.Batch
set_option maxRecDepth 160000
set_option maxHeartbeats 80000000
{link}
theorem receiptsAccepted : Request.Receipts := by
  have h₁ : init1 = Token.init := by native_decide
  have h₂ : image1 = Token.code := by native_decide
  have token : TokenPeer.Installed init1 image1 := by
    rw [h₁, h₂]
    exact TokenPeer.installed
  have provider : Registry.Certified registry init2 image2 :=
    Registry.certify (by decide +kernel) (by native_decide) (by native_decide)
  refine ⟨token, ?_, provider, networkDelivery token provider (stages.verify.deliver sources) h₂, ?_, ?_⟩
  · rw [h₂]
    exact TokenPeer.effects (by decide +kernel)
  · unfold installed
    native_decide
  · {proof}
end Hence.Candidate
"""
    return Batch(expected, certify, summary)
