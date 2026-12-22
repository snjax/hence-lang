"""Certify a Market delivery and replay an ETH workload against its exact linked images."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_trust
import protocol_cover as coverage
import lake_build
import service_network
from service_requests import read_requests
import verify
import service_receipts as receipts
from service_receipts import ROLES
from verify_market import MODEL, MODEL_PROOF, NETWORKS, STATIC, TAIL, load, participant_report, static_proof
from verify_market import network_literals as literals

MODULES = (STATIC, NETWORKS, "Hence.DSL.Service.Json", *receipts.MODULES,
           "Hence.Market.Book", *service_network.MODULES)
INPUT_BOOK = "Hence.Market.InputBook"
FRESH = ("Hence.Market.Selected", "Hence.IR.Auto.Batch.TransactionReport")
OPTIONS = """namespace Hence.Request
open IR.Auto.Batch
set_option maxRecDepth 160000
set_option maxHeartbeats 80000000
"""


def fresh_input(terms):
    return """
open IR.Auto
def envelopes : List (Option ServiceReplay.Request) :=
  [""" + ",\n    ".join(terms) + """]
def selected := envelopes.mapM id
"""


REPORT = """
open IR.Auto IR.Auto.ServiceReplay
private def obstruction (xs : List ServiceReplay.Request) : IO.Error :=
  let (qs,k) := ServiceRoots.inspect plan launched xs
  match xs[qs.length]? with
  | none => IO.userError "Market journal replay failed"
  | some i =>
    let cause :=
      if !ServiceRoots.inPlan plan i then "target outside deployment"
      else if ¬ i.payable k then "invalid sender or insufficient funds for value and gas"
      else "unsupported execution"
    IO.userError s!"Market request at index {qs.length}: {cause}"

#eval show IO Unit from do
  let some xs := selected
    | throw (IO.userError s!"Invalid Market request at index {envelopes.findIdx Option.isNone}")
  unless xs.all (ServiceRoots.inPlan plan) do throw (obstruction xs)
  let some (samples,_) := JournalReplay.play launched xs | throw (obstruction xs)
  let rows := samples.map fun q =>
    Lean.Json.mkObj [("summary", ProjectReplay.summaryTx q.tx q.keep),
      ("receipt", ProjectReplay.receiptTx q.tx)]
  IO.println ("HENCE_MARKET_CALLS " ++ (Lean.toJson rows).compress)
"""


def network(replay, fresh=None, *, audit=None):
    _, origins, declarations, book, checked = receipts.participants()
    # The fixed five images and post-CREATE balances must discharge funding.
    # A hint from the producer cannot weaken the expected theorem.
    claim = "Market.NetworkHistories.Deployed serviceRoots plan creator tokenSites launched"
    term = f"""Market.NetworkHistories.deployed Market.delivery.networks
      (cert.deployed settled free) linked subset
      (by simp only [serviceRoots,List.forall_mem_cons]
          repeat' first | exact List.forall_mem_nil _ | constructor)
      {origins} (fun _ => rfl) (((trace.take Request.plan.length).getLast?.map (·.balances)).getD [])
      rfl (by native_decide)"""
    extra = f"""{book} ∧ ServiceRoots.Decides plan launched ∧
  workload.any (ServiceRoots.admission plan launched) = true"""
    proof = f"""Market.Replay.Book.Certified.withAdmission ({checked})
      (cert.deployed settled free).installed linked"""
    if fresh is not None:
        declarations += fresh_input(fresh[0])
        extra = f"""({extra}) ∧
  Market.Replay.Book.Selected serviceSpec.result serviceRoots plan creator tokenSites launched selected"""
        proof += f""",
    Market.Replay.Book.Certified.selected ({checked})"""
    if audit is not None:
        # Bind the same request list used for entry coverage. The input audit
        # cannot depend on accounts discovered from the observed call tree.
        claim = f"({claim} ∧ Market.Replay.Book.InputAudit serviceRoots plan creator tokenSites launched {audit})"
        term = f"""(let deployed := {term}
     ⟨deployed,Market.Replay.Book.inputAudit deployed (by native_decide)⟩)"""
    return service_network.market(replay, ROLES,
        "(Market.deploy creator.val {site}.target.val {site}.access {site}.limit (by decide) (fun _ _ => False)).1",
        extra=" (tokenImage : image1 = Token.code)",
        extension=(f"{claim} ∧\n  {extra}", f"{term},\n    {proof}"),
        properties="abbrev serviceSpec := Market.serviceSpec\n" + declarations,
        prove="", root_proof="Market.delivery.rootRule {site} rfl rfl")


def request(files, pairs, replay, baseline=None, *, model=False, fresh=None, cover=False):
    inputs = "selected" if fresh is not None else "workload"
    plan, link = network(replay, fresh, audit=inputs if cover else None)
    imports = "".join(f"import {module}\n" for module in MODULES + (FRESH if fresh is not None else ()))
    if model:
        imports += f"import {MODEL}\n"
    claim = "Market.ModelDelivery" if model else "Market.Delivery"
    values, extra, proof = receipts.inputs(pairs, replay, baseline)
    if cover:
        imports += coverage.IMPORT + f"import {INPUT_BOOK}\n"
        plan += coverage.MARKET.format(inputs=inputs)
    expected = imports + OPTIONS + literals(files) + values + plan + f"""

def Required : Prop :=
{coverage.CLAIM if cover else ""}  {claim} shares base actions boot body ∧
  TokenPeer.Installed init1 image1 ∧
  TokenPeer.Effects (TokenPeer.entries.map TokenPeer.interface) image1 ∧
  Registry.Certified registry init2 image2 ∧
  NetworkDelivery ∧
  Market.NetworkHistories body ∧
  {TAIL} ∧
  installed trace ∧
  ServiceTrace.withLeaves images DSL.Exchange.Full.program layout initial trace [tokenModel] = none{extra}

def exportABI : IO Unit := IO.println ("ABI " ++ DSL.Exchange.Full.program.abiJson.compress)
#eval exportABI
end Hence.Request
"""
    binding = "import Expected\n" + OPTIONS + f"""
{REPORT if fresh is not None else ""}
{coverage.REPORT if cover else ""}{link}
theorem delivered : Required := by
{coverage.PROVE if cover else ""}  have h₁ : init1 = Token.init := by native_decide
  have h₂ : image1 = Token.code := by native_decide
  have token : TokenPeer.Installed init1 image1 := by
    rw [h₁, h₂]
    exact TokenPeer.installed
  have provider : Registry.Certified registry init2 image2 :=
    Registry.certify (by decide +kernel) (by native_decide) (by native_decide)
  have service : {claim} shares base actions boot body := {MODEL_PROOF if model else "Market.delivery"}
{static_proof(model)}  refine ⟨service, token, ?_, provider, networkDelivery token provider h₂,
    service{".certified" if model else ""}.networks, tails, ?_, ?_⟩
  · rw [h₂]
    exact TokenPeer.effects (by decide +kernel)
  · unfold installed
    native_decide
  · {proof}
#print axioms delivered
end Hence.Request
"""
    return expected, binding


def run(source, package, directory, out, *, compare=False):
    return certify(load(source, package), directory, out, compare=compare)


def certify(files, directory, out, *, compare=False, model=False, requests=None, cover=False):
    """Check the same in-memory source, ABI and images as the package verifier."""
    if requests is not None and not model:
        raise ValueError("Market requests require model delivery")
    fresh = read_requests(requests) if requests is not None else None
    auto_trust.check_output(out, "native")
    pairs, replay, baseline, summary = receipts.prepare(files, directory, compare, "DSL.Exchange.Full.program")
    expected, binding = request(files, pairs, replay, baseline, model=model, fresh=fresh, cover=cover)
    verify.WORK.mkdir(exist_ok=True)
    lake_build.build(*MODULES, *((MODEL,) if model else ()), *(FRESH if fresh is not None else ()),
                     *((coverage.MODULE, INPUT_BOOK) if cover else ()))

    def collect(output):
        if cover:
            summary["coverage"] = coverage.report(output)
            summary["coverage"]["inputAudit"] = dict(
                theorem="Market.Replay.Book.InputAudit",
                source="selected" if fresh is not None else "workload",
                participants="Market.Replay.Book.fromInputs", check="Market.Replay.Next.checkCovered")
        if fresh is None:
            return
        line, = (s for s in output.splitlines() if s.startswith("HENCE_MARKET_CALLS "))
        rows = json.loads(line.removeprefix("HENCE_MARKET_CALLS "), object_pairs_hook=verify.unique)
        if not isinstance(rows, list) or len(rows) != len(fresh[0]):
            raise ValueError("Missing computed Market responses")
        summary["selected"] = dict(theorem="Market.Replay.Book.Selected", sha256=fresh[1],
                                   start="post-CREATE", conflictFallback=False, execution=rows)

    checked, audit = auto_trust.instrument(binding, "native", ("Request",))
    inputs = {"Certificate.lean": "import Expected\n"}
    if "abi.json" in files:
        inputs["abi.json"] = files["abi.json"].decode()
    with TemporaryDirectory(dir=verify.WORK) as tmp, coverage.diagnostics(cover):
        abi = verify.replay(inputs, Path(tmp), expected, checked, trust_audit=audit,
                            inventory="market-replay" + ("-model" if model else "") +
                            ("-compare" if compare else "") + ("-requests" if fresh is not None else "") +
                            ("-cover" if cover else ""),
                            diagnostics=collect if fresh is not None or cover else None)
    proof = expected + binding.removeprefix("import Expected\n")
    if out is None:
        auto_trust.bind_proof(proof, audit.report)
    else:
        auto_trust.publish(out, proof, audit.report)
    print(f"Market, Token and Registry certified. Finite replay verified {len(replay.steps)} receipts, "
          f"{replay.nested} nested calls and {replay.gas} gas with ETH settlement.")
    print("CREATE plan and interleaved execution verified for both Market instances. "
          "Each stable projection has its own DSL audit.")
    summary["serviceNetwork"] = service_network.report(replay, ROLES)
    universal = receipts.history_report(
        replay, True, ["Request.payable", "directEntry", "Coverage.Ordinary"],
        ["Funds.total < EVM.modulus", "Funds.noDelegate"])
    universal["prefixes"] = dict(theorem="ServiceRoots.Prefixes", inputs="allFiniteLists",
                                 checked="ServiceRoots.inspect", stop="ServiceRoots.Blocked")
    universal["participants"] = participant_report()
    summary["serviceNetwork"]["interleaved"]["universal"] = universal
    summary["serviceNetwork"]["interleaved"]["book"] = receipts.book_report()
    if baseline:
        print("Verified observable prefix against historical V1 (count, Market gas, V1 gas)", baseline[1])
    return abi.encode(), summary, audit.report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("package", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("proof", type=Path)
    parser.add_argument("--compare", action="store_true", help="also check the historical V1 execution and totals")
    args = parser.parse_args()
    run(args.source, args.package, args.directory, args.proof, compare=args.compare)
