"""Certify a Market delivery and replay an ETH workload against its exact linked images."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_trust
import lake_build
import service_network
import verify
import service_receipts as receipts
from service_receipts import ROLES
from verify_market import MODEL, MODEL_PROOF, literals, load

MODULES = ("FormalEVM.Market.Delivery", "FormalEVM.DSL.Service.Json", *receipts.MODULES,
           "FormalEVM.Market.StateHistory", *service_network.MODULES)
OPTIONS = """namespace FormalEVM.Request
open IR.Auto.Batch
set_option maxRecDepth 160000
set_option maxHeartbeats 80000000
"""


def network(replay):
    constructors = {
        0: ("{initial}",
            "(Market.deploy creator.val {site}.target.val [] {site}.limit (by decide) (fun _ _ => False)).1"),
        1: ("Token.Creation.installed creator.val ({target} : World.Address).val {initial}",
            "(token creator.val {site}.target.val {site}.limit [] (fun _ => False) "
            "(by decide) creator.isLt (by decide)).1"),
        2: ("{initial}", "Bundle.Item.Receipt.priced (gas := {site}.limit) provider.deployed "
            "creator {site}.target [] (by native_decide)"),
    }
    return service_network.generate(replay, ROLES, constructors, 0,
        arguments="(token : TokenPeer.Installed init1 image1) (provider : Registry.Certified registry init2 image2)",
        properties="""
def Histories (root : Bundle.Item) : Prop :=
  ∀ scope : LP.Scope, LP.Separate scope → ∀ inputs : List IR.Auto.ServiceReplay.Request,
    Eligible root.target (Market.Replay.Inputs scope) World.Execution.Coverage.Ordinary
      launched inputs →
    ∃ qs k last u, driveJournal launched inputs = some (qs,k) ∧
      qs.map (fun q => (q.frame,q.keep)) = inputs.map (fun i => (i.frame,i.keep)) ∧
      Market.Audit scope DSL.empty (qs.map (RecordedCall.pack Exchange.Invocation.mk)) u ∧
      DSL.Exchange.Valid u ∧ DSL.Ambient.Clean u ∧ Exchange.Represents scope last u ∧
      k.ledger.state.current root.target = last.current ∧ ServiceNetwork.Observed plan qs k
""", prove="""
theorem rootHistory (d : Bundle.Item)
    (net : ServiceNetwork d plan launched World.Execution.Coverage.Ordinary)
    (same : d.image = Market.code) (fresh : d.post = EVM.Deployment.initial d.target.val [])
    (budget : 742708 + EVM.Deployment.accessFee [] ≤ d.limit) : Histories d := by
  intro scope sep inputs fit
  obtain ⟨qs,k,last,ran,ordered,record,slots,history⟩ := net.recorded fit
  rw [same,fresh] at record
  have recorded : Market.Recorded scope d.target (EVM.Deployment.initial d.target.val [])
      (qs.map (RecordedCall.pack Exchange.Invocation.mk)) last := by repack_service record
  obtain ⟨u,audit,valid,clean,post⟩ := (Market.delivery.many creator.val d.limit [] budget sep recorded).2
  exact ⟨qs,k,last,u,ran,ordered,audit,valid,clean,post,slots,history⟩
""", root_proof="rootHistory {site} (linked {site} "
        "(List.getElem_mem (l := plan) (n := {index}) (by decide))) rfl rfl (by decide)")


def request(files, pairs, replay, baseline=None, *, model=False):
    plan, link = network(replay)
    imports = "".join(f"import {module}\n" for module in MODULES)
    if model:
        imports += f"import {MODEL}\n"
    claim = "Market.ModelDelivery" if model else "Market.Delivery"
    values, extra, proof = receipts.inputs(pairs, replay, baseline)
    expected = imports + OPTIONS + literals(files) + values + plan + f"""

def Required : Prop :=
  {claim} shares base actions boot body ∧
  TokenPeer.Installed init1 image1 ∧
  TokenPeer.Effects (TokenPeer.entries.map TokenPeer.interface) image1 ∧
  Registry.Certified registry init2 image2 ∧
  NetworkDelivery ∧
  installed trace ∧
  ServiceTrace.firstDivergence images DSL.Exchange.Full.program layout initial trace = none{extra}

#eval IO.println ("ABI " ++ DSL.Exchange.Full.program.abiJson.compress)
end FormalEVM.Request
"""
    binding = "import Expected\n" + OPTIONS + f"""
{link}
theorem delivered : Required := by
  have h₁ : init1 = Token.init := by native_decide
  have h₂ : image1 = Token.code := by native_decide
  have token : TokenPeer.Installed init1 image1 := by
    rw [h₁, h₂]
    exact TokenPeer.installed
  have provider : Registry.Certified registry init2 image2 :=
    Registry.certify (by decide +kernel) (by native_decide) (by native_decide)
  have service : {claim} shares base actions boot body := {MODEL_PROOF if model else "Market.delivery"}
  refine ⟨service, token, ?_, provider, networkDelivery token provider, ?_, ?_⟩
  · rw [h₂]
    exact TokenPeer.effects (by decide +kernel)
  · unfold installed
    native_decide
  · {proof}
#print axioms delivered
end FormalEVM.Request
"""
    return expected, binding


def run(source, package, directory, out, *, compare=False):
    return certify(load(source, package), directory, out, compare=compare)


def certify(files, directory, out, *, compare=False, model=False):
    """Check the same in-memory source, ABI and images as the package verifier."""
    auto_trust.check_output(out, "native")
    pairs, replay, baseline, summary = receipts.prepare(files, directory, compare, "DSL.Exchange.Full.program")
    expected, binding = request(files, pairs, replay, baseline, model=model)
    verify.WORK.mkdir(exist_ok=True)
    lake_build.build(*MODULES, *((MODEL,) if model else ()))
    checked, audit = auto_trust.instrument(binding, "native", ("Request",))
    inputs = {"Certificate.lean": "import Expected\n"}
    if "abi.json" in files:
        inputs["abi.json"] = files["abi.json"].decode()
    with TemporaryDirectory(dir=verify.WORK) as tmp:
        abi = verify.replay(inputs, Path(tmp), expected, checked, trust_audit=audit)
    proof = expected + binding.removeprefix("import Expected\n")
    if out is None:
        auto_trust.bind_proof(proof, audit.report)
    else:
        auto_trust.publish(out, proof, audit.report)
    print(f"Market, Token and Registry certified. Finite replay verified {len(replay.steps)} receipts, "
          f"{replay.nested} nested calls and {replay.gas} gas with ETH settlement.")
    print("CREATE plan and interleaved execution verified for both Market instances. "
          "The DSL audit covers eligible histories at each fixed root.")
    network_report = dict(
        creator=replay.rows[0]["from"], firstNonce=0, deployments=len(ROLES),
        roots=[name for name, i in ROLES.items() if i == 0], oneRootPerHistory=False,
        initialBalances="afterCreatePrefix", transactionFees=False,
        interleaved=dict(requires=["Request.payable", "ServiceRoots.Admits", "Coverage.Ordinary"],
                         guarantees=["driveJournal", "order", "codePreserved", "Coverage.Network",
                                     "ServiceNetwork.Observed"],
                         projectionRequires=["ServiceRoots.Stable"]),
        auditScope="singleRoot",
        requires=["LP.Separate", "Request.payable", "Market.Replay.Inputs", "Coverage.Ordinary"],
        guarantees=["driveJournal", "Market.Audit", "Exchange.Represents", "ServiceNetwork.Observed"])
    summary["serviceNetwork"] = network_report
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
