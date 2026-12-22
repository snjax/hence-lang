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

MODULES = ("Hence.Market.Delivery", "Hence.DSL.Service.Json", *receipts.MODULES,
           "Hence.Market.Book", *service_network.MODULES)
OPTIONS = """namespace Hence.Request
open IR.Auto.Batch
set_option maxRecDepth 160000
set_option maxHeartbeats 80000000
"""


def network(replay):
    _, origins, declarations, book, checked = receipts.participants()
    # The fixed five images and post-CREATE balances must discharge funding.
    # A hint from the producer cannot weaken the expected theorem.
    claim, term = receipts.histories(origins, True)
    return service_network.market(replay, ROLES,
        "(Market.deploy creator.val {site}.target.val {site}.access {site}.limit (by decide) (fun _ _ => False)).1",
        extra=" (tokenImage : image1 = Token.code)",
        extension=(f"""{claim} ∧
  {book} ∧ ServiceRoots.Decides plan launched ∧
  workload.any (ServiceRoots.admission plan launched) = true""",
                   f"""{term},
    Market.Replay.Book.Certified.withAdmission ({checked})
      (cert.deployed settled free).installed linked"""),
        properties="""
def serviceSpec : ServiceRoots.Interface LP.Scope where
  valid := LP.Separate
  allowed := Market.Replay.Inputs
  result := fun scope _ qs last => ∃ u,
    Market.Audit scope DSL.empty (qs.map (RecordedCall.pack Exchange.Invocation.mk)) u ∧
    DSL.Exchange.Valid u ∧ DSL.Ambient.Clean u ∧ Exchange.Represents scope last u
""" + declarations, prove="""
theorem rootRule (d : Bundle.Item)
    (same : d.image = Market.code) (fresh : d.post = EVM.Deployment.initial d.target.val d.access)
    (budget : Market.creationGas + EVM.Deployment.accessFee d.access ≤ d.limit) : serviceSpec.Rule d := by
  intro scope sep qs last record
  rw [same,fresh] at record
  have recorded : Market.Recorded scope d.target (EVM.Deployment.initial d.target.val d.access)
      (qs.map (RecordedCall.pack Exchange.Invocation.mk)) last := by repack_service record
  exact (Market.delivery.many creator.val d.limit d.access budget sep recorded).2
""", root_proof="rootRule {site} rfl rfl (by decide)")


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
  ServiceTrace.withLeaves images DSL.Exchange.Full.program layout initial trace [tokenModel] = none{extra}

def exportABI : IO Unit := IO.println ("ABI " ++ DSL.Exchange.Full.program.abiJson.compress)
#eval exportABI
end Hence.Request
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
  refine ⟨service, token, ?_, provider, networkDelivery token provider h₂, ?_, ?_⟩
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
        abi = verify.replay(inputs, Path(tmp), expected, checked, trust_audit=audit,
                            inventory="market-replay" + ("-model" if model else "") +
                            ("-compare" if compare else ""))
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
    summary["serviceNetwork"]["interleaved"]["universal"] = receipts.history_report(
        replay, True, ["Request.payable", "directEntry", "Coverage.Ordinary"],
        ["Funds.total < EVM.modulus", "Funds.noDelegate"])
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
