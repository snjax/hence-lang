"""Certify a Market delivery and replay an ETH workload against its exact linked images."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_trust
import lake_build
import verify
from verify_market import images, literals, literal, load
from verify_three_pool import peer_image
from value_replay import Replay, comparison_report, render_comparison

ROOT = verify.ROOT
ROLES = dict(tokenA=1, tokenB=1, poolA=0, poolB=0, registry=2)
MODULES = ("FormalEVM.Market.Delivery", "FormalEVM.DSL.Service.Json",
           "FormalEVM.Registry.Certified", "FormalEVM.IR.Auto.Batch.TokenPeer",
           "FormalEVM.IR.Auto.Batch.CompareReplay", "FormalEVM.IR.Auto.Batch.ServiceTrace")
OPTIONS = """namespace FormalEVM.Request
open IR.Auto.Batch
set_option maxRecDepth 160000
set_option maxHeartbeats 80000000
"""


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


def request(files, pairs, replay, baseline=None):
    imports = "".join(f"import {module}\n" for module in MODULES)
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
    expected = imports + OPTIONS + literals(files) + peers + f"""
def init0 := boot
def image0 := body
def registry : Registry.Config := ⟨{roles}⟩
{replay.definition()}
{declarations}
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

def Required : Prop :=
  Market.Delivery shares base actions boot body ∧
  TokenPeer.Installed init1 image1 ∧
  TokenPeer.Effects (TokenPeer.entries.map TokenPeer.interface) image1 ∧
  Registry.Certified registry init2 image2 ∧
  installed trace ∧
  ServiceTrace.firstDivergence images DSL.Exchange.Full.program layout initial trace = none{extra}

#eval IO.println ("ABI " ++ DSL.Exchange.Full.program.abiJson.compress)
end FormalEVM.Request
"""
    binding = "import Expected\n" + OPTIONS + f"""
theorem delivered : Required := by
  have h₁ : init1 = Token.init := by native_decide
  have h₂ : image1 = Token.code := by native_decide
  refine ⟨Market.delivery, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h₁, h₂]
    exact TokenPeer.installed
  · rw [h₂]
    exact TokenPeer.effects (by decide +kernel)
  · exact Registry.certify (by decide +kernel) (by native_decide) (by native_decide)
  · unfold installed
    native_decide
  · {proof}
#print axioms delivered
end FormalEVM.Request
"""
    return expected, binding


def run(source, package, directory, out, *, compare=False):
    return certify(load(source, package), directory, out, compare=compare)


def certify(files, directory, out, *, compare=False):
    """Check the same in-memory source, ABI and images as the package verifier."""
    auto_trust.check_output(out, "native")
    pairs = read_images(files, directory)
    replay = Replay(directory, ROLES, "Market", pairs)
    baseline = None
    if compare:
        declarations, comparison = original_data(directory, pairs, replay)
        baseline = declarations, render_comparison(comparison)
    expected, binding = request(files, pairs, replay, baseline)
    verify.WORK.mkdir(exist_ok=True)
    lake_build.build(*MODULES)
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
    summary = dict(column="Market", transactions=len(replay.steps), nested=replay.nested,
                   gasUsed=replay.gas, addresses=replay.addresses,
                   serviceModel="DSL.Exchange.Full.program")
    if baseline:
        print("Verified observable prefix against historical V1 (count, Market gas, V1 gas)", baseline[1])
        summary["comparison"] = comparison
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
