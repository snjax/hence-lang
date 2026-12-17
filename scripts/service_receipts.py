"""Closed Lean inputs for a recompiled service and its recorded network."""
from dataclasses import dataclass

import verify
from verify_market import images, literal
from verify_three_pool import peer_image
from value_replay import Replay, comparison_report, render_comparison

ROOT = verify.ROOT
ROLES = dict(tokenA=1, tokenB=1, poolA=0, poolB=0, registry=2)

MODULES = ("FormalEVM.Registry.Certified", "FormalEVM.IR.Auto.Batch.TokenPeer",
           "FormalEVM.IR.Auto.Batch.CompareReplay", "FormalEVM.IR.Auto.Batch.ServiceTrace")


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
                   serviceModel=model)
    baseline = None
    if compare:
        declarations, comparison = original_data(directory, pairs, replay)
        baseline = declarations, render_comparison(comparison)
        summary["comparison"] = comparison
    return pairs, replay, baseline, summary


def batch(files, directory, *, compare=False):
    """Bind the replay to the three user-supplied DSL sources, not Candidate.raw."""
    model = "DSL.Service.parse actions (DSL.Exchange.Full.dependencies shares base)"
    pairs, replay, baseline, summary = prepare(files, directory, compare, model)
    values, extra, proof = inputs(pairs, replay, baseline)
    expected = f"""
open IR.Auto.Batch
{values}
def checkedService : Bool :=
  match DSL.Service.parse actions (DSL.Exchange.Full.dependencies shares base) with
  | .error _ => false
  | .ok p => (ServiceTrace.firstDivergence images p layout initial trace).isNone

def Receipts : Prop :=
  TokenPeer.Installed init1 image1 ∧
  TokenPeer.Effects (TokenPeer.entries.map TokenPeer.interface) image1 ∧
  Registry.Certified registry init2 image2 ∧
  installed trace ∧
  checkedService = true{extra}
"""
    certify = f"""
namespace FormalEVM.Candidate
open Request IR.Auto.Batch
set_option maxRecDepth 160000
set_option maxHeartbeats 80000000
theorem receiptsAccepted : Request.Receipts := by
  have h₁ : init1 = Token.init := by native_decide
  have h₂ : image1 = Token.code := by native_decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h₁, h₂]
    exact TokenPeer.installed
  · rw [h₂]
    exact TokenPeer.effects (by decide +kernel)
  · exact Registry.certify (by decide +kernel) (by native_decide) (by native_decide)
  · unfold installed
    native_decide
  · {proof}
end FormalEVM.Candidate
"""
    return Batch(expected, certify, summary)
