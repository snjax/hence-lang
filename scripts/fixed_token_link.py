"""Pin a Fixed client's requests to the certified standard token's exact bytes."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_trust
import fixed_funding as fuel
from fixed_upgrade import scope, scoped_abi
import fixed_views as views

MODULES = ("IR.Auto.Remote.Scanned", "IR.Auto.Batch.TokenValues", "IR.Auto.InferRemote",
           "IR.Auto.InferSends", "DSL.Fixed.Read")
DEFAULT = views.fixed.ROOT / "backend"


def literal(path):
    data = path.read_text().strip().removeprefix("0x")
    if not data or len(data) > 2*49152:
        raise ValueError("empty or oversized peer code")
    return list(bytes.fromhex(data))


def interleaved(files):
    calls = json.loads(files.get("assumptions.json", "{}")).get("calls", [])
    return any(call.get("reads") for call in calls)


def require_acknowledgements(files):
    if interleaved(files):
        raise ValueError("interleaved reads and transfers require link-roles --token FIELD "
                         "for each token address field after build")


def assemble(item, init, runtime, trust, table=None):
    imports, parts, proofs, specs, names, abi = scope([item], ["Client"], MODULES + (fuel.MODULES if table else ()))
    (_, _, boot, code, mode), = specs
    if mode != "TotalWithPeers":
        raise ValueError("token link requires a Fixed client with external requests")
    client = "_root_." + names[0]
    inputs, glue, binding = obligation(client, boot, code, init, runtime, trust, source=item[0], table=table,
                                       grouped=fuel.grouped_reads(item[2]), address=bool(views.address_modules(item[0])))
    return json.dumps(abi[0]), "\n".join([*imports, *parts, inputs]), "\n".join([*proofs, glue]), binding


def interfaces(client, scope, address=False):
    prefix, layout = views.inference_layout(scope, address)
    return f"""(infer_interfaces {client}.methods using {prefix}) ++
  (infer_call_interfaces {client}.methods using {layout})"""


def token_effects(scope, effects, address, indent):
    # Preserve existing scalar certificates. For an address book the physical
    # slots omit all indices ≥ 2^160. Predicted requests ignore those indices.
    if address:
        return f"apply {scope}.certified.inferredTokenEffects {effects}"
    return (f"apply {scope}.certified.allTokenEffects {effects}\n"
            f"{indent}· intro a b; cases a; cases b; simp [{scope}.slots]")


def obligation(client, boot, code, init, runtime, trust, *, source, scope="Client", delivery="Delivery",
               table=None, grouped=False, address=False):
    prefix, layout = views.inference_layout(scope, address)
    closed = auto_trust.Tactics(trust).closed
    defs, claim, goals, extra = fuel.statements(client, scope, table, closed, grouped=grouped, address=address)
    claim = claim.format(code=code)
    inputs = f"""
namespace FormalEVM.Request
open EVM IR.Auto IR.Auto.Batch IR.Auto.FrameProof DSL.Fixed
set_option maxRecDepth 64000
def targets (s : {client}.State) :=
  (infer_targets {client}.methods using {prefix} at s) ++
  (infer_call_targets {client}.methods using {layout} at s)
def requests :=
  {interfaces(client, scope, address)}
def initToken : Bytes := {init}
def peer : Bytes := {runtime}
{defs}def {delivery} : Prop :=
  ∃ p inv router groups,
    Timed.Certified {boot} {code} p {client}.init {scope}.slots inv router
      {scope}.events {client}.methods groups (Views.ready {scope}.slots inv) ∧
    (∀ a, inv a → {scope}.condition a) ∧
    FixedPeers targets {client}.methods ∧ Interfaces requests {client}.methods ∧
    TokenPeer.Installed initToken peer ∧ Token.Implements peer ∧
    TokenPeer.Effects requests peer ∧ Remote.Local.Serves requests peer ∧
    Timed.BoundTokenEffects {code} router {client}.methods groups {scope}.slots
      (Views.ready {scope}.slots inv) requests targets ∧
    Timed.BoundTokenValues {code} router {client}.methods groups {scope}.slots
      (Views.ready {scope}.slots inv) requests targets ∧
{claim}    Timed.TotalWithCatalog {boot} {code} p {client}.init {scope}.slots inv router
      {client}.methods groups (Views.ready {scope}.slots inv) targets [peer]
#eval IO.println ("ABI " ++ {scoped_abi(source, client, scope)}.compress)
end FormalEVM.Request
"""
    glue = f"""
namespace FormalEVM.TokenLink
open EVM IR.Auto IR.Auto.Batch IR.Auto.FrameProof DSL.Fixed Request
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000

theorem uses : FixedPeers targets {client}.methods ∧ Interfaces requests {client}.methods := by
  verify_interfaces {client}.methods with targets and requests
    [List.nil_append, List.cons_append, readWord, transfer, transferFrom, send, unchanged]
    [List.nil_append, List.cons_append, readWord, transfer, transferFrom, send, unchanged]

theorem serves : Remote.Local.Serves requests peer :=
  Remote.Local.servesAll (Remote.TotalImage.scanned (by {closed}))

theorem effects : TokenPeer.Effects requests peer :=
  TokenPeer.effects (hs := requests) (by {closed})

theorem verified : {delivery} := by
  refine ⟨_, _, _, _, {scope}.certified, fun _ h => h.2, uses.1, uses.2,
    TokenPeer.installed, Token.certified, effects, serves, ?_,
    {scope}.certified.tokenValues effects uses, {goals}?_⟩
  · refine Timed.AllTokenEffects.bound ?_ uses.1 uses.2
    {token_effects(scope, "effects", address, "    ")}
    · verify_token_actions {client}.methods{extra}
  apply {scope}.certified.totalWithCatalog uses.1 uses.2
  intro code mem
  rcases List.mem_singleton.mp mem with rfl
  exact serves
end FormalEVM.TokenLink
"""
    binding = f"""
namespace FormalEVM.Request
set_option maxRecDepth 64000
theorem delivered : {delivery} := TokenLink.verified
#print axioms delivered
end FormalEVM.Request
"""
    return inputs, glue, binding


def replay(item, init, runtime, trust, table=None):
    abi, expected, proof, binding = assemble(item, init, runtime, trust, table)
    with TemporaryDirectory() as folder:
        files = {"Certificate.lean": "import Expected\n" + proof, "abi.json": abi}
        report = auto_trust.check(files, Path(folder), expected,
                                  "import Expected\nimport Certificate\n" + binding,
                                  trust, ("Client", "TokenLink"))
    return expected + proof + binding, report


def link(client, package, out=None, *, trust=None, creation=None, runtime=None, funded=False):
    auto_trust.check_output(out, trust)
    views.validate("verify", client, package, trust)
    init = literal(creation or DEFAULT / "token.creation.hex")
    code = literal(runtime or DEFAULT / "token.runtime.hex")
    program = client.read_text()
    views.build_modules(*views.MIXED, *MODULES, *(fuel.MODULES if funded else ()), *views.address_modules(program))
    files = views.generate_package("verify", client, package, trust, program, mixed_built=True)
    require_acknowledgements(files)
    joint_files = fuel.named_package(client, package, trust, program, files) if funded else files
    table = fuel.proposal(program, client.stem, joint_files) if funded else None
    with ThreadPoolExecutor(max_workers=views.workers()) as pool:
        joint = pool.submit(replay, (program, client.stem, joint_files), init, code, trust, table)
        report = views.replay(files, trust)
        proof, audit = joint.result()
    views.finish("verify", client, package, trust, files, report)
    auto_trust.publish(out, proof, audit)
    announce()
    fuel.announce(table)


def announce():
    print("Linked the client to the certified ERC20 creation and runtime bytes. "
          "Targets must be outside precompiles with the pinned code. "
          "On successful calls, reads from methods without mutable requests use the initial "
          "token state for the queried keys (Calls.Ready). Ordered payments additionally "
          "require separated storage keys (Calls.Separated).")
