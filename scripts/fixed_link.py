"""Join independent Fixed deployment certificates at verified getter calls."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_trust
from fixed_upgrade import scope
import fixed_views as views

VERSIONS = ("Client", "Provider")
MODULES = ("IR.Auto.Batch.GetterValues", "IR.Auto.InferRemote")


def assemble(items, trust):
    imports, parts, proofs, specs, names, abi = scope(items, VERSIONS, MODULES)
    (_, _, boot, code, mode), (_, _, pboot, pcode, pmode) = specs
    if mode != "TotalWithPeers" or pmode != "Total":
        raise ValueError("link requires a client with readWord and a local Fixed provider")
    if json.loads(items[0][2]["assumptions.json"]).get("calls"):
        raise ValueError("getter linking does not discharge mutable external calls")
    client, peer = ("_root_." + n for n in names)
    inputs = f"""
namespace FormalEVM.Request
open IR.Auto IR.Auto.Batch IR.Auto.FrameProof DSL.Fixed
set_option maxRecDepth 64000
def targets (s : {client}.State) := infer_targets {client}.methods using Client.slots at s
def requests := infer_interfaces {client}.methods using Client.slots
def publicFields := infer_reads ({peer}.methods.filter fun d => d.header.view) using Provider.slots
def Delivery : Prop :=
  ∃ pc ic rc gc pp ip rp gp,
    Timed.Certified {boot} {code} pc {client}.init Client.slots ic rc
      Client.events {client}.methods gc (Views.ready Client.slots ic) ∧
    (∀ a, ic a → Client.condition a) ∧
    Timed.Certified {pboot} {pcode} pp {peer}.init Provider.slots ip rp
      Provider.events {peer}.methods gp (Views.ready Provider.slots ip) ∧
    (∀ a, ip a → Provider.condition a) ∧
    Timed.Total {pboot} {pcode} pp {peer}.init Provider.slots ip rp
      {peer}.methods gp (Views.ready Provider.slots ip) ∧
    FixedPeers targets {client}.methods ∧ Interfaces requests {client}.methods ∧
    Surface.Projection publicFields Provider.slots ∧
    (∀ a s, Views.ready Provider.slots ip a s → Surface.Represents publicFields a s) ∧
    Batch.Local.GetterValues requests {pcode} publicFields {peer}.methods ∧
    Remote.Local.Serves requests {pcode} ∧
    Timed.TotalWithCatalog {boot} {code} pc {client}.init Client.slots ic rc
      {client}.methods gc (Views.ready Client.slots ic) targets [{pcode}]
#eval IO.println ("ABI " ++ (Lean.toJson [Client.abi.json, Provider.abi.json]).compress)
end FormalEVM.Request
"""
    closed = auto_trust.Tactics(trust).closed
    glue = f"""
namespace FormalEVM.FixedLink
open EVM IR.Auto IR.Auto.Batch IR.Auto.FrameProof DSL.Fixed Request
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000

theorem uses : FixedPeers targets {client}.methods ∧ Interfaces requests {client}.methods := by
  verify_interfaces {client}.methods with targets and requests [readWord] [readWord]

open Provider in
theorem serves : Remote.Local.Serves requests Provider.code :=
  Batch.Local.serveGetters (layout := fields) (reads := readIds) (tags := tags) (ts := paths)
    entries destinations (by verify_read_paths) (by replay_reads) wired rfl (by {closed})

open Provider in
theorem values : Batch.Local.GetterValues requests Provider.code publicFields {peer}.methods :=
  Batch.Local.getterValues (ds := {peer}.methods) (reads := readIds) queries (by {closed})

theorem verified : Delivery := by
  have bound : Surface.Projection publicFields Provider.slots := by verify_projection publicFields
  have represents : ∀ a s, Views.ready Provider.slots Provider.Safe a s →
      Surface.Represents publicFields a s := by
    intro a s h
    exact (bound.represents_iff h.1 h.2.1 (by
      simp [Provider.slots, modulus])).mpr h.2.2.1
  refine ⟨_, _, _, _, _, _, _, _, Client.certified, fun _ h => h.2, Provider.certified,
    fun _ h => h.2, Provider.total, uses.1, uses.2, bound, represents, values, serves, ?_⟩
  apply Client.certified.totalWithCatalog uses.1 uses.2
  intro candidate mem
  rcases List.mem_singleton.mp mem with rfl
  exact serves
end FormalEVM.FixedLink
"""
    binding = """
namespace FormalEVM.Request
set_option maxRecDepth 64000
theorem delivered : Delivery := FixedLink.verified
#print axioms delivered
end FormalEVM.Request
"""
    return json.dumps(abi), "\n".join([*imports, *parts, inputs]), "\n".join([*proofs, glue]), binding


def _replay_link(items, trust):
    abi, expected, proof, binding = assemble(items, trust)
    with TemporaryDirectory() as folder:
        files = {"Certificate.lean": "import Expected\n" + proof, "abi.json": abi}
        report = auto_trust.check(files, Path(folder), expected,
                                  "import Expected\nimport Certificate\n" + binding,
                                  trust, (*VERSIONS, "FixedLink"))
    return expected + proof + binding, report


def certify(items, trust, out):
    auto_trust.publish(out, *_replay_link(items, trust))


def link(client, package, peer, peer_package, out=None, *, trust=None):
    join(((client, package), (peer, peer_package)), trust, out, MODULES, _replay_link)
    print("Linked both Fixed images and proved successful getter values for represented provider states. Constructor-selected addresses must contain the verified "
          "provider runtime after deployment and must not be precompiles.")


def join(inputs, trust, out, modules, replay, *, before_publish=None):
    auto_trust.check_output(out, trust)
    for path, directory in inputs:
        views.validate("verify", path, directory, trust)
    # Pin each source once. Only regenerated, byte-matched files enter the
    # replays. The standalone and namespaced obligations remain independent.
    programs = [path.read_text() for path, _ in inputs]
    views.build_modules(*views.MIXED, *modules, *(m for program in programs for m in views.address_modules(program)))
    with ThreadPoolExecutor(max_workers=views.workers()) as pool:
        packages = [pool.submit(views.generate_package, "verify", path, directory, trust,
                                program, mixed_built=True)
                    for (path, directory), program in zip(inputs, programs, strict=True)]
        items = [(program, path.stem, future.result())
                 for (path, _), program, future in zip(inputs, programs, packages, strict=True)]
        linked = pool.submit(replay, items, trust)
        checks = [pool.submit(views.replay, files, trust) for _, _, files in items]
        reports = [task.result() for task in checks]
        proof, report = linked.result()
    # Never publish a joint certificate if any original receipt fails, or
    # package bytes (including the trust report) changed during verification.
    for (path, directory), (_, _, files), audit in zip(inputs, items, reports, strict=True):
        views.finish("verify", path, directory, trust, files, audit)
    if before_publish:
        before_publish()
    auto_trust.publish(out, proof, report)
