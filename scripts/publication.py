"""Check CEI packages separately from the stricter non-callback history profile."""
import json
import re

import fixed_views as v
from backend import fixed_cei, generate


MODULES = (*v.MIXED, "IR.Auto.Remote.Publication", "World.WriteSet")


def catalog(path):
    if path is None:
        return {}, {}

    def unique(items):
        result = dict(items)
        if len(result) != len(items):
            raise ValueError("duplicate keys in --closed-peers")
        return result

    data = json.loads(path.read_text(), object_pairs_hook=unique)
    if (not isinstance(data, dict) or data.keys() != {"targets", "code"}
            or any(not isinstance(v, dict) or not v for v in data.values())):
        raise ValueError("expected nonempty targets and code objects")
    for k in (*data["targets"], *data["code"]):
        if not re.fullmatch(r"0|[1-9][0-9]*", k) or int(k) >= 2**256:
            raise ValueError("expected canonical decimal keys")
    peers = {}
    for k, v in data["code"].items():
        if (not 10 < int(k) < 2**160 or not isinstance(v, str)
                or not re.fullmatch(r"(?:[a-fA-F0-9]{2})+", v)):
            raise ValueError("bad non-precompile address or peer runtime")
        peers[int(k)] = bytes.fromhex(v)
    if any(type(v) is not int or v not in peers for v in data["targets"].values()):
        raise ValueError("every target must have a pinned address and runtime")
    return {int(k): v for k, v in data["targets"].items()}, peers


def obligations(source, ns, boot, code, peers, writes):
    imports = "".join(f"import FormalEVM.{name}\n" for name in MODULES)
    declarations, images = v.image_literals(boot, code, False)
    dsl = "_root_." + ns
    rows = ", ".join(f"(⟨{k}, by decide⟩, {list(v)})" for k, v in sorted(peers.items()))
    protection = ("""World.Execution.Coverage.Direct.graph pinnedRuntime peers = true ∧
    (∀ (j : World.Execution.State) (f : World.Frame) k g, j.ledger.code f.codeAt = pinnedRuntime →
      World.Execution.Coverage.Direct.Installed peers j → f.owner ∉ peers.map Prod.fst →
      ¬World.Execution.Coverage.Reenters j f k g)""" if peers else
        f"""(∀ d ∈ pick {dsl}.methods sendIds, Remote.Publication.Coherent fields slots condition d)""")
    expected = imports + source + f"""
def FormalEVM.FixedRequest.peers : FormalEVM.IR.Auto.FrameProof.Remote.Publication.Peers := [{rows}]
namespace FormalEVM.Request
open EVM IR DSL.Fixed IR.Auto IR.Auto.Batch IR.Auto.FrameProof FixedRequest
set_option maxRecDepth 64000
{declarations}def Delivery : Prop :=
  ∃ p inv router rows fields readIds sendIds,
    {protection} ∧
    World.Execution.Coverage.accepts pinnedRuntime = true ∧
    World.Execution.Coverage.scan (fun op => op != 0x5c && op != 0x5d) 0 pinnedRuntime = true ∧
    World.Execution.WriteSet.Confined pinnedRuntime {writes} ∧
    Timed.Verified {images} p {dsl}.init slots inv ∧
    p.allowSuffix = false ∧
    FixedEntry.Checked pinnedRuntime router ({dsl}.methods.map Endpoint.header) rows false ∧
    FixedEntry.TailIndependent pinnedRuntime ({dsl}.methods.map Endpoint.header) ∧
    (readIds ++ sendIds).Perm (List.range {dsl}.methods.length) ∧
    Surface.Views pinnedRuntime router fields (pick {dsl}.methods readIds) false ∧
    Surface.Projection fields slots ∧
    inv = (fun a => Surface.Narrow fields a ∧ condition a) ∧
    DSL.Fixed.Stable inv {dsl}.methods ∧
    DSL.Fixed.Stable (FrameProof.Words slots) {dsl}.methods ∧
    (pick {dsl}.methods sendIds).length = sendIds.length ∧
    ∀ d ∈ pick {dsl}.methods sendIds, Remote.Publication.Linked peers pinnedRuntime router
      (Eventful.Ready (fun a => Words slots a ∧ inv a) slots) slots d
#eval IO.println ("ABI " ++ abi.json.compress)
end FormalEVM.Request
"""
    binding = """import Expected
import Certificate
namespace FormalEVM.Request
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
theorem delivered : Delivery :=
  ⟨_, _, _, _, _, _, _, PROTECTION,
    FixedRequest.supported, FixedRequest.unlocked, FixedRequest.confined, FixedRequest.deployed, rfl, FixedRequest.entries, FixedRequest.tails,
    FixedRequest.partition, FixedRequest.queries, FixedRequest.layoutProjection, rfl,
    FixedRequest.preserved, FixedRequest.bounded, FixedRequest.calls⟩
#print axioms delivered
end FormalEVM.Request
"""
    checked = ("""FixedRequest.graphChecked, fun _ _ _ _ =>
      World.Execution.Coverage.Direct.graph.sound FixedRequest.graphChecked""" if peers else
        """fun d h => IR.Auto.FrameProof.Remote.Publication.coherent FixedRequest.layoutProjection
      (FixedRequest.preserved d (IR.Auto.FrameProof.pick_subset _ h))
      (FixedRequest.bounded d (IR.Auto.FrameProof.pick_subset _ h))""")
    return expected, binding.replace("PROTECTION", checked)


def attach(files, goal, term):
    """Add an independent obligation to the audited root of a freshly generated package."""
    if (files["Request.lean"].count("theorem delivered : Delivery :=") != 1 or
            files["Request.lean"].count("#print axioms delivered") != 1):
        raise ValueError(f"cannot attach {goal} to the client theorem")
    files["Request.lean"] = files["Request.lean"].replace(
        "theorem delivered : Delivery :=", "theorem baseDelivered : Delivery :=").replace(
        "#print axioms delivered", f"""theorem delivered : Delivery ∧ {goal} :=
  ⟨baseDelivered, {term}⟩
#print axioms delivered""")


def prefix_certificate(files, ns, writes, getters, methods, trust, *, guarded):
    """Check the whole image, then bind the unchanged projections to the DSL.
    Never use exported proof text as input. Both profiles call this on freshly
    generated files. The stronger goal is a conjunct of the audited delivery.
    """
    code = bytes.fromhex(files["runtime.hex"])
    check = "native_decide" if trust else "decide +kernel"
    ids = [list(methods).index(r.name) for r in getters.rows]
    stable = [i for i, r in enumerate(getters.rows)
              if not any(r.slot <= k < r.slot + (r.count or 1) for k in writes)]
    names = [getters.rows[i].name for i in stable]
    methods_expr = f"(pick _root_.{ns}.methods {ids})"
    if guarded:
        files["Expected.lean"] = "import FormalEVM.IR.Auto.Remote.Publication\n" + files["Expected.lean"]
    files["Expected.lean"] += f"""
namespace FormalEVM.Request
open IR.Auto IR.Auto.FrameProof FixedRequest
def PrefixDelivery : Prop :=
  World.Execution.WriteSet.PrefixConfined pinnedRuntime {writes} ∧
  ∃ layout router,
    Surface.Views pinnedRuntime router layout {methods_expr} {str(guarded).lower()} ∧
    layout.map Surface.FieldRead.endpoint = {methods_expr} ∧
    Surface.Projection layout slots ∧
    (pick layout {stable}).map Surface.FieldRead.name = {json.dumps(names)} ∧
    Surface.StableReads pinnedRuntime (pick layout {stable})
end FormalEVM.Request
"""
    projection = ("theorem layoutProjection : Surface.Projection fields slots := by verify_projection fields"
                  if guarded else "")
    files["Certificate.lean"] += f"""
namespace FormalEVM.FixedRequest
open IR.Auto IR.Auto.FrameProof
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
{projection}
theorem prefixFrame : World.Execution.WriteSet.PrefixConfined code {writes} :=
  World.Execution.WriteSet.prefixSound
    (plan := ⟨{writes}, {generate.jumpdests(code)}, {len(code)*2}⟩) (by {check})
theorem stableFields : Surface.StableReads code (pick fields {stable}) :=
  Surface.stableReads prefixFrame (by {check})
end FormalEVM.FixedRequest
"""
    attach(files, "PrefixDelivery", """FixedRequest.prefixFrame, _, _, FixedRequest.queries, rfl,
   FixedRequest.layoutProjection, rfl, FixedRequest.stableFields""")
    report = json.loads(files["assumptions.json"])
    report.update(writableSlots=writes, stableLocalReads=names, guardedEntry=guarded)
    files["assumptions.json"] = json.dumps(report, indent=2, sort_keys=True)+"\n"


def local_pair(action, path, directory, trust, files):
    files["Expected.lean"] = "import FormalEVM.World.Reentry\n" + files["Expected.lean"] + """
namespace FormalEVM.Request
open World.Execution.Coverage
def LocalDelivery : Prop :=
  localOnly pinnedRuntime = true ∧
  scan (fun op => op != 0x5c) 0 pinnedRuntime = true ∧
  Direct.clearOnly pinnedRuntime = true ∧
  (∀ (j : World.Execution.State) (f : World.Frame) k g, j.ledger.code f.codeAt = pinnedRuntime →
    ¬Reenters j f k g)
end FormalEVM.Request
"""
    check = "native_decide" if trust else "decide +kernel"
    files["Certificate.lean"] += f"""
namespace FormalEVM.FixedRequest
open World.Execution.Coverage
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
theorem localEntry : FormalEVM.Request.LocalDelivery := by
  refine ⟨by {check}, by {check}, by {check}, ?_⟩
  exact fun _ _ _ _ h => Direct.graph.sound (table := []) (client := code) (by {check})
    h (by simp [Direct.Installed]) (by simp)
end FormalEVM.FixedRequest
"""
    attach(files, "LocalDelivery", "FixedRequest.localEntry")
    report = json.loads(files["assumptions.json"])
    report.update(guardedEntry=False, transient="zero-writes-only", noReentry=True)
    files["assumptions.json"] = json.dumps(report, indent=2, sort_keys=True)+"\n"
    return checked_package(action, path, directory, trust, files)


def checked_package(action, path, directory, trust, files):
    if action == "verify":
        for name, data in files.items():
            if (directory / name).read_bytes() != data.encode():
                raise ValueError(f"{name} differs from local compilation")
    result = v.finish(action, path, directory, trust, files, v.replay(files, trust))
    info = json.loads(files["assumptions.json"])
    if names := info.get("stableLocalReads"):
        mode = " (guarded)" if info["guardedEntry"] else ""
        print(f"Prefix-stable local getters{mode}: " + ", ".join(names))
    return result


def run(action, path, directory, trust, closed_peers=None):
    v.validate(action, path, directory, trust)
    targets, peers = catalog(closed_peers)
    program = path.read_text()
    if v.shared_modules(program) or v.address_modules(program):
        if peers:
            raise ValueError("this contract cannot use a closed publication certificate")
        if v.pair_layout(program) and not v.shared_modules(program):
            v.build_modules(*MODULES, "IR.Auto.Batch.PairHistory", *v.address_modules(program))
            source = v.prelude(path)
            proposal = v.Proposal(path.stem, source, v.propose(source, path.stem))
            _, _, updates, _, _, remotes, sends, _ = proposal.result
            if not remotes and not sends and not any(
                    v.fixed_updates.needs_sequence(r) for r in updates.rows.values()):
                print("Local pair storage. Direct entry, no external calls, no transient reads.", flush=True)
                if action == "explain":
                    return
                files = v.generate_package("build", path, directory, trust, program,
                                           mixed_built=True, proposal=proposal, optimize=True)
                return local_pair(action, path, directory, trust, files)
        print("No publication candidate for this method set. Using Fixed.")
        return v.run(action, path, directory, trust)
    v.build_modules(*MODULES)
    source = v.prelude(path)
    proposal = v.Proposal(path.stem, source, v.propose(source, path.stem))
    plan, getters, updates, methods, abi, remotes, sends, calls = proposal.result
    if not fixed_cei.eligible(updates, getters, remotes, sends, targets):
        if peers:
            raise ValueError("this contract cannot use a closed publication certificate")
        print("No publication candidate for this method set. Using Fixed.")
        # A guarded scalar package can still certify stable observations.
        # Derive candidate keys from the DSL. Lean checks all SSTORE paths.
        if (action != "explain" and (remotes or sends) and not updates.rows
                and not any(row.get("effect") for row in sends)):
            writes = sorted({k for row in sends for k, _ in row["writes"]} |
                            {row["output"] for row in remotes if row["output"] is not None})
            files = v.generate_package("build", path, directory, trust, program,
                                       proposal=proposal, mixed_built=True)
            prefix_certificate(files, path.stem, writes, getters, methods, trust, guarded=True)
            return checked_package(action, path, directory, trust, files)
        return v.run(action, path, directory, trust)
    out = fixed_cei.compile_runtime(updates, getters, methods, remotes, sends, plan, targets=targets)
    print("Ordered strict CALLs with pinned peers. Closed graph required." if peers else
          "Publication before one strict CALL, local views open. ABI-only peer.", flush=True)
    if action == "explain":
        for call in calls:
            print(f"  {call['name']} → {call['signature']}")
        return
    boot, proof = v.certificate(path.stem, dict(plan, allow_suffix=False), out, trust,
                                methods, remotes, sends, published=True)
    writes = sorted({k for row in sends for k, _ in row["writes"]})
    expected, binding = obligations(source, path.stem, boot, out.code, peers, writes)
    check = "native_decide" if trust else "decide +kernel"
    proof += f"""
namespace FormalEVM.FixedRequest
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
theorem supported : World.Execution.Coverage.accepts code = true := by {check}
theorem unlocked : World.Execution.Coverage.scan
    (fun op => op != 0x5c && op != 0x5d) 0 code = true := by {check}
theorem confined : World.Execution.WriteSet.Confined code {writes} :=
  World.Execution.WriteSet.sound (plan := ⟨{writes}, {generate.jumpdests(out.code)}, {len(out.code)*2}⟩)
    (by {check})
end FormalEVM.FixedRequest
"""
    if peers:
        proof += f"""
theorem FormalEVM.FixedRequest.graphChecked :
    FormalEVM.World.Execution.Coverage.Direct.graph FormalEVM.FixedRequest.code
      FormalEVM.FixedRequest.peers = true := by {check}
"""
    assumptions = {"profile": "publication", "peer": "abi-only", "calls": calls, "writableSlots": writes,
                   "acknowledgement": "true-only", "history": "local linearization before CALL"}
    if peers:
        assumptions.update(peer="closed", targets=targets,
                           code={k: v.hex() for k, v in peers.items()},
                           history="all listed peers installed and distinct from the owner")
    files = {"creation.hex": boot.hex()+"\n", "runtime.hex": out.code.hex()+"\n",
             "abi.json": json.dumps(abi, indent=2)+"\n", "Certificate.lean": proof,
             "Expected.lean": expected, "Request.lean": binding,
             "assumptions.json": json.dumps(assumptions, indent=2, sort_keys=True)+"\n"}
    prefix_certificate(files, path.stem, writes, getters, methods, trust, guarded=False)
    return checked_package(action, path, directory, trust, files)
