"""Check CEI packages separately from the stricter non-callback history profile."""
import json
import re

import fixed_views as v
from backend import fixed_cei, generate


MODULES = (*v.MIXED, "IR.Auto.Remote.Publication", "IR.Auto.Remote.Window", "World.WriteSet", "World.NetworkFrame")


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


def obligations(source, ns, boot, code, peers, writes, *, selective=False):
    imports = "".join(f"import Hence.{name}\n" for name in MODULES)
    declarations, images = v.image_literals(boot, code, False)
    dsl = "_root_." + ns
    rows = ", ".join(f"(⟨{k}, by decide⟩, {list(v)})" for k, v in sorted(peers.items()))
    protection = ("""World.Execution.Coverage.Direct.graph pinnedRuntime peers = true ∧
    (∀ (j : World.Execution.State) (f : World.Frame) k g, j.ledger.code f.codeAt = pinnedRuntime →
      World.Execution.Coverage.Direct.Installed peers j → f.owner ∉ peers.map Prod.fst →
      ¬World.Execution.Coverage.Reenters j f k g)""" if peers else
        f"""(∀ d ∈ pick {dsl}.methods sendIds, Remote.Publication.Coherent fields slots condition d)""")
    scan = "World.Execution.Coverage.scan (fun op => op != 0x5c && op != 0x5d) 0 pinnedRuntime = true"
    groups = "readIds ++ sendIds"
    ids = "readIds sendIds"
    links = f"""(pick {dsl}.methods sendIds).length = sendIds.length ∧
    ∀ d ∈ pick {dsl}.methods sendIds, Remote.Publication.Linked peers pinnedRuntime router
      (Eventful.Ready (fun a => Words slots a ∧ inv a) slots) slots d"""
    if selective:
        ids = "readIds remoteIds sendIds"
        groups = "readIds ++ remoteIds ++ sendIds"
        protection = f"""Remote.Window.Policy pinnedRuntime (Remote.Window.exposed fields {writes}) ∧
    fields.map Surface.FieldRead.endpoint = pick {dsl}.methods readIds ∧
    World.Execution.Gate.Screened pinnedRuntime"""
        scan = f"Surface.StableReads pinnedRuntime (Remote.Window.exposed fields {writes})"
        links = " ∧\n    ".join(
            f"""((pick {dsl}.methods {group}).length = {group}.length ∧
    ∀ d ∈ pick {dsl}.methods {group}, Remote.Window.{link} pinnedRuntime
      (Eventful.Ready (fun a => Words slots a ∧ inv a) slots) slots d ∧
    Remote.Window.CheckedCalls pinnedRuntime
      (Eventful.Ready (fun a => Words slots a ∧ inv a) slots) d)"""
            for group, link in (("remoteIds", "Linked"), ("sendIds", "SendLinked")))
    expected = imports + source + f"""
def Hence.FixedRequest.peers : Hence.IR.Auto.FrameProof.Remote.Publication.Peers := [{rows}]
namespace Hence.Request
open EVM IR DSL.Fixed IR.Auto IR.Auto.Batch IR.Auto.FrameProof FixedRequest
set_option maxRecDepth 64000
{declarations}def Delivery : Prop :=
  ∃ p inv router rows fields {ids},
    {protection} ∧
    World.Execution.Coverage.accepts pinnedRuntime = true ∧
    {scan} ∧
    World.Execution.WriteSet.Confined pinnedRuntime {writes} ∧
    Timed.Verified {images} p {dsl}.init slots inv ∧
    p.allowSuffix = false ∧
    FixedEntry.Checked pinnedRuntime router ({dsl}.methods.map Endpoint.header) rows false ∧
    FixedEntry.TailIndependent pinnedRuntime ({dsl}.methods.map Endpoint.header) ∧
    ({groups}).Perm (List.range {dsl}.methods.length) ∧
    Surface.Views pinnedRuntime router fields (pick {dsl}.methods readIds) false ∧
    Surface.Projection fields slots ∧
    inv = (fun a => Surface.Narrow fields a ∧ condition a) ∧
    DSL.Fixed.Stable inv {dsl}.methods ∧
    DSL.Fixed.Stable (FrameProof.Words slots) {dsl}.methods ∧
    {links}
#eval IO.println ("ABI " ++ abi.json.compress)
end Hence.Request
"""
    binding = """import Expected
import Certificate
namespace Hence.Request
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
theorem delivered : Delivery :=
  ⟨_, _, _, _, _, _, _, PROTECTION,
    FixedRequest.supported, FixedRequest.unlocked, FixedRequest.confined, FixedRequest.deployed, rfl, FixedRequest.entries, FixedRequest.tails,
    FixedRequest.partition, FixedRequest.queries, FixedRequest.layoutProjection, rfl,
    FixedRequest.preserved, FixedRequest.bounded, FixedRequest.calls⟩
#print axioms delivered
end Hence.Request
"""
    checked = ("""FixedRequest.graphChecked, fun _ _ _ _ =>
      World.Execution.Coverage.Direct.graph.sound FixedRequest.graphChecked""" if peers else
        """fun d h => IR.Auto.FrameProof.Remote.Publication.coherent FixedRequest.layoutProjection
      (FixedRequest.preserved d (IR.Auto.FrameProof.pick_subset _ h))
      (FixedRequest.bounded d (IR.Auto.FrameProof.pick_subset _ h))""")
    if selective:
        checked = "_, FixedRequest.policy, rfl, FixedRequest.policy.screened"
        checked_groups = ",\n    ".join(
            f"""⟨FixedRequest.{name}.1, fun d h =>
      ⟨FixedRequest.{name}.2 d h, (FixedRequest.{name}.2 d h).checked FixedRequest.policy.screened⟩⟩"""
            for name in ("remotes", "calls"))
        binding = binding.replace("FixedRequest.unlocked", "FixedRequest.exposedStable").replace(
            "FixedRequest.calls", checked_groups)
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
        files["Expected.lean"] = "import Hence.IR.Auto.Remote.Publication\n" + files["Expected.lean"]
    files["Expected.lean"] += f"""
namespace Hence.Request
open IR.Auto IR.Auto.FrameProof FixedRequest
def PrefixDelivery : Prop :=
  World.Execution.WriteSet.PrefixConfined pinnedRuntime {writes} ∧
  ∃ layout router,
    Surface.Views pinnedRuntime router layout {methods_expr} {str(guarded).lower()} ∧
    layout.map Surface.FieldRead.endpoint = {methods_expr} ∧
    Surface.Projection layout slots ∧
    (pick layout {stable}).map Surface.FieldRead.name = {json.dumps(names)} ∧
    Surface.StableReads pinnedRuntime (pick layout {stable})
end Hence.Request
"""
    projection = ("theorem layoutProjection : Surface.Projection fields slots := by verify_projection fields"
                  if guarded else "")
    files["Certificate.lean"] += f"""
namespace Hence.FixedRequest
open IR.Auto IR.Auto.FrameProof
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
{projection}
theorem prefixFrame : World.Execution.WriteSet.PrefixConfined code {writes} :=
  World.Execution.WriteSet.prefixSound
    (plan := ⟨{writes}, {generate.jumpdests(code)}, {len(code)*2}⟩) (by {check})
theorem stableFields : Surface.StableReads code (pick fields {stable}) :=
  Surface.stableReads prefixFrame (by {check})
end Hence.FixedRequest
"""
    attach(files, "PrefixDelivery", """FixedRequest.prefixFrame, _, _, FixedRequest.queries, rfl,
   FixedRequest.layoutProjection, rfl, FixedRequest.stableFields""")
    report = json.loads(files["assumptions.json"])
    report.update(writableSlots=writes, stableLocalReads=names, guardedEntry=guarded)
    files["assumptions.json"] = json.dumps(report, indent=2, sort_keys=True)+"\n"


def local_pair(action, path, directory, trust, files, program):
    files["Expected.lean"] = "import Hence.World.Reentry\n" + files["Expected.lean"] + """
namespace Hence.Request
open World.Execution.Coverage
def LocalDelivery : Prop :=
  localOnly pinnedRuntime = true ∧
  scan (fun op => op != 0x5c) 0 pinnedRuntime = true ∧
  Direct.clearOnly pinnedRuntime = true ∧
  (∀ (j : World.Execution.State) (f : World.Frame) k g, j.ledger.code f.codeAt = pinnedRuntime →
    ¬Reenters j f k g)
end Hence.Request
"""
    check = "native_decide" if trust else "decide +kernel"
    files["Certificate.lean"] += f"""
namespace Hence.FixedRequest
open World.Execution.Coverage
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
theorem localEntry : Hence.Request.LocalDelivery := by
  refine ⟨by {check}, by {check}, by {check}, ?_⟩
  exact fun _ _ _ _ h => Direct.graph.sound (table := []) (client := code) (by {check})
    h (by simp [Direct.Installed]) (by simp)
end Hence.FixedRequest
"""
    attach(files, "LocalDelivery", "FixedRequest.localEntry")
    report = json.loads(files["assumptions.json"])
    report.update(guardedEntry=False, transient="zero-writes-only", noReentry=True)
    files["assumptions.json"] = json.dumps(report, indent=2, sort_keys=True)+"\n"
    inventory = "book-local" if v.fixed_source.profile(program) else None
    return checked_package(action, path, directory, trust, files, inventory=inventory)


def checked_package(action, path, directory, trust, files, *, inventory=None):
    if action == "verify":
        for name, data in files.items():
            if (directory / name).read_bytes() != data.encode():
                raise ValueError(f"{name} differs from local compilation")
    result = v.finish(action, path, directory, trust, files, v.replay(files, trust, inventory=inventory))
    info = json.loads(files["assumptions.json"])
    if names := info.get("stableLocalReads"):
        mode = (" (open while locked)" if info.get("openWhileLocked") else
                " (guarded)" if info["guardedEntry"] else "")
        print(f"Prefix-stable local getters{mode}: " + ", ".join(names))
    return result


def announce_direct_pair(result):
    _, _, updates, _, _, remotes, sends, _ = result
    if remotes or sends or any(v.fixed_updates.needs_sequence(r) for r in updates.rows.values()):
        return False
    print("Local pair storage. Direct entry, no external calls, no transient reads.", flush=True)
    return True


def explain_book(raw, *, guarded):
    result = v.book_preview(raw)
    if not guarded:
        if announce_direct_pair(result):
            return
        print("No publication candidate for this method set. Using Fixed.")
    v.explain_plan(v.fixed_source.NAMESPACE, result, address=True, pairs=True)


def run(action, path, directory, trust, closed_peers=None, *, optimize=False, history=None, deploy_only=False):
    v.validate(action, path, directory, trust)
    targets, peers = catalog(closed_peers)
    program = path.read_text()
    if (history is not None or deploy_only) and (action != "build" or not v.fixed_source.profile(program)):
        raise ValueError("publication pricing requires a source account book build")
    if history is not None and deploy_only:
        raise ValueError("choose either --call-history or --expected-calls 0")
    if v.shared_modules(program) or v.address_modules(program):
        if peers:
            raise ValueError("this contract cannot use a closed publication certificate")
        if v.pair_layout(program) and not v.shared_modules(program):
            v.build_modules(*MODULES, "IR.Auto.Batch.PairHistory", *v.address_modules(program))
            source = v.prelude(path)
            proposal = v.Proposal(path.stem, source, v.propose(source, path.stem))
            if announce_direct_pair(proposal.result):
                _, _, updates, methods, _, _, _, _ = proposal.result
                if action == "explain":
                    return
                percent = v.fixed_updates.zero_move_percent(updates.rows, methods, history) if history else 0
                if history:
                    print(f"Forecast from {len(history)} requests, {percent}% zero indexed debits.")
                runtime = v._image(directory, "runtime") if action == "verify" else None
                files = v.generate_package("build", path, directory, trust, program,
                                           mixed_built=True, proposal=proposal, optimize=runtime is None,
                                           direct_runtime=runtime, call_history=history, zero_transfer_percent=percent,
                                           expected_calls=0 if deploy_only else None)
                return local_pair(action, path, directory, trust, files, program)
        if history is not None or deploy_only:
            hint = "--call-history" if history is not None else "--expected-calls 0"
            raise ValueError(f"{hint} requires a direct local book without staged errors")
        print("No publication candidate for this method set. Using Fixed.")
        return v.run(action, path, directory, trust, optimize=optimize)
    v.build_modules(*MODULES)
    source = v.prelude(path)
    proposal = v.Proposal(path.stem, source, v.propose(source, path.stem))
    plan, getters, updates, methods, abi, remotes, sends, calls = proposal.result
    if not fixed_cei.eligible(updates, getters, remotes, sends, targets):
        if peers:
            raise ValueError("this contract cannot use a closed publication certificate")
        out = None
        if (remotes or sends) and not updates.rows and not any(row.get("effect") for row in sends):
            writes = sorted({k for row in sends for k, _ in row["writes"]} |
                            {row["output"] for row in remotes if row["output"] is not None})
            out = fixed_cei.selective(updates, getters, methods, remotes, sends, plan, writes)
            if out is None and action != "explain":
                print("Full guard. Checking the storage frame for all prefixes.", flush=True)
                files = v.generate_package("build", path, directory, trust, program,
                                           proposal=proposal, mixed_built=True)
                prefix_certificate(files, path.stem, writes, getters, methods, trust, guarded=True)
                return checked_package(action, path, directory, trust, files)
        if out is None:
            print("No publication candidate for this method set. Using Fixed.")
            return v.run(action, path, directory, trust, optimize=optimize)
        selective = True
        print("Selective guard. Open while locked: " +
              ", ".join(r.name for r in getters.rows if r.slot not in writes), flush=True)
    else:
        selective = False
        out = fixed_cei.compile_runtime(updates, getters, methods, remotes, sends, plan, targets=targets)
        writes = sorted({k for row in sends for k, _ in row["writes"]})
        print("Ordered strict CALLs with pinned peers. Closed graph required." if peers else
              "Publication before one strict CALL, local views open. ABI-only peer.", flush=True)
    if action == "explain":
        for read in remotes:
            policy = "static snapshot" if methods[read["name"]][2] else "guard through commit"
            for step in v.fixed_remote.steps([read]):
                print(f"  {read['name']} → STATICCALL {step['method']} ({policy})")
        for call in calls:
            for i, step in enumerate((call, *call.get("following", []))):
                kind = "STATICCALL" if i in call.get("reads", []) else "CALL"
                print(f"  {call['name']} → {kind} {step['signature']}")
        if selective:
            print("  Blocked while locked: " + ", ".join(
                name for name in methods if not any(
                    r.name == name and r.slot not in writes for r in getters.rows)))
        return
    boot, proof = v.certificate(path.stem, dict(plan, allow_suffix=False), out, trust,
                                methods, remotes, sends, published=True,
                                window=writes if selective else None)
    expected, binding = obligations(source, path.stem, boot, out.code, peers, writes, selective=selective)
    check = "native_decide" if trust else "decide +kernel"
    lock = (f"""theorem exposedStable : IR.Auto.Surface.StableReads code
    (IR.Auto.FrameProof.Remote.Window.exposed fields {writes}) :=
  IR.Auto.Surface.stableReads prefixFrame (by {check})""" if selective else f"""theorem unlocked : World.Execution.Coverage.scan
    (fun op => op != 0x5c && op != 0x5d) 0 code = true := by {check}""")
    proof += f"""
namespace Hence.FixedRequest
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
theorem supported : World.Execution.Coverage.accepts code = true := by {check}
theorem confined : World.Execution.WriteSet.Confined code {writes} :=
  World.Execution.WriteSet.sound (plan := ⟨{writes}, {generate.jumpdests(out.code)}, {len(out.code)*2}⟩)
    (by {check})
end Hence.FixedRequest
"""
    if peers:
        proof += f"""
theorem Hence.FixedRequest.graphChecked :
    Hence.World.Execution.Coverage.Direct.graph Hence.FixedRequest.code
      Hence.FixedRequest.peers = true := by {check}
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
    if peers:
        import network_certificate
        network_certificate.attach(files, peers, writes, trust)
    prefix_certificate(files, path.stem, writes, getters, methods, trust, guarded=False)
    files["Certificate.lean"] += f"""
namespace Hence.FixedRequest
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
{lock}
end Hence.FixedRequest
"""
    if selective:
        report = json.loads(files["assumptions.json"])
        report.pop("acknowledgement")
        report.update(profile="selective", guardedEntry=True,
                      openWhileLocked=report["stableLocalReads"],
                      history="per-frame replay with supported children",
                      totality="Remote.Window.CheckedCalls", reads=remotes)
        files["assumptions.json"] = json.dumps(report, indent=2, sort_keys=True)+"\n"
    return checked_package(action, path, directory, trust, files)
