"""Propose a gas table locally. The verifier recomputes every entry from
the same path and ABI used to establish execution of the actual bytecode."""
import json

import fixed_views as views

MODULES = ("IR.Auto.Batch.Funded",)


def named_package(client, package, trust, program, files):
    """Restore named proofs for funding only. The original is replayed separately."""
    if "assumptions.json" not in files:
        raise ValueError("--funded requires token methods")
    if "theorem readSemantics :" in files["Certificate.lean"]:
        return files
    renewed = views.generate_package("renew", client, package, trust, program, mixed_built=True)
    if (renewed | {"Certificate.lean": views.inline_semantics(renewed["Certificate.lean"])}) != files:
        raise ValueError("legacy certificate differs from regenerated proof")
    return renewed


def grouped_reads(files):
    manifest = json.loads(files.get("assumptions.json", "{}"))
    return any(row.get("following") for row in manifest.get("staticcalls", []))


def proposal(program, ns, files):
    # Only local compiler output is elaborated. This step is a cost proposal,
    # never a premise or axiom of the exported theorem.
    lines = [line for line in files["Certificate.lean"].splitlines()
             if line.startswith(tuple("def "+k+" :" for k in
                                      ("router", "remoteIds", "remoteTraces", "sendIds", "callTraces")))]
    prefix, layout = views.inference_layout("", views.address_modules(program))
    source = ("import FormalEVM.IR.Auto.Batch.Funded\nimport FormalEVM.IR.Auto.InferSends\n"
              "import FormalEVM.IR.Auto.InferRemote\n" + views._prelude(ns, program) + f"""
namespace FormalEVM.FixedRequest
open EVM IR DSL.Fixed IR.Auto IR.Auto.Batch IR.Auto.FrameProof
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
{chr(10).join(lines)}
def reads := pick _root_.{ns}.methods remoteIds
def moves := pick _root_.{ns}.methods sendIds
#eval IO.println ("FEM_READ " ++ (Lean.toJson (reads.map (·.header.canonical),
  Timed.Calls.readGroupCosts router reads (infer_read_groups _root_.{ns}.methods using {prefix}) remoteTraces)).compress)
#eval IO.println ("FEM_MOVE " ++ (Lean.toJson (moves.map (·.header.canonical),
  Timed.Calls.moveCosts router moves (infer_call_groups _root_.{ns}.methods using {layout}) callTraces)).compress)
end FormalEVM.FixedRequest
""")
    raw = views.fixed._lake("env", "lean", "--stdin", source=source)
    return parse(raw, json.loads(files["assumptions.json"]))


def parse(output, assumptions):
    rows = []
    for prefix, key in (("FEM_READ ", "staticcalls"), ("FEM_MOVE ", "calls")):
        (data,) = [json.loads(line[len(prefix):]) for line in output.splitlines() if line.startswith(prefix)]
        names, costs = data
        if (not isinstance(names, list) or not all(isinstance(n, str) for n in names)
                or [n.partition("(")[0] for n in names] != [r["name"] for r in assumptions.get(key, [])]):
            raise ValueError("funding plan differs from the inferred client methods")
        if (not isinstance(costs, list) or len(costs) != len(names)
                or any(type(n) is not int or n <= 0 for n in costs)):
            raise ValueError(f"cannot prove a complete frame gas schedule for {key} {names}")
        rows.append((names, costs))
    if not any(names for names, _ in rows):
        raise ValueError("no token methods to fund")
    return rows


def statements(client, scope, table, closed, *, grouped=False, address=False):
    prefix, layout = views.inference_layout(scope, address)
    if not table:
        return "", "", "", ""
    (reads, rcosts), (moves, mcosts) = table
    # Preserve the public proposition of existing single-read packages.
    costs, headers = ("readGroupCosts", "infer_read_groups") if grouped else ("readCosts", "infer_interfaces")
    defs = f"""
def funded (c : Bytes) (router : IR.Bucket.Plan) (inv : {client}.State → Prop) : Prop :=
  let pre := Eventful.Ready (fun a => Words {scope}.slots a ∧ inv a) {scope}.slots
  ∃ (ri mi : List Nat) (rt : List Remote.Hint) (mt : List Remote.Sequence.Trace),
    let reads := pick {client}.methods ri
    let moves := pick {client}.methods mi
    reads.map (·.header.canonical) = {json.dumps(reads)} ∧
    moves.map (·.header.canonical) = {json.dumps(moves)} ∧
    Timed.Calls.readRows c router pre {scope}.slots reads rt ∧
    Timed.Calls.moveRows c router pre {scope}.slots moves mt ∧
    Timed.Calls.{costs} router reads ({headers} {client}.methods using {prefix}) rt
      = some {rcosts} ∧
    Timed.Calls.moveCosts router moves (infer_call_groups {client}.methods using {layout}) mt
      = some {mcosts}
"""
    proof = f"""
  · refine ⟨{scope}.remoteIds, {scope}.sendIds, {scope}.remoteTraces, {scope}.callTraces,
      by {closed}, by {closed}, ?_, ?_, by {closed}, by {closed}⟩
    · apply Timed.Calls.readSchedule (indices := {scope}.remoteIds)
        {scope}.entries {scope}.destinations {scope}.wired _ {scope}.readSemantics
      verify_remote_paths
    · apply Timed.Calls.moveSchedule (indices := {scope}.sendIds)
        {scope}.entries {scope}.destinations {scope}.wired _ {scope}.moveSemantics
      verify_sequence_paths"""
    return defs, "    funded {code} router inv ∧\n", "?_, ", proof


def announce(table):
    if table:
        print("Sufficient gas at frame entry, conditional on Calls.Ready, successful model "
              "prediction, valid input, free lock, write permissions and call depth:")
        for names, costs in table:
            for method, gas in zip(names, costs, strict=True):
                print(f"  {method} {gas}")

