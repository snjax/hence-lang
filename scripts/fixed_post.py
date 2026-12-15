"""Prove a method's success relation, optionally on the supplied EVM image."""
import json
import re

import auto_trust
import fixed_property as prop

MODEL = ("DSL.Fixed.Contract", "DSL.Fixed.Declarations", "DSL.Fixed.Post", "DSL.Fixed.PostExpr", "DSL.Fixed.Json")
LINK = "IR.Auto.Batch.Post"


def inputs(method, query):
    if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", method) or len(method) > 255:
        raise ValueError("expected a single method name")
    if len(query) > 4096 or not re.fullmatch(r"[A-Za-z0-9_.*+() =<>!&]+", query):
        raise ValueError("expected a comparison over fields, result.field, args.name and msg.sender using Nat + and *")
    # Both are string literals. Lean resolves fields and checks the expression
    # and the unique choice of method in the actual endpoint list.
    return json.dumps(method), json.dumps(query)


def assemble(path, method, query, trust, files):
    return prop.standalone(path, files, obligation(path, method, query, trust, files))


def obligation(path, method, query, trust, files, *, delivery="Delivery"):
    name, expr = inputs(method, query)
    ns = "_root_." + path.stem
    headers = list(MODEL)
    tactics = auto_trust.Tactics(trust)
    if tactics.solver:
        headers.append("Automation.Solver")
    extra = ""
    witness = "FixedModel.checked"
    if files is not None:
        from fixed_views import MIXED
        headers.append(LINK)
        remote = "assumptions.json" in files
        if remote:
            headers.extend(MIXED)
        total = "TotalWithPeers" if remote else "Total"
        boot, code = (list(bytes.fromhex(files[k+".hex"])) for k in ("creation", "runtime"))
        extra = f""" ∧
  ∃ plan inv router groups ready,
    IR.Auto.Batch.Timed.Certified {boot} {code} plan {ns}.init slots inv router events
      {ns}.methods groups ready ∧
    IR.Auto.Batch.Timed.{total} {boot} {code} plan {ns}.init slots inv router
      {ns}.methods groups ready ∧
    IR.Auto.Batch.Timed.Postcondition router {ns}.methods groups slots ready {name} relation"""
        witness = """⟨FixedModel.checked, _, _, _, _, _, FixedRequest.certified, FixedRequest.total,
    FixedRequest.certified.post FixedModel.checked (fun _ _ h => h.2.2.2)⟩"""
    imports = "".join(f"import FormalEVM.{m}\n" for m in headers)
    # Preserve the state-only notation for definitions without a call binder.
    # Lean independently resolves method, argument names, offsets and types.
    if re.search(r"\b(args|msg) *\.", query):
        relation = f"fixed_call_post {ns}.State using {ns}.methods {name} from {expr}"
    else:
        relation = f"DSL.Fixed.Post.onState <| fixed_post {ns}.State from {expr}"
    spec = f"""
namespace FormalEVM.Request
open FixedRequest
set_option maxRecDepth 64000
def relation := {relation}
def Transition : Prop := DSL.Fixed.Post.Claim condition {ns}.methods {name} relation
def {delivery} : Prop := Transition{extra}
#eval IO.println ("ABI " ++ abi.json.compress)
end FormalEVM.Request
"""
    proof = f"""
namespace FormalEVM.FixedModel
open FixedRequest Request
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
theorem checked : Transition := by
  unfold Transition
  verify_fixed_post with [FixedRequest.condition, Request.relation] finish {tactics.arithmetic}
end FormalEVM.FixedModel
"""
    binding = f"""
namespace FormalEVM.Request
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000
theorem delivered : {delivery} :=
  {witness}
#print axioms delivered
end FormalEVM.Request
"""
    return imports, spec, proof, binding


def prove(source, method, query, out=None, package=None, *, trust=None):
    inputs(method, query)
    qualifier = prop.check(source, out, package, trust, MODEL, LINK,
                           lambda path, files: assemble(path, method, query, trust, files))
    print(f"Proved {query} for every successful {source.stem}.{method} transition "
          "from states satisfying the declared invariant.")
    if package is not None:
        print(f"Verified for successful calls to {method} in {qualifier}direct histories of {package}.")
