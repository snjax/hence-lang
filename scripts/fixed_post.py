"""Prove a method's success relation, optionally on the supplied EVM image."""
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import auto_trust
from fixed_property import fixed, source_model

MODEL = ("DSL.Fixed.Contract", "DSL.Fixed.Declarations", "DSL.Fixed.Post", "DSL.Fixed.PostExpr", "DSL.Fixed.Json")
LINK = "IR.Auto.Batch.Post"


def inputs(method, query):
    if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", method) or len(method) > 255:
        raise ValueError("expected a single method name")
    if len(query) > 4096 or not re.fullmatch(r"[A-Za-z0-9_.*+() =<>!&]+", query):
        raise ValueError("expected a comparison over fields and result.field using Nat + and *")
    # Both are string literals. Lean resolves fields and checks the expression
    # and the unique choice of method in the actual endpoint list.
    return json.dumps(method), json.dumps(query)


def assemble(path, method, query, trust, files):
    name, expr = inputs(method, query)
    ns = "_root_." + path.stem
    headers = list(MODEL)
    tactics = auto_trust.Tactics(trust)
    if tactics.solver:
        headers.append("Automation.Solver")
    program = extra = ""
    witness = "FixedModel.checked"
    if files is None:
        source = source_model(path)
    else:
        from fixed_views import MIXED, prelude
        headers.append(LINK)
        remote = "assumptions.json" in files
        if remote:
            headers.extend(MIXED)
        total = "TotalWithPeers" if remote else "Total"
        source = prelude(path)
        boot, code = (list(bytes.fromhex(files[k+".hex"])) for k in ("creation", "runtime"))
        program = files["Certificate.lean"].removeprefix("import Expected\n")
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
    expected = imports + source + f"""
namespace FormalEVM.Request
open FixedRequest
set_option maxRecDepth 64000
def relation := fixed_post {ns}.State from {expr}
def Transition : Prop := DSL.Fixed.Post.Claim condition {ns}.methods {name} relation
def Delivery : Prop := Transition{extra}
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
""" + program
    binding = f"""
namespace FormalEVM.Request
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000
theorem delivered : Delivery :=
  {witness}
#print axioms delivered
end FormalEVM.Request
"""
    return expected, proof, binding


def prove(source, method, query, out=None, package=None, *, trust=None):
    if source.suffix != ".lean" or "." in source.stem:
        raise ValueError("fixed requires trusted Namespace.lean source")
    fixed.validate_names(source.stem)
    inputs(method, query)
    auto_trust.check_output(out, trust)
    modules = [*MODEL, "DSL.Fixed.Peer", "DSL.Fixed.CheckedMax"]
    if auto_trust.Tactics(trust).solver:
        modules.append("Automation.Solver")
    if package is not None:
        modules.append(LINK)
    fixed._lake("build", *("FormalEVM."+m for m in modules))
    with TemporaryDirectory() as folder:
        path = Path(folder) / source.name
        path.write_bytes(source.read_bytes())
        files = None
        artifacts = {}
        scopes = ["FixedModel"]
        if package is not None:
            from fixed_views import run
            files = run("verify", path, package, trust)
            artifacts["abi.json"] = files["abi.json"]
            scopes.append("FixedRequest")
        expected, proof, binding = assemble(path, method, query, trust, files)
        artifacts["Certificate.lean"] = "import Expected\n" + proof
        report = auto_trust.check(artifacts, Path(folder), expected,
                                  "import Expected\nimport Certificate\n" + binding, trust, scopes)
    auto_trust.publish(out, expected + proof + binding, report)
    print(f"Proved {query} for every successful {source.stem}.{method} transition "
          "from states satisfying the declared invariant.")
    if package is not None:
        qualifier = "supported " if "assumptions.json" in files else ""
        print(f"Verified for successful calls to {method} in {qualifier}direct histories of {package}.")
