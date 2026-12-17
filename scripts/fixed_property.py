"""Prove a Fixed DSL property independently, optionally for a deployed image."""
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

import auto_trust
from property_proof import direction, ORDERS

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from backend import fixed

MODEL = ("DSL.Fixed.Contract", "DSL.Fixed.Measure", "DSL.Fixed.Property", "DSL.Fixed.Json")
LINK = "IR.Auto.Batch.Property"


def observable(query):
    # There is no Lean source interpolation from the expression. Lean's
    # fixed_measure elaborator parses the literal in the record's field scope.
    if len(query) > 4096 or not re.fullmatch(r"[A-Za-z0-9_ +*()^]+", query, re.ASCII):
        raise ValueError("expected Nat fields, literals, parentheses, addition or multiplication")
    return json.dumps(query)


def abi_report(path, scope=""):
    from fixed_views import abi_expression
    return f'#eval IO.println ("ABI " ++ {abi_expression(path.stem, scope)}.compress)'


def source_model(path):
    from fixed_views import interface
    ns = path.stem
    return path.read_text() + f"""

namespace FormalEVM.FixedRequest
open DSL.Fixed
{interface(ns)}end FormalEVM.FixedRequest
"""


def assemble(path, query, order, trust, files):
    return standalone(path, files, obligation(path, query, order, trust, files))


def standalone(path, files, parts):
    imports, inputs, proof, binding = parts
    if files is None:
        source = source_model(path)
    else:
        from fixed_views import certificate_parts, prelude
        source = prelude(path)
        extra, body = certificate_parts(files["Certificate.lean"])
        imports += extra
        proof += body
    return imports + source + inputs, proof, binding


def obligation(path, query, order, trust, files, *, delivery="Delivery", suffix=""):
    headers = [*MODEL]
    solver = auto_trust.Tactics(trust)
    if solver.solver:
        headers.append("Automation.Solver")
    ns = "_root_." + path.stem
    ordterm = direction(order)
    extra = ""
    checked = "FixedModel.checked" + suffix
    witness = checked
    if files is not None:
        from fixed_views import MIXED
        remote = "assumptions.json" in files
        prop, lift = ("ExactPeerProperty", "peerProperty") if remote else ("ExactProperty", "property")
        if remote:
            headers.extend([*MIXED, "IR.Auto.Batch.PeerProperty"])
        else:
            headers.append(LINK)
        boot, code = (list(bytes.fromhex(files[k+".hex"])) for k in ("creation", "runtime"))
        extra = f""" ∧
  ∃ plan inv router groups ready,
    IR.Auto.Batch.Timed.Certified {boot} {code} plan {ns}.init slots inv router events
      {ns}.methods groups ready ∧
    IR.Auto.Batch.Timed.{prop} {boot} {code} plan {ns}.init slots inv router
      {ns}.methods groups ready condition measure{suffix} {ordterm}"""
        witness = f"""⟨{checked}, _, _, _, _, _, FixedRequest.certified,
    FixedRequest.certified.{lift} FixedRequest.total {checked} (fun _ h => h.2)⟩"""
    report = '' if suffix else abi_report(path)
    axioms = "" if suffix else "#print axioms delivered"
    imports = "".join(f"import FormalEVM.{m}\n" for m in headers)
    inputs = f"""
namespace FormalEVM.Request
open FixedRequest
set_option maxRecDepth 64000
def measure{suffix} : {ns}.State → Nat := fixed_measure {ns}.State from {observable(query)}
def Transition{suffix} : Prop := DSL.Fixed.Property.Claim condition {ns}.methods measure{suffix} {ordterm}
def {delivery} : Prop := Transition{suffix}{extra}
{report}
end FormalEVM.Request
"""
    proof = f"""
namespace FormalEVM.FixedModel
open FixedRequest Request
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
theorem checked{suffix} : Transition{suffix} := by
  unfold Transition{suffix}
  verify_fixed_property with [FixedRequest.condition, Request.measure{suffix}] finish {solver.arithmetic}
end FormalEVM.FixedModel
"""
    binding = f"""
namespace FormalEVM.Request
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000
theorem delivered{suffix} : {delivery} :=
  {witness}
{axioms}
end FormalEVM.Request
"""
    return imports, inputs, proof, binding


def check(source, out, package, trust, model, link, render):
    if source.suffix != ".lean" or "." in source.stem:
        raise ValueError("fixed requires trusted Namespace.lean source")
    fixed.validate_names(source.stem)
    auto_trust.check_output(out, trust)
    modules = [*model, "DSL.Fixed.CheckedMax", "DSL.Fixed.Peer"]
    if auto_trust.Tactics(trust).solver:
        modules.append("Automation.Solver")
    if package is not None:
        modules.extend((link,) if isinstance(link, str) else link)
    fixed._lake("build", *("FormalEVM."+m for m in modules))
    with TemporaryDirectory() as folder:
        path = Path(folder) / source.name
        path.write_bytes(source.read_bytes())
        files = None
        inputs = {}
        scopes = ["FixedModel"]
        if package is not None:
            from fixed_views import run
            files = run("verify", path, package, trust)
            if LINK in modules and "assumptions.json" in files:
                fixed._lake("build", "FormalEVM.IR.Auto.Batch.PeerProperty")
            inputs["abi.json"] = files["abi.json"]
            scopes.append("FixedRequest")
        expected, proof, binding = render(path, files)
        inputs["Certificate.lean"] = "import Expected\n" + proof
        report = auto_trust.check(inputs, Path(folder), expected,
                                  "import Expected\nimport Certificate\n" + binding, trust, scopes)
    auto_trust.publish(out, expected + proof + binding, report)
    return "supported " if files and "assumptions.json" in files else ""


def prove(source, query, out=None, package=None, *, trust=None, order="nondecreasing"):
    direction(order)
    observable(query)
    qualifier = check(source, out, package, trust, MODEL, LINK,
                      lambda path, files: assemble(path, query, order, trust, files))
    print(f"Proved {source.stem} {ORDERS[order]} {query} on every DSL transition "
          "from states satisfying the declared invariant.")
    if package is not None:
        print(f"Verified on every step of all {qualifier}direct histories from successful creation in {package}.")
