"""Check a Nat upper bound independently from the Fixed compiler.

Only CLI arguments may introduce assumptions. None are read from a package.
Each law is about an exact single-word view ABI at every target and argument.
"""
import hashlib
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import auto_trust
import fixed_property as prop
from backend import fixed, fixed_remote

MODEL = (*prop.MODEL, "DSL.Fixed.AssumeBounds")
LINK = "IR.Auto.Batch.Assumed"


def upper(text):
    lhs, op, rhs = text.replace("≤", "<=").partition("<=")
    lhs, rhs = lhs.strip(), rhs.strip()
    if not lhs or not op or not re.fullmatch(r"[0-9]{1,78}", rhs) or int(rhs) >= 2**256:
        raise ValueError("expected EXPR <= N with a decimal uint256 bound")
    return lhs, int(rhs)


def parse(query, assumptions):
    expr, cap = upper(query)
    prop.observable(expr)
    laws = {}
    for raw in assumptions:
        signature, limit = upper(raw)
        if not re.fullmatch(r"[A-Za-z_][a-zA-Z0-9_]{0,254}\((?:(?:address|uint256)(?:,(?:address|uint256))*)?\)", signature):
            raise ValueError("expected a readWord signature, e.g. count() or balanceOf(address)")
        if signature in laws:
            raise ValueError(f"duplicate assumption for {signature}")
        laws[signature] = limit
    return expr, cap, laws


def predicate(laws):
    clauses = []
    for sig, limit in laws.items():
        name, args = sig.split("(")
        fields = fixed_remote.fields(args[:-1].split(",") if args != ")" else [])
        header = f'⟨"{name}",[{fields}],[.scalar .uint],true⟩'
        clauses.append(f"(req.method = {header} → value ≤ {limit})")
    return " ∧\n  ".join(clauses) or "True"


def assemble(path, spec, trust, files=None):
    expr, cap, laws = spec
    modules = [*MODEL]
    policy = auto_trust.Tactics(trust)
    if policy.solver:
        modules.append("Automation.Solver")
    ns = "_root_." + path.stem
    program, extra = "", ""
    witness = "FixedModel.checked"
    if files is None:
        source = prop.source_model(path)
    else:
        from fixed_views import prelude, MIXED
        if "assumptions.json" not in files:
            raise ValueError("the deployed conditional profile requires a readWord client")
        calls = json.loads(files["assumptions.json"])["staticcalls"]
        used = {r["method"] + "(" + ",".join(fixed_remote.argument_types(r)) + ")" for r in calls}
        if missing := laws.keys() - used:
            raise ValueError("no such getter in the verified package: " + ", ".join(sorted(missing)))
        modules.extend([*MIXED, LINK])
        source = prelude(path)
        boot, code = (list(bytes.fromhex(files[k+".hex"])) for k in ("creation", "runtime"))
        program = files["Certificate.lean"].removeprefix("import Expected\n")
        params = f"""{boot} {code} plan {ns}.init slots inv router
      {ns}.methods groups ready"""
        extra = f""" ∧
  ∃ plan inv router groups ready,
    IR.Auto.Batch.Timed.Certified {boot} {code} plan {ns}.init slots inv router events
      {ns}.methods groups ready ∧
    IR.Auto.Batch.Timed.TotalWithPeers {params} ∧
    IR.Auto.Batch.Timed.AssumedProperty {params} law bound"""
        witness = """by
  refine ⟨FixedModel.checked, _, _, _, _, _, FixedRequest.certified, FixedRequest.total, ?_⟩
  apply FixedRequest.certified.assumed FixedModel.checked.2
  intro r args a init _
  exact FixedModel.checked.1.result (c := ⟨r.sender.val,r.addr.val,r.now.val⟩)
    (xs := args) ⟨r.sender.isLt,r.addr.isLt,r.now.isLt⟩ init"""
    imports = "".join(f"import FormalEVM.{m}\n" for m in modules)
    expected = imports + source + f"""
namespace FormalEVM.Request
open FixedRequest DSL.Fixed
set_option maxRecDepth 64000
def measure : {ns}.State → Nat := fixed_measure {ns}.State from {prop.observable(expr)}
def bound (s : {ns}.State) := measure s ≤ {cap}
def law (req : DSL.Fixed.Request) (value : Nat) : Prop :=
  {predicate(laws)}
def Claim : Prop := Assumed.Starts {ns}.init bound ∧ Assumed.Preserves law bound {ns}.methods
def Delivery : Prop := Claim{extra}
#eval IO.println ("ABI " ++ abi.json.compress)
end FormalEVM.Request
"""
    proof = f"""
namespace FormalEVM.FixedModel
open Request DSL.Fixed
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
theorem checked : Claim := by
  unfold Claim
  verify_assumed_invariant {ns}.init, {ns}.methods with [Request.bound, Request.measure, Request.law] finish {policy.arithmetic}
end FormalEVM.FixedModel
""" + program
    binding = f"""
namespace FormalEVM.Request
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000
theorem delivered : Delivery := {witness}
#print axioms delivered
end FormalEVM.Request
"""
    return expected, proof, binding


def prove(source, query, assumptions=(), out=None, package=None, *, trust=None):
    if source.suffix != ".lean" or "." in source.stem:
        raise ValueError("fixed requires trusted Namespace.lean source")
    fixed.validate_names(source.stem)
    spec = parse(query, assumptions)
    expr, cap, laws = spec
    auto_trust.check_output(out, trust)
    sidecar = out.with_name(out.name + ".assumptions.json") if out is not None else None
    auto_trust.check_output(sidecar, None)
    modules = [*MODEL]
    if auto_trust.Tactics(trust).solver:
        modules.append("Automation.Solver")
    if package is not None:
        modules.append(LINK)
    fixed._lake("build", *("FormalEVM." + m for m in modules))
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / source.name
        path.write_bytes(source.read_bytes())
        files = None
        inputs = {}
        scopes = ["FixedModel"]
        if package is not None:
            import fixed_views
            files = fixed_views.run("verify", path, package, trust)
            inputs["abi.json"] = files["abi.json"]
            scopes.append("FixedRequest")
        expected, proof, binding = assemble(path, spec, trust, files)
        inputs["Certificate.lean"] = "import Expected\n" + proof
        report = auto_trust.check(inputs, Path(tmp), expected,
                                  "import Expected\nimport Certificate\n" + binding, trust, scopes)
    full = expected + proof + binding
    meta = dict(theorem="FormalEVM.Request.delivered", expression=expr, maximum=cap,
                sourceProofSHA256=hashlib.sha256(full.encode()).hexdigest(),
                scope="supported-direct-histories" if files else "dsl",
                assumptions=[dict(signature=s, target="any", arguments="any",
                                  reply="successful uint256", maximum=n) for s, n in laws.items()])
    auto_trust.publish(out, full, report)
    if sidecar is not None:
        with sidecar.open("x") as f:
            f.write(json.dumps(meta, indent=2, sort_keys=True) + "\n")
    for sig, limit in laws.items():
        print(f"ASSUMED at every target and argument on successful uint256 replies: {sig} <= {limit}")
    print(f"Proved {source.stem} {expr} <= {cap} at initialization and after every "
          f"{'conditional ' if laws else ''}DSL step.")
    if files:
        print("Includes supported direct histories from creation under the stated reply assumptions.")

