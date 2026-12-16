"""Check a Nat upper bound independently from the Fixed compiler.

Only CLI arguments may introduce assumptions. None are read from a package.
Each law is about an exact single-word view ABI at every target and argument.
"""
from dataclasses import dataclass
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


@dataclass(frozen=True)
class Argument:
    """Zero-based position in the outgoing ABI, independent of local input order."""
    index: int

    def __str__(self):
        return f"arg[{self.index}]"


def upper(text, *, allow_argument=False):
    lhs, op, rhs = text.replace("≤", "<=").partition("<=")
    lhs, rhs = lhs.strip(), rhs.strip()
    if lhs and op:
        if re.fullmatch(r"[0-9]{1,78}", rhs) and int(rhs) < 2**256:
            return lhs, int(rhs)
        if allow_argument and (ref := re.fullmatch(r"arg\[(0|[1-9][0-9]{0,9})\]", rhs)):
            return lhs, Argument(int(ref[1]))
    if allow_argument:
        raise ValueError("expected GETTER <= N or GETTER <= arg[I] with a zero-based index")
    raise ValueError("expected EXPR <= N with a decimal uint256 bound")


def read_abi(signature):
    match = re.fullmatch(r"([A-Za-z_][a-zA-Z0-9_]{0,254})\(([^()]*)\)", signature)
    if match:
        types = match[2].split(",") if match[2] else []
        if all(t in ("address", "uint256") for t in types):
            return match[1], types
    raise ValueError("expected a readWord signature, e.g. count() or quote(address,uint256)")


def parse(query, assumptions):
    expr, cap = upper(query)
    prop.observable(expr)
    laws = {}
    for raw in assumptions:
        signature, limit = upper(raw, allow_argument=True)
        _, types = read_abi(signature)
        if isinstance(limit, Argument):
            if limit.index >= len(types):
                raise ValueError(f"{signature} has no {limit} (indices start at zero)")
            if types[limit.index] != "uint256":
                raise ValueError(f"{limit} of {signature} must have type uint256")
        if signature in laws:
            raise ValueError(f"duplicate assumption for {signature}")
        laws[signature] = limit
    return expr, cap, laws


def predicate(laws):
    clauses = []
    for sig, limit in laws.items():
        name, types = read_abi(sig)
        fields = fixed_remote.fields(types)
        header = f'⟨"{name}",[{fields}],[.scalar .uint],true⟩'
        if isinstance(limit, Argument):
            # Match the actual request. A missing argument must never silently
            # become a zero or introduce a fact about a malformed call.
            pattern = ["_"] * len(types)
            pattern[limit.index] = "amount"
            post = f"(match req.args with | [{', '.join(pattern)}] => value ≤ amount | _ => True)"
        else:
            post = f"value ≤ {limit}"
        clauses.append(f"(req.method = {header} → {post})")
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
        from fixed_views import certificate_parts, prelude, MIXED
        if "assumptions.json" not in files:
            raise ValueError("the deployed conditional profile requires a readWord client")
        calls = json.loads(files["assumptions.json"])["staticcalls"]
        used = {r["method"] + "(" + ",".join(fixed_remote.argument_types(r)) + ")"
                for r in fixed_remote.steps(calls)}
        if missing := laws.keys() - used:
            raise ValueError("no such getter in the verified package: " + ", ".join(sorted(missing)))
        modules.extend([*MIXED, LINK])
        source = prelude(path)
        boot, code = (list(bytes.fromhex(files[k+".hex"])) for k in ("creation", "runtime"))
        header, program = certificate_parts(files["Certificate.lean"])
        source = header + source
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
    modules = [*MODEL, "DSL.Fixed.Peer", "DSL.Fixed.CheckedMax"]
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
                                  reply="successful uint256",
                                  maximum=(dict(argument=n.index, indexBase=0, type="uint256")
                                           if isinstance(n, Argument) else n))
                             for s, n in laws.items()])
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

