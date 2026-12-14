"""Generate certificates about the parsed transition relation alone."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from auto_ast import expr, rules
from auto_bounds import polynomial
from auto_spec import model, quote, seq, term
import auto_trust
from auto_proof import Tactics
from verify_fixed import ROOT, run

WORK = ROOT / ".work"


def parse(raw, query):
    if not 0 < len(raw) <= 16384 or not 0 < len(query) <= 4096:
        raise ValueError("expected 1..16384 source and 1..4096 query bytes")
    WORK.mkdir(exist_ok=True)
    run(ROOT, "build", "FormalEVM.DSL.Property", "FormalEVM.DSL.Source.Json")
    with TemporaryDirectory(dir=WORK) as tmp:
        src = Path(tmp) / "source.fem"
        prop = Path(tmp) / "query.txt"
        src.write_bytes(raw)
        prop.write_bytes(query)
        return json.loads(run(ROOT, "env", "lean", "--run", "scripts/Property.lean", prop, src))


def key(name):
    return f'(.scalar {quote(name)})'


def project(tree, quotients):
    op, *args = tree
    if op == "arg":
        return f"(ctx.args[{args[0]}]?.getD 0)", "Projects.arg"
    if op == "lit":
        return str(args[0]), "Projects.lit"
    if op == "scalar":
        return f"(ctx.read {key(args[0])})", "Projects.scalar"
    if op not in ("add", "sub", "mul", "div"):
        raise ValueError(f"unsupported arithmetic operation {op}")
    a, pa = project(args[0], quotients)
    b, pb = project(args[1], quotients)
    if op == "div" and (a, b) not in quotients.values():
        quotients[len(quotients)] = a, b
    symbol = dict(add="+", sub="-", mul="*", div="/")[op]
    return f"({a}{symbol}{b})", f"(Projects.{op} {pa} {pb})"


def obligation(j, method, fields, tactics):
    quotients = {}
    updates, steps, facts = [], [], []
    expressions = {name: [f"ctx.read {key(name)}", [], []] for name in fields}
    for op, name, tree in rules(method["body"]):
        if op in ("require", "check", "emit"):
            if op == "require" and tree[0] in ("lt", "le", "ne", "eq"):
                _, a = project(tree[1], {})
                _, b = project(tree[2], {})
                fact = "guards" + ".2"*len(steps) + ".1"
                facts.append(f"have pre{len(facts)} := Projects.{tree[0]} {a} {b} {fact}")
            steps.append("apply Writes." + ("guard" if op == "require" else op))
            continue
        if op == "unknown":
            updates.append(f".unknown {key(name)}")
            steps.append("apply Writes.write Projects.unknown")
            expressions[name][0] = None
            continue
        rhs, proof = project(tree, quotients)
        updates.append(f".{op} {key(name)} {rhs}")
        steps.append(f"apply Writes.write (Projects.{op} {proof})")
        if op == "assign":
            expressions[name][0] = rhs
        elif op in ("credit", "debit"):
            expressions[name][1 if op == "credit" else 2].append(rhs)
        else:
            raise ValueError(f"unsupported assignment {op}")
    yield f"""theorem check{j} : Check spec measure m{j} := by
  intro ctx b inv post
  refine ⟨{seq(updates)}, ?_, ?_⟩
  · unfold m{j}"""
    for step in steps:
        yield "    " + step
    yield """    exact Writes.nil
  · intro guards h"""
    for fact in facts:
        yield "    " + fact
    if facts:
        yield "    try dsimp at " + " ".join(f"pre{i}" for i in range(len(facts)))
    for i, name in enumerate(fields):
        yield f"    have eq{i} := h {key(name)}"
    eqs = " ".join("eq" + str(i) for i in range(len(fields)))
    if eqs:
        yield f"    simp [equation, Update.target, Equation.holds] at {eqs}"
    yield """    simp [spec,Contract.invariant,Invariant.holdsAt,Expr.eval,bind,Option.bind,pure] at inv post
    simp [Ordered,measure,Expr.eval,bind,Option.bind,pure]"""
    replacements = []
    for i, name in enumerate(fields):
        base, plus, minus = expressions[name]
        if base is None:
            continue
        rhs = " + ".join([base, *plus])
        if minus:
            rhs += " - (" + " + ".join(minus) + ")"
        yield f"    have sub{i} : b {key(name)} = {rhs} := by omega"
        replacements.append("sub" + str(i))
    if replacements:
        yield f"    try simp only [{', '.join(replacements)}]"
    if quotients:
        atoms = {f"field{i}": f"ctx.read {key(name)}" for i, name in enumerate(fields)}
        for i in range(len(method["inputs"])):
            atoms[f"arg{i}"] = f"ctx.args[{i}]?.getD 0"
        yield "    first | " + tactics.arithmetic + " |"
        for line in polynomial(quotients, atoms, ["inv"]):
            yield "      " + line
    else:
        yield "    " + tactics.arithmetic


def generate(raw, query, parsed, *, trust=None):
    tactics = Tactics(trust)
    if tactics.solver:
        yield "import FormalEVM.Automation.Solver"
    d = parsed["ast"]["contract"]
    if not d["methods"] or not d["scalars"]:
        raise ValueError("expected at least one scalar and one method")
    yield f"""import FormalEVM.DSL.Property
namespace FormalEVM.ModelCertificate
open DSL DSL.Property
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
def source : List Nat := {seq(raw)}
def query : List Nat := {seq(query)}
def measure : Expr := {term(expr(parsed["measure"]))}"""
    yield from model(d, closed=tactics.closed)
    for j, m in enumerate(d["methods"]):
        yield from obligation(j, m, d["scalars"], tactics)
    cases = " | ".join("rfl" for _ in d["methods"])
    yield f"""theorem certified : Claim source query := by
  have total : ∀ s, Ordered measure s s := by
    intro s
    simp [Ordered,measure,Expr.eval,bind,Option.bind,pure]
  refine ⟨⟨spec,[]⟩,measure,parsed,by {tactics.closed},total,sound total ?_⟩
  intro m hm
  simp [spec] at hm
  rcases hm with {cases}"""
    for j in range(len(d["methods"])):
        yield f"  · exact check{j}"
    yield "end FormalEVM.ModelCertificate"


def certify(raw, query, abi, proof, package=None, *, trust=None):
    scopes = ["ModelCertificate"]
    if Tactics(trust).solver:
        run(ROOT, "build", "FormalEVM.Automation.Solver")
    # Submit the requested formula independently of AST recovery and proof search.
    if package is None:
        imports = "import FormalEVM.DSL.Property"
        statement = f"DSL.Property.Claim raw {list(query)}"
        witness = "ModelCertificate.certified"
    else:
        import verify_auto
        scopes.append("Generated")
        init, runtime, contract, _ = verify_auto.linked_evidence(package, raw, verify_auto.parse(raw), trust)
        run(ROOT, "build", "FormalEVM.IR.Auto.Property")
        imports = "import FormalEVM.IR.Auto.Property"
        statement = f"""DSL.Property.Claim raw {list(query)} ∧
  ∃ d l xs e, IR.Auto.Verified raw d l xs {list(init)} {list(runtime)} ∧
    (DSL.Property.parse raw {list(query)}).toOption = some e ∧
    ∀ s t, IR.Auto.Good d l s → IR.Auto.Runs {list(runtime)} l s t →
      IR.Auto.Good d l t ∧ DSL.Property.Ordered e (IR.Auto.state l s) (IR.Auto.state l t)"""
        witness = """by
  have parsed : (DSL.Property.parse raw ModelCertificate.query).toOption =
      some ModelCertificate.measure := by decide +kernel
  exact ⟨ModelCertificate.certified, Generated.spec, Generated.layout, Generated.assignments,
    ModelCertificate.measure, Generated.verified, parsed, fun _ _ =>
      Generated.verified.histories ModelCertificate.certified parsed⟩"""
        preamble, body = proof.split("namespace FormalEVM.ModelCertificate", 1)
        proof = (imports + "\n" + preamble + contract.decode() + "\n" +
                 "namespace FormalEVM.ModelCertificate" + body)
    expected = f"""{imports}
import FormalEVM.DSL.Source.Json
namespace FormalEVM.Request
set_option maxRecDepth 32000
def raw : List Nat := {list(raw)}
def Delivery : Prop := {statement}
#eval match DSL.Source.parse raw with
  | .error _ => throw (IO.userError "invalid DSL")
  | .ok p => IO.println ("ABI " ++ p.abiJson.compress)
end FormalEVM.Request
"""
    binding = f"""import Expected
import Certificate
namespace FormalEVM.Request
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem delivered : Delivery := {witness}
#print axioms delivered
end FormalEVM.Request
"""
    with TemporaryDirectory(dir=WORK) as tmp:
        return auto_trust.check({"Certificate.lean": proof, "abi.json": json.dumps(abi)},
                                Path(tmp), expected, binding, trust, scopes)


def prove(raw, query, out=None, package=None, *, trust=None):
    auto_trust.check_output(out, trust)
    parsed = parse(raw, query)
    proof = "\n".join(generate(raw, query, parsed, trust=trust)) + "\n"
    report = certify(raw, query, parsed["abi"], proof, package, trust=trust)
    auto_trust.publish(out, proof, report)
    if package is not None:
        print(f"Proved for every finite run of the verified code in {package}")
    d = parsed["ast"]["contract"]
    print(f"Proved  {d['name']} preserves or increases {query.decode()} "
          f"on every admitted transition, including reverts. Methods checked: {len(d['methods'])}.")
