"""Generate certificates about the parsed transition relation alone."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from auto_ast import expr, rules, unconditional
from auto_bounds import PRODUCTS, polynomial
from auto_spec import model, quote, seq, term
import auto_trust
from auto_trust import Tactics
from verify_fixed import ROOT, run

WORK = ROOT / ".work"

ORDERS = {
    "nondecreasing": "preserves or increases",
    "nonincreasing": "preserves or decreases",
    "constant": "preserves",
}


def direction(order):
    if order not in ORDERS:
        raise ValueError("unknown order for DSL observable")
    return "." + order


def parse(raw, query):
    if not 0 < len(raw) <= 16384 or not 0 < len(query) <= 4096:
        raise ValueError("expected 1..16384 source and 1..4096 query bytes")
    WORK.mkdir(exist_ok=True)
    run(ROOT, "build", "Hence.DSL.FactoryProperty", "Hence.DSL.Conservation", "Hence.DSL.Property.Relation")
    with TemporaryDirectory(dir=WORK) as tmp:
        src = Path(tmp) / "source.hence"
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
    if op in ("lit", "addr"):
        return str(args[0]), f"Projects.{op}"
    if op == "boolean":
        return str(int(args[0])), "Projects.boolean"
    if op == "sender":
        return "ctx.sender", "Projects.sender"
    if op == "scalar" and isinstance(args[0], tuple):
        if args[0][0] == "relation":
            _, name, x, y = args[0]
            (a, pa), (b, pb) = project(x, quotients), project(y, quotients)
            return f"(ctx.read (.relation {quote(name)} {a} {b}))", f"(Projects.relation {pa} {pb})"
        _, field, owner = args[0]
        address, proof = project(owner, quotients)
        return f"(ctx.read (.field {quote(field)} {address}))", f"(Projects.field {proof})"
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


def field_sums(d):
    return [i["sum"] for i in d["invariants"] if "sum" in i]


def project_sums(sums, cells, holes, fields, changes):
    """Read a total from the two invariants and derive its delta from the frame.

    Only project one symbolic owner per field. Other owners may alias, so never
    add their independently computed deltas. For ratios a projected credit or
    debit is only a hint. The generated arithmetic still has to prove its size.
    """
    def dependencies(t):
        if t[0] == "lit":
            return set()
        if t[0] == "scalar":
            return {t[1]}
        if t[0] in ("add", "mul"):
            left, right = map(dependencies, t[1:])
            if left is not None and right is not None:
                return left | right
        # A partial total would require separate definedness obligations.

    targets = set(holes).intersection(fields)
    for i, item in enumerate(sums):
        field, total = item["field"], expr(item["total"])
        if targets.isdisjoint(dependencies(total) or ()):
            continue
        rows = cells.get(field, [])
        if len({owner for _, owner, _ in rows}) > 1 or any(op == "unknown" for op, _, _ in rows):
            continue
        addr = project(rows[0][1], {})[0] if rows else "0"
        if total[0] == "scalar" and len(rows) == 1:
            op, _, tree = rows[0]
            changes.append((op, total[1], tree))
        claim = f"(.sum {quote(field)} {term(total)}) (by simp [spec])"
        yield f"""    have prior{i} := inv.2 {claim}
    have later{i} := post.2 {claim}
    simp [Invariant.holdsAt,Expr.eval,bind,Option.bind,pure] at prior{i} later{i}
    obtain ⟨_,changed{i},diff{i}⟩ := prior{i}.update (b := b) (owner := {addr}) (by
      intro j off
      apply h.frame
      simp [Update.target, off])
    rw [changed{i}.unique later{i}] at diff{i}
    have account{i} := h (.field {quote(field)} {addr})
    simp [equation,Update.target,Equation.holds] at account{i}"""


def obligation(j, method, fields, tactics, *, relation=None, finish=None, resolve=None, sums=(), indexed=None):
    statement = (f"StepCheck spec ({relation}) m{j}" if relation else f"Check spec measure m{j} ordering")
    method_ref = f"m{j}" if j is not None else "initEntry"
    if indexed:
        yield from indexed.intro(j, method_ref)
    elif resolve:
        yield f"""theorem solved{j if j is not None else 'Init'} : DSL.Method.Determined spec {method_ref} := by
  apply Resolves.sound
  intro ctx"""
    else:
        yield f"""theorem check{j} : {statement} := by
  intro ctx b inv post"""
    # Split once per evaluated expression, short-circuiting inactive prefixes.
    # The DSL also allows partial expressions. Failure to produce 1 does not
    # justify assuming the opposite comparison (the result might be none).
    tests = dict.fromkeys(tuple(map(expr, r["guards"])) for r in method["body"] if r["guards"])
    budget = 128

    def visit(known, indent):
        nonlocal budget
        for gs in tests:
            for g in gs:
                if g not in known:
                    label = f"test{len(known)}"
                    test = f"Expr.eval {term(g)} {{ctx with responses := []}} = some 1"
                    yield f"{indent}  by_cases {label} : {test}"
                    for active in (True, False):
                        yield indent + "  ·"
                        yield from visit({**known, g: (label, active)}, indent + "  ")
                    return
                if not known[g][1]:
                    break
        budget -= 1
        if budget < 0:
            raise ValueError("too many independent property paths")
        branches = {}
        for i, gs in enumerate(tests):
            label = f"branch{i}"
            goal = f"enabled {{ctx with responses := []}} {seq(map(term, gs))}"
            h = "h"
            for g in gs:
                fact, active = known[g]
                if not active:
                    proof = f"fun h => {fact} (enabled_cons.mp {h}).1"
                    break
                h = f"(enabled_cons.mp {h}).2"
            else:
                proof = "rfl"
                for g in reversed(gs):
                    proof = f"enabled_cons.mpr ⟨{known[g][0]}, {proof}⟩"
            op = "=" if active else "≠"
            yield f"{indent}  have {label} : {goal} {op} some true := {proof}"
            branches[gs] = label, active
        for block in branch(method_ref, method, fields, tactics, known, branches, finish, resolve, sums, indexed):
            for line in block.splitlines():
                yield indent + line

    yield from visit({}, "")


def relation_step(key, op, tree):
    _, name, x, y = key
    if op not in ("assign", "debit"):
        raise ValueError("expected a bounded assignment or debit to an indexed relation")
    (a, pa), (b, pb) = project(x, {}), project(y, {})
    rhs, proof = project(tree, {})
    return (f".{op} (.relation {quote(name)} {a} {b}) {rhs}",
            f"apply Writes.relation {pa} {pb} (Projects.{op} {proof})")


def branch(method_ref, method, fields, tactics, known, branches, finish, resolve, sums, indexed):
    quotients = {}
    constrained = False
    updates, steps, facts, changes = [], [], [], []
    expressions = {name: [f"ctx.read {key(name)}", [], []] for name in fields}

    holes, constraints, cells = [], [], {}

    def assume(tree, fact):
        if resolve or indexed:
            return
        if tree[0] in ("lt", "le", "ne", "eq"):
            _, a = project(tree[1], {})
            _, b = project(tree[2], {})
            facts.append(f"have pre{len(facts)} := Projects.{tree[0]} {a} {b} ({fact})")

    for test, (label, active) in known.items():
        if active:
            assume(test, label)
    body = method["body"]
    for index, (row, (op, name, tree)) in enumerate(zip(body, rules(unconditional(body)), strict=True)):
        proof = "rfl"
        if row["guards"]:
            proof, active = branches[tuple(map(expr, row["guards"]))]
            if not active:
                steps.append(f"apply Writes.skip {proof}")
                continue
            steps.append(f"apply Writes.take {proof}")
        if op in ("require", "check", "emit"):
            if op == "require":
                assume(tree, "guards" + ".2"*index + ".1 " + proof)
            if (finish and op == "check" and tree[0] == "div"
                    and tree[2][0] == "scalar" and isinstance(tree[2][1], str)):
                fact = "guards" + ".2"*index + ".1 " + proof
                facts.append(f"have pre{len(facts)} := Ratio.positive ctx (e := {term(tree[1])}) "
                             f"(d := {quote(tree[2][1])}) ({fact})")
            steps.append("apply Writes." + ("guard" if op == "require" else op))
            continue
        if isinstance(name, tuple) and name[0] == "relation":
            if finish and not (indexed or resolve):
                raise ValueError("ratio proofs do not support binary relations")
            if indexed and name[1] != indexed.name:
                raise ValueError("expected just one declared relation")
            target, apply = relation_step(name, op, tree)
            steps.append(apply)
            updates.append(target)
            changes.append((op, name, tree))
            continue
        if sums and isinstance(name, tuple):
            _, field, owner = name
            cells.setdefault(field, []).append((op, owner, tree))
        if finish and op == "constrain" and name in fields:
            raise ValueError("ratio proof requires resolved scalar writes")
        if op == "unknown":
            holes.append(name)
            if isinstance(name, tuple):
                _, field, owner = name
                address, arg = project(owner, {})
                updates.append(f".unknown (.field {quote(field)} {address})")
                steps.append(f"apply Writes.field {arg} Projects.unknown")
                continue
            updates.append(f".unknown {key(name)}")
            steps.append("apply Writes.write Projects.unknown")
            if not resolve and not finish and not indexed:
                expressions[name][0] = None
            continue
        if op == "constrain":
            constrained = True
            constraints.append((name, tree))
            caps, test = tree
            terms = [project(cap, quotients) for cap in caps]
            proof = "Projects.captures_nil"
            for _, member in reversed(terms):
                proof = f"(Projects.captures_cons {member} {proof})"
            updates.append(f".constrain {key(name)} {seq(v for v, _ in terms)} {term(test)}")
            steps.append(f"apply Writes.write (Projects.constrain {proof})")
            continue
        rhs, proof = project(tree, quotients)
        if isinstance(name, tuple):
            _, field, owner = name
            address, arg = project(owner, {})
            updates.append(f".{op} (.field {quote(field)} {address}) {rhs}")
            steps.append(f"apply Writes.field {arg} (Projects.{op} {proof})")
            continue
        changes.append((op, name, tree))
        updates.append(f".{op} {key(name)} {rhs}")
        steps.append(f"apply Writes.write (Projects.{op} {proof})")
        if finish or resolve or indexed:
            continue
        if op == "assign":
            expressions[name][0] = rhs
        elif op in ("credit", "debit"):
            expressions[name][1 if op == "credit" else 2].append(rhs)
        else:
            raise ValueError(f"unsupported assignment {op}")
    yield f"""  refine ⟨{seq(updates)}, ?_, ?_⟩
  · unfold {method_ref}"""
    for step in steps:
        yield "    " + step
    yield "    exact Writes.nil"
    if indexed:
        yield from indexed.finish(method_ref, method, changes)
        return
    if resolve:
        yield from resolve(holes, constraints)
        return
    yield "  · intro guards h"
    for fact in facts:
        yield "    " + fact
    if facts:
        yield "    try dsimp at " + " ".join(f"pre{i}" for i in range(len(facts)))
    for i, name in enumerate(fields):
        yield f"    have eq{i} := h {key(name)}"
    eqs = " ".join("eq" + str(i) for i in range(len(fields)))
    if eqs:
        pure = ", Expr.eval, bind, Option.bind, pure, -Prod.forall, List.forall_mem_cons" if constrained else ""
        yield f"    simp [equation, Update.target, Equation.holds{pure}] at {eqs}"
    if holes:
        yield from project_sums(sums, cells, holes, fields, changes)
    if finish:
        yield from finish(fields, changes)
        return
    yield """    simp [spec,Contract.invariant,Invariant.holdsAt,Expr.eval,bind,Option.bind,pure] at inv post
    simp [Ordered,ordering,Order.holds,measure,Expr.eval,bind,Option.bind,pure]"""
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
        # Keep the post-invariant and measured expression in the same
        # coordinates. In particular, products involving an unknown value
        # must stay the same monomial on both sides of the proof.
        rewrite = f"    try simp only [{', '.join(replacements)}]"
        if any(base is None for base, _, _ in expressions.values()):
            yield rewrite + " at post"
        yield rewrite
    if constrained:
        yield f"    try simp only [Nat.mul_comm, Nat.add_comm] at {eqs} ⊢"
        # Avoid distributing large sums unless the intact products failed.
        yield "    all_goals try omega"
        yield f"    all_goals try simp only [{PRODUCTS}] at {eqs} ⊢"
    if quotients:
        atoms = {f"field{i}": f"ctx.read {key(name)}" for i, name in enumerate(fields)}
        for i in range(len(method["inputs"])):
            atoms[f"arg{i}"] = f"ctx.args[{i}]?.getD 0"
        yield "    all_goals first | " + tactics.arithmetic + " |"
        # Guards can specify both sides of a bound on a local quotient.
        # Normalize in the same coordinates as the target polynomial.
        premises = ["inv", *(f"pre{i}" for i in range(len(facts)))]
        for line in polynomial(quotients, atoms, premises):
            yield "      " + line
    else:
        yield "    all_goals " + tactics.arithmetic


def generate(raw, query, parsed, *, trust=None, order="nondecreasing"):
    tactics = Tactics(trust)
    if tactics.solver:
        yield "import Hence.Automation.Solver"
    d = parsed["ast"]["contract"]
    if not d["methods"] or not d["scalars"]:
        raise ValueError("expected at least one scalar and one method")
    sums = field_sums(d)
    if sums:
        yield "import Hence.DSL.Conservation"
    relations = bool(d.get("relations"))
    if relations:
        yield "import Hence.DSL.Property.Relation"
    ctor = parsed.get("constructor")
    module, claim, target = (("FactoryProperty", "Factory.Claim", "⟨⟨spec,[]⟩,ctor⟩")
                             if ctor else ("Property", "Claim", "⟨spec,[]⟩"))
    yield f"""import Hence.DSL.{module}
namespace Hence.ModelCertificate
open DSL DSL.Property
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
def source : List Nat := {seq(raw)}
def query : List Nat := {seq(query)}
def ordering : DSL.Property.Order := {direction(order)}
def measure : Expr := {term(expr(parsed["measure"]))}"""
    yield from model(d, ctor, closed=tactics.closed, indexed=relations)
    for j, m in enumerate(d["methods"]):
        yield from obligation(j, m, d["scalars"] + d["addresses"], tactics, sums=sums)
    cases = " | ".join("rfl" for _ in d["methods"])
    yield f"""theorem certified : {claim} source query ordering := by
  have total : ∀ s, Ordered measure s s ordering := by
    intro s
    simp [Ordered,ordering,Order.holds,measure,Expr.eval,bind,Option.bind,pure]
  refine ⟨{target},measure,parsed,by {tactics.closed},total,sound total ?_⟩
  intro m hm
  simp [spec] at hm
  rcases hm with {cases}"""
    for j in range(len(d["methods"])):
        yield f"  · exact check{j}"
    yield "end Hence.ModelCertificate"


def bind_claim(statement, *params):
    """Compare literal request parameters without reducing the parser or the semantics."""
    definitions = " ".join("ModelCertificate." + x for x in ("source", *params))
    return f"""by
  have checked : {statement} := by
    have h := ModelCertificate.certified
    unfold {definitions} at h
    unfold raw
    with_reducible exact h"""


def indexed_claim(query, order, init, runtime, binding):
    """Join the literal deployment with a source property for every indexed World history."""
    imports = "\nimport Hence.IR.Auto.Relation.Property\nimport Hence.DSL.Determinism"
    statement = f""" ∧
  ∃ d entry l name xs,
    IR.Auto.Relation.Installed raw d entry l name IR.Auto.Relation.capacity xs {list(init)} {list(runtime)} ∧
    IR.Auto.StorageMap d l ∧ DSL.Contract.Determined d entry ∧
    IR.Auto.Relation.Lifecycle.Factory d entry l name IR.Auto.Relation.capacity {list(init)} {list(runtime)} ∧
    ∃ e, (DSL.Property.Factory.parse raw {list(query)}).toOption = some e ∧
      IR.Auto.Relation.WorldProperty d l name IR.Auto.Relation.capacity {list(runtime)} e {direction(order)}"""
    witness = f"""{binding}
  have parsed : (DSL.Property.Factory.parse raw ModelCertificate.query).toOption =
      some ModelCertificate.measure := by decide +kernel
  obtain ⟨total, steps⟩ := ModelCertificate.certified.resolve Generated.verified.proof.source parsed
  exact ⟨checked, Generated.spec, Generated.ctor, Generated.layout, Generated.relationName,
    Generated.bindings, Generated.verified, Generated.storageMap, Generated.UniqueState.determined,
    IR.Auto.Relation.Lifecycle.factory Generated.verified Generated.storageMap Generated.transparent,
    ModelCertificate.measure, parsed, IR.Auto.Relation.worldHistories Generated.verified.proof.runtime
      Generated.storageMap Generated.transparent total steps⟩"""
    return imports, statement, witness


def certify(raw, query, abi, proof, package=None, *, trust=None, order="nondecreasing"):
    scopes = ["ModelCertificate"]
    if Tactics(trust).solver:
        run(ROOT, "build", "Hence.Automation.Solver")
    # Submit the requested formula independently of AST recovery and proof search.
    factory = any(x["type"] == "constructor" for x in abi)
    prop = "DSL.Property.Factory" if factory else "DSL.Property"
    parser = "DSL.Source.Factory.parse" if factory else "DSL.Source.parse"
    imports = "import Hence.DSL." + ("FactoryProperty" if factory else "Property")
    statement = f"{prop}.Claim raw {list(query)} {direction(order)}"
    binding = bind_claim(statement, "query", "ordering")
    witness = binding + "\n  exact checked"
    if package is not None:
        import auto_parameter
        import verify_auto
        scopes.append("Generated")
        data = verify_auto.parse(raw)
        if data["abi"] != abi or factory != ("constructor" in data):
            raise ValueError("property and bytecode parsers disagree on ABI")
        if data["ast"]["contract"].get("relations"):
            if not factory or not auto_parameter.batch(data) or trust not in (None, "native"):
                raise ValueError("indexed scalar properties need a batch constructor and strict or native replay")
            init, runtime, contract, _ = verify_auto.indexed_evidence(package, raw, data, trust)
            run(ROOT, "build", "Hence.IR.Auto.Relation.Property")
            extra, claim, witness = indexed_claim(query, order, init, runtime, binding)
            dependency = "relation-batch"
            imports += extra
            statement += claim
        else:
            init, runtime, contract, _ = verify_auto.linked_evidence(package, raw, data, trust)
            dependency, parser, deployment, fields = verify_auto.deployment(json.dumps(abi), auto_parameter.batch(data))
            run(ROOT, "build", "Hence.IR.Auto.WorldProperty")
            unique, determined = verify_auto.uniqueness(factory)
            imports += (f"\nimport Hence.IR.Auto.{dependency}\nimport Hence.IR.Auto.WorldProperty"
                        "\nimport Hence.DSL.Determinism")
            statement += f""" ∧
  {deployment} {list(init)} {list(runtime)} ∧ {unique} ∧
  ∃ e, ({prop}.parse raw {list(query)}).toOption = some e ∧
    IR.Auto.Durable l ∧
    IR.Auto.WorldProperty d l {list(runtime)} e {direction(order)} ∧
    ∀ s t, IR.Auto.Good d l s → IR.Auto.Runs {list(runtime)} l s t →
      IR.Auto.Good d l t ∧ DSL.Property.Ordered e (IR.Auto.state l s) (IR.Auto.state l t) {direction(order)}"""
            facts = ("ModelCertificate.certified.resolve Generated.verified.source parsed" if factory else
                     "Generated.verified.propertyFacts ModelCertificate.certified parsed")
            witness = f"""{binding}
  have parsed : ({prop}.parse raw ModelCertificate.query).toOption =
      some ModelCertificate.measure := by decide +kernel
  have stable : IR.Auto.Durable Generated.layout := by
    simp [IR.Auto.Durable, Generated.layout] <;> repeat' first | constructor | (intro a b same; rw [same])
  obtain ⟨total, steps⟩ := {facts}
  have rt := Generated.verified.runtime
  exact ⟨checked, Generated.spec, {fields}, Generated.verified, {determined},
    ModelCertificate.measure, parsed, stable, rt.worldHistories total steps,
    fun _ _ => rt.histories total steps⟩"""
        preamble, body = proof.split("namespace Hence.ModelCertificate", 1)
        proof = (imports + "\n" + preamble + contract.decode() + "\n" +
                 "namespace Hence.ModelCertificate" + body)
    profile = dependency if package is not None else ("factory" if factory else "model")
    return check_claim(raw, abi, proof, imports, parser, statement, witness, trust, scopes,
                       "property-" + profile)


def check_claim(raw, abi, proof, imports, parser, statement, witness, trust, scopes, inventory):
    """Reparse the literal source and check the requested theorem in a separate module."""
    expected = f"""{imports}
import Hence.DSL.Source.Json
namespace Hence.Request
set_option maxRecDepth 32000
def raw : List Nat := {list(raw)}
def Delivery : Prop := {statement}
def exportABI : IO Unit := match {parser} raw with
  | .error _ => throw (IO.userError "invalid DSL")
  | .ok p => IO.println ("ABI " ++ p.abiJson.compress)
#eval exportABI
end Hence.Request
"""
    binding = f"""import Expected
import Certificate
namespace Hence.Request
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
set_option pp.maxSteps 128
theorem delivered : Delivery := {witness}
#print axioms delivered
end Hence.Request
"""
    with TemporaryDirectory(dir=WORK) as tmp:
        return auto_trust.check({"Certificate.lean": proof, "abi.json": json.dumps(abi)},
                                Path(tmp), expected, binding, trust, scopes, inventory=inventory)


def prove(raw, query, out=None, package=None, *, trust=None, order="nondecreasing", check=False):
    output = auto_trust.ProofOutput(out, trust, check, "property")
    parsed = parse(raw, query)
    proof = "\n".join(generate(raw, query, parsed, trust=trust, order=order)) + "\n"
    output.compare(proof)
    report = certify(raw, query, parsed["abi"], proof, package, trust=trust, order=order)
    output.finish(proof, report)
    if package is not None:
        print(f"Proved for every finite run of the verified code in {package} including each World receipt with fixed storage and code addresses")
    d = parsed["ast"]["contract"]
    print(f"Proved  {d['name']} {ORDERS[order]} {query.decode()} "
          f"on every admitted transition, including reverts. Methods checked: {len(d['methods'])}.")
