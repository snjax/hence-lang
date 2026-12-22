"""Untrusted proof search for non-dilution of a pair of DSL scalars."""
from auto_spec import model, quote, seq
import auto_trust
from property_proof import ROOT, bind_claim, check_claim, field_sums, obligation, parse, project, run
from auto_trust import Tactics


def finish(fields, changes):
    asset, shares = fields
    updates = [(op, k, expr) for op, k, expr in changes if k in fields]
    yield "    unfold Ratio.Holds"
    if not updates:
        for i, name in enumerate(fields):
            k = f"(.scalar {quote(name)})"
            yield f"    have fixed{i} : b {k} = ctx.read {k} := by omega"
        yield "    rw [fixed0,fixed1]; exact Ratio.refl _ _"
        return
    if (len(updates) != 2 or {k for _, k, _ in updates} != set(fields)
            or len({op for op, _, _ in updates}) != 1):
        raise ValueError("expected one change to each side of the ratio")
    op = updates[0][0]
    if op not in ("credit", "debit"):
        raise ValueError("expected simultaneous credits or debits")
    amounts = {k: v for _, k, v in updates}
    # Recover the ceil/floor bound from the desugared min/max expression.
    # The final arithmetic proof checks the direction and both operands.
    for i, tree in enumerate(amounts.values()):
        if tree[0] != "div":
            continue
        num, den = tree[1:]
        d = project(den, {})[0]
        if num[0] == "sub" and num[2] == ("lit", 1) and num[1][0] == "add" and num[1][2] == den:
            x = project(num[1][1], {})[0]
            yield f"    have band{i} := Ratio.upper (x := {x}) (d := {d}) (by omega)"
        else:
            yield f"    have band{i} := Nat.div_mul_le_self {project(num, {})[0]} {d}"
    n, q = (project(amounts[k], {})[0] for k in (shares, asset))
    lemma = "mint" if op == "credit" else "burn"
    if op == "credit" and amounts[shares][0] == "div":
        # When the input determines minted shares, zero supply can force
        # the quotient to vanish even without an explicit supply guard.
        k = f"(.scalar {quote(shares)})"
        yield f"""    by_cases zeroShares : ctx.read {k} = 0
    · have closed : b {k} = 0 := by
        simp [zeroShares] at eq1
        omega
      simp [Ratio.Safe, zeroShares, closed]"""
    yield f"    apply Ratio.{lemma} (n := {n}) (q := {q})"
    yield "    all_goals first | omega | ((try simp only [Nat.mul_comm] at *); omega)"


def check_policy(trust):
    if trust not in (None, "native"):
        raise ValueError("--nondecreasing-ratio supports strict or native replay")


def generate(raw, d, asset, shares, *, trust=None):
    check_policy(trust)
    tactics = Tactics(trust)
    sums = field_sums(d)
    if sums:
        yield "import Hence.DSL.Conservation"
    relation = f"Ratio.Holds {quote(asset)} {quote(shares)}"
    yield f"""import Hence.DSL.Property.Ratio
namespace Hence.ModelCertificate
open DSL DSL.Property
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
def source : List Nat := {seq(raw)}"""
    yield from model(d, closed=tactics.closed)
    for j, method in enumerate(d["methods"]):
        yield from obligation(j, method, (asset, shares), tactics,
                              relation=relation, finish=finish, sums=sums)
    cases = " | ".join("rfl" for _ in d["methods"])
    yield f"""theorem certified : Ratio.Claim source {quote(asset)} {quote(shares)} := by
  apply Ratio.prove parsed (by {tactics.closed})
  intro m hm
  simp [spec] at hm
  rcases hm with {cases}"""
    for j in range(len(d["methods"])):
        yield f"  · exact check{j}"
    yield "end Hence.ModelCertificate"


def certify(raw, asset, shares, abi, proof, package=None, *, trust=None):
    check_policy(trust)
    # Construct the expected type from the caller's literal inputs independently
    # of the guessed division bounds, model witness and generated code proof.
    names = f"{quote(asset)} {quote(shares)}"
    statement = f"DSL.Property.Ratio.Claim raw {names}"
    imports = "import Hence.DSL.Property.Ratio"
    scopes = ["ModelCertificate"]
    binding = bind_claim(statement)
    witness = binding + "\n  exact checked"
    if package is not None:
        import verify_auto
        data = verify_auto.parse(raw)
        if data["abi"] != abi or "constructor" in data:
            raise ValueError("property and bytecode parsers disagree on ABI")
        init, runtime, contract, _ = verify_auto.linked_evidence(package, raw, data, trust)
        run(ROOT, "build", "Hence.IR.Auto.WorldProperty")
        scopes.append("Generated")
        unique, determined = verify_auto.uniqueness(False)
        imports += "\nimport Hence.IR.Auto.WorldProperty\nimport Hence.DSL.Determinism"
        rel = f"DSL.Property.Ratio.Holds {names}"
        statement += f""" ∧
  ∃ d l xs, IR.Auto.Verified raw d l xs {list(init)} {list(runtime)} ∧ {unique} ∧ IR.Auto.Durable l ∧
    IR.Auto.WorldRelation d l {list(runtime)} ({rel}) ∧
    ∀ s t, IR.Auto.Good d l s → IR.Auto.Runs {list(runtime)} l s t →
      IR.Auto.Good d l t ∧ {rel} (IR.Auto.state l s) (IR.Auto.state l t)"""
        witness = f"""{binding}
  have stable : IR.Auto.Durable Generated.layout := by
    simp [IR.Auto.Durable, Generated.layout] <;> repeat' first | constructor | (intro a b same; rw [same])
  have proved := ModelCertificate.certified.resolve Generated.verified.source
  have rt := Generated.verified.runtime
  refine ⟨checked, Generated.spec, Generated.layout, Generated.assignments,
    Generated.verified, {determined}, stable, rt.worldRelation (rel := {rel})
      (fun h k => DSL.Property.Ratio.trans h k) proved, ?_⟩
  intro s t ok calls
  have h := rt.sourceHistory ok calls
  exact ⟨h.1, proved _ _ h.2⟩"""
        preamble, body = proof.split("namespace Hence.ModelCertificate", 1)
        proof = (imports + "\n" + preamble + contract.decode() + "\n" +
                 "namespace Hence.ModelCertificate" + body)
    return check_claim(raw, abi, proof, imports, "DSL.Source.parse", statement, witness, trust, scopes,
                       "property-ratio" + ("-linked" if package is not None else ""))


def prove(raw, asset, shares, out=None, package=None, *, trust=None, check=False):
    check_policy(trust)
    output = auto_trust.ProofOutput(out, trust, check, "property")
    quote(asset)
    quote(shares)
    if asset == shares:
        raise ValueError("the ratio requires two distinct UInt fields")
    parsed = parse(raw, asset.encode())
    if "constructor" in parsed:
        raise ValueError("ratio proofs currently require a contract without constructor arguments")
    d = parsed["ast"]["contract"]
    if not d["methods"] or not {asset, shares}.issubset(d["scalars"]):
        raise ValueError("expected two declared UInt fields and at least one method")
    run(ROOT, "build", "Hence.DSL.Property.Ratio")
    proof = "\n".join(generate(raw, d, asset, shares, trust=trust)) + "\n"
    output.compare(proof)
    report = certify(raw, asset, shares, parsed["abi"], proof, package, trust=trust)
    output.finish(proof, report)
    print(f"Proved {d['name']} {asset}/{shares} cannot decrease while {shares} is positive "
          f"and zero {shares} is terminal. Methods checked: {len(d['methods'])}.")
    if package is not None:
        print(f"Verified {package} over finite runs and each World receipt with fixed storage and code addresses.")
