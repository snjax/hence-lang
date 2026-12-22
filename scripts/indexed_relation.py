"""Derive indexed storage obligations for one binary DSL relation.

Run only the parsed method bodies. No account-book classifier, hard-coded
names, bytecode claim or hash-separation assumption enters this profile.
"""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from auto_spec import model, quote, seq
import auto_trust
import property_proof as props
from verify_fixed import ROOT, run

MODULE = "Hence.IR.Auto.RelationSource"
MAX_CAPACITY = 2**95 - 2


class Indexed:
    def __init__(self, name):
        self.name = name

    @staticmethod
    def intro(j, method_ref):
        yield f"""theorem entry{j if j is not None else "Init"} :
    Checked limitCount relationName {method_ref} := by
  intro ctx sender accepts"""

    def write(self, key, op, tree):
        _, name, x, y = key
        if name != self.name:
            raise ValueError("expected just one declared relation")
        if op not in ("assign", "debit"):
            raise ValueError("expected a bounded assignment or debit to an indexed relation")
        (a, pa), (b, pb) = props.project(x, {}), props.project(y, {})
        rhs, proof = props.project(tree, {})
        return (f".{op} (.relation {quote(name)} {a} {b}) {rhs}",
                f"apply Writes.relation {pa} {pb} (Projects.{op} {proof})")

    def finish(self, method_ref, method, changes):
        yield "  · intro b equations"
        cells = {k for _, k, _ in changes if isinstance(k, tuple)}
        if not cells:
            yield """    apply same
    funext r s
    apply equations.frame
    simp [relationName, Update.target]"""
            return
        if len(cells) > 1:
            raise ValueError("expected at most one indexed pair per path")
        _, name, x, y = next(iter(cells))
        a, b = (props.project(k, {})[0] for k in (x, y))
        # Derive bounds from the exact accepted input tuple, never a DSL cap.
        arity = len(method["inputs"])
        yield f"""    have arity : ctx.args.length = {arity} :=
      (eq_of_beq (Bool.and_eq_true_iff.mp accepts).1).symm
    generalize hs : ctx.args = args at arity accepts"""
        for i in range(arity):
            yield f"""    rcases args with _ | ⟨x{i},args⟩
    · simp at arity"""
        yield f"""    have rest : args = [] := by simpa using arity
    subst args
    simp [{method_ref}, Signature.accepts, Ty.fits] at accepts
    apply one (x := {a}) (y := {b})
    · simp [Addr,hs] at sender ⊢ <;> omega
    · simp [Addr,hs] at sender ⊢ <;> omega
    · intro r s _ _ off
      apply equations.frame
      simp [Update.target,relationName] at *
      exact fun hr hs => off hr.symm hs.symm
    · intro prior
      have next := equations (.relation {quote(name)} {a} {b})
      simp [equation, Equation.holds, Update.target, table, relationName, hs] at prior next ⊢
      omega"""


def generate(raw, data, name, cap, trust, *, scope="ModelCertificate", layout=None):
    d = data["ast"]["contract"]
    ctor = data.get("constructor")
    if d["relations"] != [name]:
        raise ValueError("expected exactly the named binary relation")
    if not 1 <= cap <= MAX_CAPACITY:
        raise ValueError(f"indexed relation capacity must be in 1..{MAX_CAPACITY}")
    target = "⟨⟨spec,[]⟩,ctor⟩" if ctor else "⟨spec,[]⟩"
    claim = "FactoryClaim" if ctor else "Claim"
    tactics = auto_trust.Tactics(trust)
    yield f"""import {MODULE}
namespace Hence.{scope}
open DSL DSL.Property IR.Auto.Relation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
def source : List Nat := {seq(raw)}
def relationName : String := {quote(name)}
def limitCount : Nat := {cap}"""
    yield from model(d, ctor, closed=tactics.closed, indexed=True)
    yield "def initEntry : Method := " + ("ctor" if ctor else "spec.initializer")
    indexed = Indexed(name)
    for j, method in [(None, ctor or dict(body=d["creation"], inputs=[])), *enumerate(d["methods"])]:
        yield from props.obligation(j, method, (), tactics, indexed=indexed)
    labels = ["Init", *range(len(d["methods"]))]
    cases = " | ".join("rfl" for _ in labels)
    yield f"""theorem certified : IR.Auto.Relation.{claim} source relationName limitCount := by
  refine ⟨{target}, parsed, verified (by decide +kernel) (by decide +kernel) ?_⟩
  change ∀ m ∈ initEntry :: spec.methods, Checked limitCount relationName m
  intro m hm
  simp only [spec,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with {cases}"""
    for j in labels:
        yield f"  · exact entry{j}"
    if layout is not None:
        yield f"def layout : IR.Auto.Layout := {layout}"
    yield f"end Hence.{scope}"


def prove(raw, name, cap, out, *, check=False, trust=None):
    output = auto_trust.ProofOutput(out, trust, check, "indexed relation")
    if not 0 < len(raw) <= 16384:
        raise ValueError("expected 1..16384 source bytes")
    quote(name)
    if cap is None:
        cap = MAX_CAPACITY
    if not 1 <= cap <= MAX_CAPACITY:
        raise ValueError(f"indexed relation capacity must be in 1..{MAX_CAPACITY}")
    props.WORK.mkdir(exist_ok=True)
    run(ROOT, "build", MODULE, "Hence.IR.Auto.Export")
    with TemporaryDirectory(dir=props.WORK) as tmp:
        path = Path(tmp) / "source.hence"
        path.write_bytes(raw)
        data = json.loads(run(ROOT, "env", "lean", "--run", "scripts/Auto.lean", str(path)))
    proof = "\n".join(generate(raw, data, name, cap, trust)) + "\n"
    output.compare(proof)
    claim, parser, profile = (("FactoryClaim", "DSL.Source.Factory.parse", "factory")
                              if "constructor" in data else ("Claim", "DSL.Source.parse", "model"))
    statement = f"IR.Auto.Relation.{claim} raw {quote(name)} {cap}"
    witness = props.bind_claim(statement, "relationName", "limitCount") + "\n  exact checked"
    report = props.check_claim(raw, data["abi"], proof, f"import {MODULE}", parser, statement,
                               witness, trust, ("ModelCertificate",), "indexed-" + profile)
    output.finish(proof, report)
    print(f"Proved indexed relation {name} for every admitted source transition. "
          f"Only a first positive value for a new right key can exhaust the {cap} permanent IDs. "
          "Storage representation only. No bytecode claim.")
