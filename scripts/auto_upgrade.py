"""Check two deployments and an in-place storage upgrade in one replay."""
from dataclasses import dataclass
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_parameter
import verify_auto as checker
import auto_trust
from auto_trust import Tactics


@dataclass
class Artifact:
    raw: bytes
    abi: list
    creation: bytes
    runtime: bytes
    proof: str
    slots: dict
    batch: bool = False
    packing: tuple = ()

    @property
    def parameterized(self):
        return any(x["type"] == "constructor" for x in self.abi)

    @property
    def parser(self):
        return "DSL.Source.Factory.parse" if self.parameterized else "DSL.Source.parse"

    @property
    def introduction(self):
        return ".batch" if self.batch else ".parameter" if self.parameterized else ".fixed"

    @classmethod
    def read(cls, source, package, *, trust=None):
        raw = source.read_bytes()
        parsed = checker.parse(raw)
        init, runtime, proof, _ = checker.linked_evidence(package, raw, parsed, trust)
        image = checker.checked_image(package, parsed)
        return cls(raw, parsed["abi"], init, runtime, proof.decode(), image.slots,
                   auto_parameter.batch(parsed), image.packing)


def interface(a, b):
    flags = " ".join(str(x.parameterized).lower() for x in (a, b))
    return "FormalEVM.IR.Auto.Version", "ReplacementFor " + flags


def assemble(a, b, *, trust=None):
    if (set(a.packing) != set(b.packing)
            or any(a.slots[p.low] != b.slots.get(p.low) for p in a.packing)):
        raise ValueError("incompatible packed layout, a migration is required")
    tactics = Tactics(trust)
    # Both programs have their own declarations and layout. No equality is
    # assumed from matching field names or matching slot numbers.
    module, claim = interface(a, b)
    imports = {"import " + module, "import FormalEVM.DSL.Conservation"}
    if tactics.solver:
        imports.add("import FormalEVM.Automation.Solver")
    witness = f"""⟨Earlier.spec, Earlier.layout, Later.spec, Later.layout,
    {a.introduction} Earlier.verified, {b.introduction} Later.verified,
    stableEarlier, stableLater, compatible⟩"""
    code = []
    for name, item in (("Earlier", a), ("Later", b)):
        prefix, body = item.proof.split("namespace FormalEVM.Generated\n", 1)
        imports.update(line for line in prefix.splitlines() if line)
        code.append(f"namespace FormalEVM.{name}\n" +
                    body.replace("end FormalEVM.Generated", f"end FormalEVM.{name}"))
    fresh = sorted(set(b.slots.values()) - set(a.slots.values()))
    hints = "\n".join(f"  have free{k} := zero {k} (by unfold Allocated; {tactics.closed})" for k in fresh)
    facts = "".join(f", free{k}" for k in fresh)
    proof = f"""
namespace FormalEVM.AutoUpgrade
open DSL IR.Auto
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000
set_option linter.unusedSimpArgs false

theorem compatible : Compatible Earlier.spec Earlier.layout Later.spec Later.layout := by
  refine ⟨by unfold BankLayout; {tactics.closed}, ?_⟩
  intro s ready
  obtain ⟨⟨valid,inv⟩,zero⟩ := ready
  have slots : ∀ k ∈ occupied Earlier.layout, k ∈ occupied Later.layout := by {tactics.closed}
  have fields : ∀ p ∈ banks Earlier.layout, p ∈ banks Later.layout := by {tactics.closed}
""" + hints + f"""
  have retained : ∀ k ∈ Later.spec.fields, ∀ owner, state Later.layout s (.field k owner) =
      if k ∈ Earlier.spec.fields then state Earlier.layout s (.field k owner) else 0 := by
    simp [Earlier.spec,Later.spec,state,banks,Earlier.layout,Later.layout,List.lookup]
    repeat' constructor
    all_goals
      intro owner bound
      exact zero.fieldZero bound (by {tactics.closed}) (by {tactics.closed})
  -- Reuse the old support for an unchanged field, or the empty support for a new one.
  have liftTotal (k : String) (declared : k ∈ Later.spec.fields) (n : Nat)
      (old : if k ∈ Earlier.spec.fields then FieldTotal (state Earlier.layout s) k n else n = 0) :
      FieldTotal (state Later.layout s) k n := by
    by_cases prev : k ∈ Earlier.spec.fields
    · simpa only [FieldTotal, retained k declared, ite_eq_left prev] using old
    · simp only [ite_eq_right prev] at old
      simpa only [FieldTotal, retained k declared, ite_eq_right prev, old, empty] using FieldTotal.zero k
  simp [Earlier.spec,Contract.invariant,Ty.fits,Invariant.holdsAt,Expr.eval,state,Earlier.layout,
    List.lookup,bind,Option.bind,pure] at inv
  refine ⟨⟨⟨valid,?_⟩,?_⟩,?_,retained⟩
  · simp [Later.spec,Contract.invariant,Ty.fits,Invariant.holdsAt,Expr.eval,state,Later.layout,
      List.lookup,bind,Option.bind,pure{facts}]
    all_goals repeat' apply And.intro
    all_goals try
      refine liftTotal _ (by simp [Later.spec]) _ ?_
      simp [Earlier.spec,Earlier.layout,inv]
    all_goals first | assumption | {tactics.arithmetic}
  · exact fun k h => zero k (fun old => h (old.extend slots fields))
  · simp [Earlier.spec,Later.spec,state,Earlier.layout,Later.layout,List.lookup{facts}] <;> {tactics.arithmetic}

theorem stableEarlier : Durable Earlier.layout := by
  simp [Durable, Earlier.layout] <;> repeat' first | constructor | (intro a b same; rw [same])

theorem stableLater : Durable Later.layout := by
  simp [Durable, Later.layout] <;> repeat' first | constructor | (intro a b same; rw [same])

theorem verified : {claim} Earlier.source Earlier.creation Earlier.code
    Later.source Later.creation Later.code :=
  {witness}

end FormalEVM.AutoUpgrade
"""
    return "\n".join([*sorted(imports), "", *code, proof])


def certify(a, b, proof, *, trust=None):
    module, claim = interface(a, b)
    expected = f"""import {module}
import FormalEVM.DSL.Source.Json
namespace FormalEVM.Request
set_option maxRecDepth 32000
def firstSource : List Nat := {list(a.raw)}
def secondSource : List Nat := {list(b.raw)}
def Delivery : Prop :=
  IR.Auto.{claim} firstSource {list(a.creation)} {list(a.runtime)}
    secondSource {list(b.creation)} {list(b.runtime)}
#eval match {a.parser} firstSource, {b.parser} secondSource with
  | .ok x, .ok y => IO.println ("ABI [" ++ x.abiJson.compress ++ "," ++ y.abiJson.compress ++ "]")
  | _, _ => throw (IO.userError "invalid DSL")
end FormalEVM.Request
"""
    binding = """import Expected
import Certificate
namespace FormalEVM.Request
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem delivered : Delivery := AutoUpgrade.verified
#print axioms delivered
end FormalEVM.Request
"""
    with TemporaryDirectory(dir=checker.WORK) as tmp:
        return auto_trust.check({"Certificate.lean": proof, "abi.json": json.dumps([a.abi, b.abi])},
                                Path(tmp), expected, binding, trust, ("Earlier", "Later", "AutoUpgrade"))


def upgrade(old, first, new, second, out=None, *, trust=None):
    auto_trust.check_output(out, trust)
    a = Artifact.read(old, first, trust=trust)
    b = Artifact.read(new, second, trust=trust)
    imports = [interface(a, b)[0]]
    if Tactics(trust).solver:
        imports.append("FormalEVM.Automation.Solver")
    checker.run(checker.ROOT, "build", *imports)
    proof = assemble(a, b, trust=trust)
    print("Checking both code images and storage compatibility", flush=True)
    report = certify(a, b, proof, trust=trust)
    auto_trust.publish(out, proof, report)
    print("Proved in-place storage compatibility for all reachable states.")
    print("The switch of implementation and its authorization are outside this certificate.")
