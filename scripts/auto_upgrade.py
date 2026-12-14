"""Check two scalar deployments and an in-place storage upgrade in one replay."""
from dataclasses import dataclass
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_parameter
import verify_auto as checker
from verify import replay


@dataclass
class Artifact:
    raw: bytes
    abi: list
    creation: bytes
    runtime: bytes
    proof: str
    slots: dict
    batch: bool = False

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
    def read(cls, source, package):
        raw = source.read_bytes()
        parsed = checker.parse(raw)
        init, runtime, proof, _ = checker.evidence(package, raw, parsed)
        slots = checker.checked_image(package, parsed).slots
        return cls(raw, parsed["abi"], init, runtime, proof.decode(), slots, auto_parameter.batch(parsed))


def interface(a, b):
    flags = " ".join(str(x.parameterized).lower() for x in (a, b))
    return "FormalEVM.IR.Auto.Version", "ReplacementFor " + flags


def assemble(a, b):
    # Both programs have their own declarations and layout. No equality is
    # assumed from matching field names or matching slot numbers.
    module, claim = interface(a, b)
    imports = {"import " + module}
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
    hints = "\n".join(f"  have free{k} := zero {k} (by decide +kernel)" for k in fresh)
    facts = "".join(f", free{k}" for k in fresh)
    proof = """
namespace FormalEVM.AutoUpgrade
open DSL IR.Auto
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000
set_option linter.unusedSimpArgs false

theorem compatible : Compatible Earlier.spec Earlier.layout Later.spec Later.layout := by
  refine ⟨by decide +kernel, ?_⟩
  intro s ready
  obtain ⟨⟨valid,inv⟩,zero⟩ := ready
  have subset : ∀ k ∈ occupied Earlier.layout, k ∈ occupied Later.layout := by decide +kernel
""" + hints + f"""
  simp [Earlier.spec,Contract.invariant,Ty.fits,Invariant.holdsAt,Expr.eval,state,Earlier.layout,
    List.lookup,bind,Option.bind,pure] at inv
  refine ⟨⟨⟨valid,?_⟩,?_⟩,?_⟩
  · simp [Later.spec,Contract.invariant,Ty.fits,Invariant.holdsAt,Expr.eval,state,Later.layout,
      List.lookup,bind,Option.bind,pure{facts}] <;> omega
  · exact fun k h => zero k (fun old => h (subset _ old))
  · simp [Earlier.spec,Later.spec,state,Earlier.layout,Later.layout,List.lookup{facts}] <;> omega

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


def certify(a, b, proof):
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
        replay({"Certificate.lean": proof, "abi.json": json.dumps([a.abi, b.abi])},
               Path(tmp), expected, binding)


def upgrade(old, first, new, second, out=None):
    if out is not None and (out.exists() or out.is_symlink()):
        raise FileExistsError(out)
    a, b = Artifact.read(old, first), Artifact.read(new, second)
    checker.run(checker.ROOT, "build", interface(a, b)[0])
    proof = assemble(a, b)
    print("Checking both code images and storage compatibility", flush=True)
    certify(a, b, proof)
    if out is not None:
        out.parent.mkdir(parents=True, exist_ok=True)
        with out.open("x") as f:
            f.write(proof)
    print("Proved in-place storage compatibility for all reachable states.")
    print("The switch of implementation and its authorization are outside this certificate.")
