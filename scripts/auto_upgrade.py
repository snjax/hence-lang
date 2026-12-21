"""Check two deployments and their storage upgrade in one replay."""
from dataclasses import dataclass, field
import json
from pathlib import Path
import sys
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
    contract: dict | None = None
    wide: dict = field(default_factory=dict)
    derived: dict = field(default_factory=dict)
    banks: tuple = ()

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
                   auto_parameter.batch(parsed), image.packing, parsed["ast"]["contract"], image.wide,
                   image.derived, image.banks)


def differences(a, b, *, keep_abi=False, keep_behavior=False):
    """Explanations for a failed replay. The Lean theorem decides acceptance."""
    if not (keep_abi or keep_behavior):
        return
    for entry in a.abi:
        if entry["type"] != "constructor" and entry not in b.abi:
            yield f"removed or changed ABI {entry['type']} {entry['name']}"
    if not keep_behavior or a.contract is None or b.contract is None:
        return
    if a.contract["transient"] != b.contract["transient"]:
        yield "changed reentrancy policy"
    for i, inv in enumerate(a.contract["invariants"], 1):
        if inv not in b.contract["invariants"]:
            yield f"removed or changed invariant #{i}"
    methods = {m["name"]: m for m in b.contract["methods"]}
    for method in a.contract["methods"]:
        name = method["name"]
        if name in methods and any(method[k] != methods[name][k] for k in ("body", "result")):
            yield f"changed DSL body or result of {name}"


def interface(a, b, *, keep_abi=False, keep_behavior=False, migrate_layout=False, expected=False):
    flags = " ".join(str(x.parameterized).lower() for x in (a, b))
    if migrate_layout:
        import auto_recode
        params = auto_recode.request(a, b) if expected else "Earlier.layout Later.layout migration"
        abi = str(keep_abi or keep_behavior).lower()
        return "Hence.IR.Auto.Recode", f"MigratedVersion {params} {abi} {str(keep_behavior).lower()} {flags}"
    if keep_abi or keep_behavior:
        return "Hence.IR.Auto.Retention", f"RetainedVersion {str(keep_behavior).lower()} {flags}"
    return "Hence.IR.Auto.Version", "ReplacementFor " + flags


def assemble(a, b, *, trust=None, keep_abi=False, keep_behavior=False, migrate_layout=False):
    if not migrate_layout and (set(a.packing) != set(b.packing)
            or any(a.slots[p.low] != b.slots.get(p.low) for p in a.packing)):
        raise ValueError("incompatible packed layout, a migration is required")
    tactics = Tactics(trust)
    # Both programs have their own declarations and layout. No equality is
    # assumed from matching field names or matching slot numbers.
    module, claim = interface(a, b, keep_abi=keep_abi, keep_behavior=keep_behavior,
                              migrate_layout=migrate_layout)
    imports = {"import " + module, "import Hence.DSL.Conservation"}
    if tactics.solver:
        imports.add("import Hence.Automation.Solver")
    extra = ""
    header = ""
    if keep_abi or keep_behavior:
        header = f"""by
  have abi : Retention.KeepsABI ⟨Earlier.spec,[]⟩ ⟨Later.spec,[]⟩ :=
    Retention.KeepsABI.checked (by {tactics.closed})
  exact """
        steps = (f"fun _ => Retention.KeepsBehavior.checked abi (by {tactics.closed})"
                 if keep_behavior else "by intro h; contradiction")
        abi = "fun _ => abi" if migrate_layout else "abi"
        extra = f", {abi}, {steps}"
    elif migrate_layout:
        extra = ", by intro h; contradiction, by intro h; contradiction"
    if migrate_layout:
        import auto_recode
        args = "Earlier.spec, Later.spec"
        evidence = "Earlier.storageMap, Later.storageMap"
        compatibility = auto_recode.proof(a, b, tactics)
    else:
        args = "Earlier.spec, Earlier.layout, Later.spec, Later.layout"
        evidence = "stableEarlier, stableLater"
        compatibility = in_place(a, b, tactics)
    witness = f"""{header}⟨{args},
    {a.introduction} Earlier.verified, {b.introduction} Later.verified,
    {evidence}, compatible{extra}⟩"""
    code = []
    for name, item in (("Earlier", a), ("Later", b)):
        prefix, body = item.proof.split("namespace Hence.Generated\n", 1)
        imports.update(line for line in prefix.splitlines() if line)
        code.append(f"namespace Hence.{name}\n" +
                    body.replace("end Hence.Generated", f"end Hence.{name}"))
    proof = f"""
namespace Hence.AutoUpgrade
open DSL IR.Auto
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000
set_option linter.unusedSimpArgs false

{compatibility}
theorem verified : {claim} Earlier.source Earlier.creation Earlier.code
    Later.source Later.creation Later.code :=
  {witness}

end Hence.AutoUpgrade
"""
    return "\n".join([*sorted(imports), "", *code, proof])


def in_place(a, b, tactics):
    fresh = sorted((set(b.slots.values()) | set(b.wide.values())) -
                   (set(a.slots.values()) | set(a.wide.values())))
    hints = "\n".join(f"  have free{k} := zero {k} (by unfold Allocated; {tactics.closed})" for k in fresh)
    facts = "".join(f", free{k}" for k in fresh)
    return f"""theorem compatible : Compatible Earlier.spec Earlier.layout Later.spec Later.layout := by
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
"""


def certify(a, b, proof, *, trust=None, keep_abi=False, keep_behavior=False, migrate_layout=False):
    module, claim = interface(a, b, keep_abi=keep_abi, keep_behavior=keep_behavior,
                              migrate_layout=migrate_layout, expected=True)
    scope = "open EVM\n" if migrate_layout else ""
    expected = f"""import {module}
import Hence.DSL.Source.Json
namespace Hence.Request
{scope}set_option maxRecDepth 32000
def firstSource : List Nat := {list(a.raw)}
def secondSource : List Nat := {list(b.raw)}
def Delivery : Prop :=
  IR.Auto.{claim} firstSource {list(a.creation)} {list(a.runtime)}
    secondSource {list(b.creation)} {list(b.runtime)}
#eval match {a.parser} firstSource, {b.parser} secondSource with
  | .ok x, .ok y => IO.println ("ABI [" ++ x.abiJson.compress ++ "," ++ y.abiJson.compress ++ "]")
  | _, _ => throw (IO.userError "invalid DSL")
end Hence.Request
"""
    binding = """import Expected
import Certificate
namespace Hence.Request
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem delivered : Delivery := AutoUpgrade.verified
#print axioms delivered
end Hence.Request
"""
    with TemporaryDirectory(dir=checker.WORK) as tmp:
        return auto_trust.check({"Certificate.lean": proof, "abi.json": json.dumps([a.abi, b.abi])},
                                Path(tmp), expected, binding, trust, ("Earlier", "Later", "AutoUpgrade"))


def upgrade(old, first, new, second, out=None, *, trust=None, keep_abi=False, keep_behavior=False, migrate_layout=False):
    auto_trust.check_output(out, trust)
    a = Artifact.read(old, first, trust=trust)
    b = Artifact.read(new, second, trust=trust)
    policy = dict(keep_abi=keep_abi, keep_behavior=keep_behavior, migrate_layout=migrate_layout)
    imports = [interface(a, b, **policy)[0]]
    if Tactics(trust).solver:
        imports.append("Hence.Automation.Solver")
    checker.dependencies(*imports)
    proof = assemble(a, b, trust=trust, **policy)
    print("Checking both code images and storage compatibility", flush=True)
    try:
        report = certify(a, b, proof, trust=trust, **policy)
    except SystemExit:
        for difference in differences(a, b, keep_abi=keep_abi, keep_behavior=keep_behavior):
            print(f"upgrade: {difference}", file=sys.stderr)
        raise
    auto_trust.publish(out, proof, report)
    if migrate_layout:
        print("Proved the snapshot migration for every admissible state of the earlier layout.")
        print("This certificate covers the storage transform only. It does not execute migration bytecode.")
    else:
        print("Proved in-place storage compatibility for all reachable states.")
    if keep_abi or keep_behavior:
        print("Proved retention of the runtime ABI, events and errors.")
    if keep_behavior:
        print("Proved equal DSL plans for prior methods on the same inputs and replies.")
    print("The switch of implementation and its authorization are outside this certificate.")
