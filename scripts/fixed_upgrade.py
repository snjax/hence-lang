"""Compose two verified Fixed images with an append-only or exact layout proof."""
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import auto_trust
import fixed_views as views

MODULES = ("IR.Auto.Batch.Migration", "IR.Auto.Batch.Extension")
BEHAVIOR = ("IR.Auto.Batch.Behavior",)
ADDRESS = ("IR.Auto.Batch.AddressMigration",)
VERSIONS = ("Earlier", "Later")


def scope(items, versions, modules):
    """Use the same sources as the per-image replay. Scope them independently
    so two versions can have identical contract, method and event names."""
    imports = dict.fromkeys("import FormalEVM." + m for m in (*views.MODULES, *modules))
    parts, proofs, specs, names, abi = [], [], [], [], []
    for version, (source, name, files) in zip(versions, items, strict=True):
        remote = "assumptions.json" in files
        if remote:
            imports.update(dict.fromkeys("import FormalEVM." + m for m in views.MIXED))
        total = "TotalWithPeers" if remote else "Total"
        program = []
        for line in source.splitlines():
            if re.fullmatch(r"import [a-zA-Z_][a-zA-Z_0-9.]*", line):
                imports[line] = None
            else:
                program.append(line)
        parts.extend((f"namespace {version}DSL", *program, f"end {version}DSL"))
        ns = version+"DSL."+name
        names.append(ns)
        extra = views.address_modules(source)
        imports.update(dict.fromkeys("import FormalEVM." + m for m in extra))
        parts.append(views.declarations(ns, address=bool(extra)).replace("FormalEVM.FixedRequest", "FormalEVM."+version))
        extra, proof = views.certificate_parts(files["Certificate.lean"])
        imports.update(dict.fromkeys(extra.splitlines()))
        proofs.append(proof.replace("FormalEVM.FixedRequest", "FormalEVM."+version)
                      .replace("_root_."+name+".", "_root_."+ns+"."))
        abi.append(json.loads(files["abi.json"]))
        boot, code = (list(bytes.fromhex(files[k+".hex"])) for k in ("creation", "runtime"))
        specs.append((version, ns, boot, code, total))
    return imports, parts, proofs, specs, names, abi


# Pin the extra claim in the independent verifier input. Both interfaces are
# reconstructed from scoped DSL declarations, never proposed by the packages.
ABI_CLAIM = "Timed.KeepsABI Earlier.abi Later.abi ∧\n    "
ABI_PROOF = """
theorem abiPreserved : Timed.KeepsABI Earlier.abi Later.abi := by
  refine Timed.KeepsABI.checked ?_ ?_ ?_ ?_
  · first | decide +kernel | fail "invalid earlier ABI or duplicate signature"
  · first | decide +kernel | fail "invalid later ABI or duplicate signature"
  · first | decide +kernel | fail "published method removed or changed (signature, outputs or view)"
  · first | decide +kernel | fail "published event removed or changed (signature or indexed fields)"
"""


def behavior(old, new, *, address=False):
    # Pin the projection and the two observable method sets in Expected.
    # They are independent of method indices in a compiler proposal.
    projection = f"""def projectState (b : _root_.{new}.State) : _root_.{old}.State :=
  {"project_address_record" if address else "project_record"} b to _root_.{old}.State
"""
    stored = "Later.slots b" if address else "(Later.slots b).take previous.length"
    relation = f"Timed.KeepsBehavior projectState _root_.{old}.methods _root_.{new}.methods"
    claim = f"""(∀ a, projectState (migrate a) = a) ∧
    (∀ b, Earlier.slots (projectState b) = {stored}) ∧
    {relation} ∧
    """
    proof = f"""
theorem behaviorPreserved : {relation} := by
  verify_fixed_behavior

"""
    return projection, claim, proof, "(fun _ => rfl), (fun _ => rfl), behaviorPreserved, "


def assemble(items, trust, *, keep_abi=False, keep_behavior=False):
    address, other = (bool(views.address_modules(src)) for src, _, _ in items)
    if address != other:
        raise SystemExit("Fixed upgrades require the same address-table profile on both sides")
    modules = MODULES + (BEHAVIOR if keep_behavior else ()) + (ADDRESS if address else ())
    imports, parts, proofs, specs, names, abi = scope(items, VERSIONS, modules)
    keep_abi = keep_abi or keep_behavior
    projection, claim, behavior_proof, witness = (
        behavior(*names, address=address) if keep_behavior else ("", "", "", ""))
    specifications = []
    for version, ns, boot, code, total in specs:
        suffix = version[0]
        specifications.append(f"""
    Timed.Certified {boot} {code} p{suffix} _root_.{ns}.init {version}.slots inv{suffix}
      router{suffix} {version}.events _root_.{ns}.methods gs{suffix} (Views.ready {version}.slots inv{suffix}) ∧
    Timed.{total} {boot} {code} p{suffix} _root_.{ns}.init {version}.slots inv{suffix}
      router{suffix} _root_.{ns}.methods gs{suffix} (Views.ready {version}.slots inv{suffix}) ∧
    (∀ a, inv{suffix} a → {version}.condition a) ∧""")
    old, new = names
    remote = specs[-1][-1] == "TotalWithPeers"
    continuation, resume = (("ContinueWithPeers", "resumeWithPeers Later.certified") if remote else
                            ("Continue", "resume Later.certified (by decide +kernel)"))
    if address:
        extend, columns, relation = "extend_address_record", "address_names", "AddressMigration"
        resume = "extension." + resume
        compatible = """  refine ⟨rfl, ?_, fun _ => rfl, ?_⟩
  · intro a
    simp [Earlier.slots, Earlier.scalarSlots, previous, modulus]
  · rw [Earlier.safe_eq, Later.safe_eq]
    intro a _ good
    exact good"""
    else:
        extend, columns, relation = "extend_record", "field_names", "Extension"
        arithmetic = auto_trust.Tactics(trust).arithmetic
        compatible = f"""  refine ⟨rfl, fun _ => ⟨rfl, rfl, by change previous.length ≤ modulus; decide⟩, fun _ => rfl, ?_⟩
  intro a bounds good
  simp [Earlier.Safe, Earlier.condition, Later.Safe, Later.condition,
    Surface.Narrow, Earlier.fields, Later.fields, Surface.scalar, Surface.array,
    Atom.accepts, List.range_succ, List.range_zero, FrameProof.Words,
    Earlier.slots, modulus, migrate] at bounds good ⊢
  repeat' apply And.intro
  all_goals first | assumption | exact True.intro | {arithmetic}"""
    inputs = f"""
namespace FormalEVM.Request
open IR.Auto IR.Auto.Batch
set_option maxRecDepth 64000
def migrate (a : _root_.{old}.State) : _root_.{new}.State :=
  {extend} a to _root_.{new}.State
{projection}def previous := {columns} _root_.{old}.State
def current := {columns} _root_.{new}.State
def Delivery : Prop :=
  ∃ pE invE routerE gsE pL invL routerL gsL,{"".join(specifications)}
    {ABI_CLAIM if keep_abi else ""}{claim}Timed.{relation} previous current Earlier.slots Later.slots invE invL migrate ∧
    Timed.{continuation} Earlier.slots Later.slots invE invL migrate {code}
      routerL _root_.{new}.methods gsL
#eval IO.println ("ABI " ++ (Lean.toJson [Earlier.abi.json, Later.abi.json]).compress)
end FormalEVM.Request
"""
    link = f"""
namespace FormalEVM.FixedUpgrade
open EVM IR.Auto IR.Auto.Batch DSL.Fixed Request
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem compatible : Timed.{relation} previous current Earlier.slots Later.slots
    Earlier.Safe Later.Safe migrate := by
{compatible}

{ABI_PROOF if keep_abi else ""}{behavior_proof}theorem verified : Delivery :=
  ⟨_, _, _, _, _, _, _, _, Earlier.certified, Earlier.total, fun _ h => h.2,
    Later.certified, Later.total, fun _ h => h.2, {"abiPreserved, " if keep_abi else ""}{witness}compatible,
    compatible.{resume}⟩
end FormalEVM.FixedUpgrade
"""
    expected = "\n".join([*imports, *parts, inputs])
    proof = "\n".join([*proofs, link])
    binding = """
namespace FormalEVM.Request
set_option maxRecDepth 64000
theorem delivered : Delivery := FixedUpgrade.verified
#print axioms delivered
end FormalEVM.Request
"""
    return json.dumps(abi), expected, proof, binding


def certify(items, trust, out, *, keep_abi=False, keep_behavior=False):
    abi, expected, proof, binding = assemble(items, trust, keep_abi=keep_abi, keep_behavior=keep_behavior)
    files = {"Certificate.lean": "import Expected\n"+proof, "abi.json": abi}
    with TemporaryDirectory() as folder:
        audit = auto_trust.check(files, Path(folder), expected,
                                 "import Expected\nimport Certificate\n"+binding,
                                 trust, (*VERSIONS, "FixedUpgrade"))
    auto_trust.publish(out, expected+proof+binding, audit)


def upgrade(old, first, new, second, out=None, *, trust=None, keep_abi=False, keep_behavior=False):
    auto_trust.check_output(out, trust)
    modules = MODULES + (BEHAVIOR if keep_behavior else ())
    items = checked_sources(VERSIONS, (old, new), (first, second), trust)
    if views.address_modules(items[0][0]):
        modules += ADDRESS
    views.fixed._lake("build", *("FormalEVM."+m for m in modules))
    certify(items, trust, out, keep_abi=keep_abi, keep_behavior=keep_behavior)
    qualifier = "supported " if "assumptions.json" in items[-1][2] else ""
    print(f"Checked both Fixed images, unchanged storage and {qualifier}direct histories after replacement.")
    if keep_abi or keep_behavior:
        print("Preserved all published methods, return types, view flags and indexed event fields.")
    if keep_behavior:
        print("Verified old DSL methods on the old slot prefix for each identical request and transcript.")
        print("The comparison covers outputs, logs and failures. Gas and peer availability may change.")


def checked_sources(labels, sources, packages, trust):
    """Pin source bytes once, regenerate every package and use the regenerated data."""
    items = []
    with TemporaryDirectory() as folder:
        for label, path, bundle in zip(labels, sources, packages):
            source = Path(folder) / label / path.name
            source.parent.mkdir()
            source.write_bytes(path.read_bytes())
            files = views.run("verify", source, bundle, trust)
            items.append((source.read_text(), path.stem, files))
    return items
