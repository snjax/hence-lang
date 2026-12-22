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
PAIRS = ("IR.Auto.Batch.PairExtension", "IR.Auto.Batch.PairUpgradeHistory")
PAIR_SCOPE = ("IR.Auto.Batch.PairUpgradeScope",)
VERSIONS = ("Earlier", "Later")


def uses_errors(source):
    return bool(re.search(r"\berror\b", source))


def scoped_abi(source, name, version):
    # Read declarations from the trusted DSL, never from a proposed ABI.
    # Keep the original certificate text when no errors are declared.
    return views.abi_expression(name, version + ".") if uses_errors(source) else version + ".abi.json"


def scope(items, versions, modules):
    """Use the same sources as the per-image replay. Scope them independently
    so two versions can have identical contract, method and event names."""
    imports = dict.fromkeys("import Hence." + m for m in (*views.MODULES, *modules))
    parts, proofs, specs, names, abi = [], [], [], [], []
    for version, (source, name, files) in zip(versions, items, strict=True):
        remote = "assumptions.json" in files
        if remote or uses_errors(source):
            imports.update(dict.fromkeys("import Hence." + m for m in views.MIXED))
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
        imports.update(dict.fromkeys("import Hence." + m for m in extra))
        layout = views.declarations(ns, address=bool(extra), pairs=views.pair_layout(source))
        parts.append(layout.replace("Hence.FixedRequest", "Hence."+version))
        extra, proof = views.certificate_parts(files["Certificate.lean"])
        imports.update(dict.fromkeys(extra.splitlines()))
        proofs.append(proof.replace("Hence.FixedRequest", "Hence."+version)
                      .replace("_root_."+name+".", "_root_."+ns+".")
                      .replace(f"declared_errors {name}\n", f"declared_errors {ns}\n"))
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


def error_abi(earlier, later):
    # Derive both catalogues from the named source modules, not the reachable
    # REVERTs in the proposed code. Even unused declarations are published.
    relation = f"Timed.KeepsErrors (declared_errors {earlier}) (declared_errors {later})"
    proof = f"""
theorem errorsPreserved : {relation} := by
  refine Timed.KeepsErrors.checked ?_ ?_ ?_
  · first | decide +kernel | fail "invalid earlier error ABI or conflicting selector"
  · first | decide +kernel | fail "invalid later error ABI or conflicting selector"
  · first | decide +kernel | fail "published error removed or changed (name or argument types)"
"""
    return relation + " ∧\n    ", proof


def behavior(old, new, *, address=False, pairs=False):
    # Pin the projection and the two observable method sets in Expected.
    # They are independent of method indices in a compiler proposal.
    project = "project_pair_record" if pairs else "project_address_record" if address else "project_record"
    projection = f"""def projectState (b : _root_.{new}.State) : _root_.{old}.State :=
  {project} b to _root_.{old}.State
"""
    stored = "Later.slots b" if address or pairs else "(Later.slots b).take previous.length"
    storage = [f"Earlier.slots (projectState b) = {stored}"]
    if address or pairs:
        # New fields can be nonzero after the switch. Compare only the old
        # scalars and full tables then, with exactly the same offsets.
        kind = "pair" if pairs else "address"
        fields = f"({kind}_fields _root_.{old}.State) (projectState b)"
        storage = [
            f"if {kind}_reserved _root_.{old}.State = 0 then {storage[0]}\n"
            f"      else {fields} = (Later.scalarSlots b).take ({fields}).length",
            "(Earlier.scalarSlots (projectState b)).length = (Later.scalarSlots b).length",
            "Earlier.accountBase (projectState b) = Later.accountBase b",
        ]
        if pairs:
            storage.append("Earlier.pairBase (projectState b) = Later.pairBase b")
    projected = "".join(f"(∀ b, {part}) ∧\n    " for part in storage)
    relation = f"Timed.KeepsBehavior projectState _root_.{old}.methods _root_.{new}.methods"
    claim = f"""(∀ a, projectState (migrate a) = a) ∧
    {projected}{relation} ∧
    """
    proof = f"""
theorem behaviorPreserved : {relation} := by
  verify_fixed_behavior

"""
    return projection, claim, proof, "(fun _ => rfl), " * (1 + len(storage)) + "behaviorPreserved, "


def table_layout(specs, *, pairs):
    """Pin both physical zero regions and the location of the complete address table."""
    kind, rule = ("pair", "PairHistory") if pairs else ("address", "AddressTail")
    retention = witness = ""
    for version, ns, _, _, _ in specs:
        state = f"_root_.{ns}.State"
        retention += (f"{rule}.Reserved {version}.slots ({kind}_fields {state}) "
                      f"({kind}_reserved {state}) ∧\n    ")
        witness += f"{rule}.reserved {version}.accountBase (fun _ => rfl), "
    retention += ("(∀ a, Later.scalarSlots (migrate a) = Earlier.scalarSlots a) ∧\n    "
                  "(∀ a, Later.accountBase (migrate a) = Earlier.accountBase a) ∧\n    ")
    witness += "(fun _ => rfl), (fun _ => rfl), "
    return retention, witness


def table_invariant(trust, *, pairs):
    """Derive the replacement predicate from the existing migration premises.

    Split only the scalar word bounds and explicit conjuncts. Conservation
    and the full tables stay symbolic, including when the prefix grows.
    """
    arithmetic = auto_trust.Tactics(trust).arithmetic
    return f"""  · rw [Earlier.safe_eq, Later.safe_eq]
    intro a bounds {"pairBounds " if pairs else ""}good
    first
    | exact good
    | simp only [Earlier.condition, Later.condition, migrate] at good ⊢
      all_goals
        simp only [FrameProof.Words, Earlier.slots, Earlier.scalarSlots, AddressTail.allWords,
          List.forall_mem_cons, List.not_mem_nil, false_implies, and_true, modulus] at bounds
        run_tac Lean.Elab.Tactic.liftMetaTactic1 fun g => g.casesAnd
        repeat' with_reducible apply And.intro
        all_goals first | assumption | exact True.intro | {arithmetic}"""


def pair_upgrade(specs, retention, witness, *, trust, extra=None):
    """Bind both image proofs, the switch and the continuation to one layout
    and the actual declared invariants. Each constructor has its own suffix policy."""
    binders, clauses, terms, images = [], [], [], []
    for version, ns, boot, code, _ in specs:
        tag = version[0]
        binders.append(f"p{tag} router{tag} gs{tag} reads{tag} writes{tag}")
        image = f"{version}Init {version}Image" if extra is not None else f"{boot} {code}"
        args = f"""{image} p{tag} _root_.{ns}.init {version}.slots {version}.pairBase
      {version}.condition router{tag} {version}.events _root_.{ns}.methods gs{tag} reads{tag} writes{tag}"""
        images.append(args)
        suffix = str(views._suffix_hint(bytes(boot))).lower()
        clauses.append(f"""
    PairCertificate {args} ∧
    PairHistory.Total {args} ∧
    p{tag}.allowSuffix = {suffix} ∧""")
        terms.extend(version + "." + n for n in ("creationPlan", "router", "groups", "pairReadIds", "pairWriteIds"))
    guarantees, proofs = table_layout(specs, pairs=True)
    retention += guarantees
    witness += proofs
    layout = "Earlier.slots Later.slots Earlier.pairBase Later.pairBase"
    link = layout + " Earlier.condition Later.condition migrate"
    _, ns, _, code, _ = specs[-1]
    if extra is not None:
        code = "LaterImage"
    methods = f"routerL Later.events _root_.{ns}.methods gsL readsL writesL"
    args = f"""{images[0]} migrate {code}
      Later.slots Later.pairBase Later.condition {methods}"""
    if extra is not None:
        # Use exactly the same byte literals, plans, routers and row witnesses.
        retention += extra.claim(args, specs) + " ∧\n    "
        witness += extra.witness + ", "
    delivery = f"""  ∃ {' '.join(binders)},{"".join(clauses)}
    {retention}PairHistory.Migration previous current {link} ∧
    PairHistory.Continue {link} {code} {methods} ∧
    PairHistory.Upgrade {args}"""
    proof = f"""theorem compatible : PairHistory.Migration previous current {layout}
    Earlier.Safe Later.Safe migrate := by
  refine ⟨rfl, ?_, fun _ => rfl, fun _ => rfl, ?_⟩
  · intro a
    simp [Earlier.slots, Earlier.scalarSlots, previous]
{table_invariant(trust, pairs=True)}
"""
    verified = f"""theorem verified : Delivery := by
  refine ⟨{', '.join(terms)}, ?_⟩
  rw [← Earlier.safe_eq, ← Later.safe_eq]
  exact ⟨Earlier.certified, Earlier.certified.total, rfl,
    Later.certified, Later.certified.total, rfl, {witness}compatible,
    compatible.resume Later.certified, compatible.upgrade Earlier.certified Later.certified⟩"""
    return delivery, proof, verified


def shared_scope(names, requests, trust):
    """One checked union, including keys only the replacement can access."""
    import fixed_pair_scope
    if not requests:
        raise ValueError("--pair-scope needs a nonempty list of requests")
    declaration = f"""def scopeInputs : List PairScope.Request := [
  {fixed_pair_scope.literals(requests)}]
"""
    def both(args):
        return "PairScope.Both " + " ".join(f"_root_.{ns}.methods {ids}"
                                            for ns, ids in zip(names, args, strict=True)) + " scopeInputs"
    goal = both(("readsE writesE", "readsL writesL"))
    proof = both(f"{v}.pairReadIds {v}.pairWriteIds" for v in VERSIONS)
    lemma = f"""theorem covered : {proof} := by
  apply PairScope.both
  {auto_trust.Tactics(trust).closed}
"""
    return declaration, goal + " ∧\n    ", lemma


def dependencies(source, keep_behavior, scoped):
    modules = MODULES + (BEHAVIOR if keep_behavior else ())
    if views.pair_layout(source):
        return modules + PAIRS + (PAIR_SCOPE if scoped else ())
    if scoped:
        raise ValueError("--pair-scope requires Fixed contracts with pair tables")
    return modules + (ADDRESS if views.address_modules(source) else ())


def compatible_profiles(earlier, later):
    address = bool(views.address_modules(earlier))
    if address != bool(views.address_modules(later)):
        raise SystemExit("Fixed upgrades require the same address-table profile on both sides")
    pairs = views.pair_layout(earlier)
    if pairs != views.pair_layout(later):
        raise SystemExit("Fixed upgrades require the same pair-table profile on both sides")
    return address, pairs


def assemble(items, trust, *, keep_abi=False, keep_behavior=False, requests=None, extra=None):
    address, pairs = compatible_profiles(items[0][0], items[1][0])
    modules = dependencies(items[0][0], keep_behavior, requests is not None)
    if extra is not None:
        if not pairs:
            raise ValueError("pair migration extension requires pair tables")
        modules += extra.modules
    providers = extra.providers if extra is not None else []
    namespaces = [*VERSIONS, *(f"Provider{i}" for i in range(1, len(providers) + 1))]
    imports, parts, proofs, specs, names, abi = scope([*items, *providers], namespaces, modules)
    interfaces = ", ".join(views.abi_expression(n, v + ".") for v, n in zip(namespaces, names, strict=True))
    if providers:
        extra.accounts(specs[2:], abi[2:], specs[1][3])
        specs, names = specs[:2], names[:2]
    keep_abi = keep_abi or keep_behavior
    projection, claim, behavior_proof, witness = (
        behavior(*names, address=address, pairs=pairs) if keep_behavior else ("", "", "", ""))
    if keep_abi:
        error_claim, error_proof = error_abi(*names)
        claim = ABI_CLAIM + error_claim + claim
        behavior_proof = ABI_PROOF + error_proof + behavior_proof
        witness = "abiPreserved, errorsPreserved, " + witness
    declaration = ""
    if requests is not None:
        declaration, scope_claim, lemma = shared_scope(names, requests, trust)
        claim = scope_claim + claim
        behavior_proof = lemma + behavior_proof
        witness = "covered, " + witness
    # Require suffix independence on each installed implementation, including
    # methods added or removed by the upgrade. A proxy may pay for copying
    # the entire request, so this claim intentionally names only the images.
    for version, ns, _, code, _ in specs:
        runtime = f"{version}Image" if extra is not None else code
        claim += (f"IR.FixedEntry.TailIndependent {runtime} "
                  f"(_root_.{ns}.methods.map DSL.Fixed.Endpoint.header) ∧\n    ")
        witness += f"{version}.tails, "
    old, new = names
    if pairs:
        extend, columns = "extend_pair_record", "pair_names"
        delivery, preservation, verified = pair_upgrade(specs, claim, witness, trust=trust, extra=extra)
        if extra is not None:
            declaration += extra.declarations
            behavior_proof += extra.proof
    else:
        errors = any(row["type"] == "error" for row in abi[1])
        extend, columns, delivery, preservation, verified = linear_upgrade(
            specs, address, trust, claim, witness, errors=errors)
    inputs = f"""
namespace Hence.Request
open IR.Auto IR.Auto.Batch
set_option maxRecDepth 64000
def migrate (a : _root_.{old}.State) : _root_.{new}.State :=
  {extend} a to _root_.{new}.State
{projection}def previous := {columns} _root_.{old}.State
def current := {columns} _root_.{new}.State
{declaration}set_option maxHeartbeats 16000000 in
def Delivery : Prop :=
{delivery}
#eval IO.println ("ABI " ++ (Lean.toJson [{interfaces}]).compress)
end Hence.Request
"""
    link = f"""
namespace Hence.FixedUpgrade
open EVM IR.Auto IR.Auto.Batch DSL.Fixed Request
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

{preservation}
{behavior_proof}{verified}
end Hence.FixedUpgrade
"""
    expected = "\n".join([*imports, *parts, inputs])
    proof = "\n".join([*proofs, link])
    binding = """
namespace Hence.Request
set_option maxRecDepth 64000
theorem delivered : Delivery := FixedUpgrade.verified
#print axioms delivered
end Hence.Request
"""
    return json.dumps(abi), expected, proof, binding


def linear_upgrade(specs, address, trust, claim, witness, *, errors=False):
    specifications = []
    for version, ns, boot, code, total in specs:
        suffix = version[0]
        specifications.append(f"""
    Timed.Certified {boot} {code} p{suffix} _root_.{ns}.init {version}.slots inv{suffix}
      router{suffix} {version}.events _root_.{ns}.methods gs{suffix} (Views.ready {version}.slots inv{suffix}) ∧
    Timed.{total} {boot} {code} p{suffix} _root_.{ns}.init {version}.slots inv{suffix}
      router{suffix} _root_.{ns}.methods gs{suffix} (Views.ready {version}.slots inv{suffix}) ∧
    (∀ a, inv{suffix} a → {version}.condition a) ∧""")
    new = specs[-1][1]
    remote = specs[-1][-1] == "TotalWithPeers"
    if remote:
        continuation, resume = "ContinueWithPeers", "resumeWithPeers Later.certified"
    else:
        # Typed reverts use Sequence, whose group mode can also model CALL.
        # The scan discharges locality on the replacement runtime itself.
        rule = "resumeScanned" if errors else "resume"
        continuation, resume = "Continue", f"{rule} Later.certified (by decide +kernel)"
    if address:
        guarantees, proofs = table_layout(specs, pairs=False)
        claim += guarantees
        witness += proofs
        extend, columns, relation = "extend_address_record", "address_names", "AddressMigration"
        resume = "extension." + resume
        compatible = f"""  refine ⟨rfl, ?_, fun _ => rfl, ?_⟩
  · intro a
    simp [Earlier.slots, Earlier.scalarSlots, previous, modulus]
{table_invariant(trust, pairs=False)}"""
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
    delivery = f"""  ∃ pE invE routerE gsE pL invL routerL gsL,{"".join(specifications)}
    {claim}Timed.{relation} previous current Earlier.slots Later.slots invE invL migrate ∧
    Timed.{continuation} Earlier.slots Later.slots invE invL migrate {code}
      routerL _root_.{new}.methods gsL"""
    preservation = f"""theorem compatible : Timed.{relation} previous current Earlier.slots Later.slots
    Earlier.Safe Later.Safe migrate := by
{compatible}
"""
    verified = f"""theorem verified : Delivery :=
  ⟨_, _, _, _, _, _, _, _, Earlier.certified, Earlier.total, fun _ h => h.2,
    Later.certified, Later.total, fun _ h => h.2, {witness}compatible,
    compatible.{resume}⟩"""
    return extend, columns, delivery, preservation, verified


def replay_upgrade(items, trust, *, keep_abi=False, keep_behavior=False, requests=None, extra=None):
    abi, expected, proof, binding = assemble(items, trust, keep_abi=keep_abi, keep_behavior=keep_behavior,
                                             requests=requests, extra=extra)
    files = {"Certificate.lean": "import Expected\n"+proof, "abi.json": abi}
    with TemporaryDirectory() as folder:
        audit = auto_trust.check(files, Path(folder), expected,
                                 "import Expected\nimport Certificate\n"+binding,
                                 trust, (*VERSIONS, "FixedUpgrade"))
    return expected + proof + binding, audit


def certify(items, trust, out, **options):
    auto_trust.publish(out, *replay_upgrade(items, trust, **options))


def upgrade(old, first, new, second, out=None, *, trust=None, keep_abi=False, keep_behavior=False,
            pair_scope=None, proxy=None, proxy_init=None, proxy_config=None):
    extra = None
    if proxy is not None and proxy_config is not None:
        raise ValueError("choose either --proxy or --proxy-config")
    if proxy_init is not None:
        if proxy is None and proxy_config is None:
            raise ValueError("--proxy-init requires --proxy or --proxy-config")
        auto_trust.check_output(proxy_init, None)
        if out and proxy_init.resolve() in {out.resolve(), out.with_name(out.name + ".trust.json").resolve()}:
            raise ValueError("--proxy-init requires a path distinct from --out and its trust report")
    if proxy is not None or proxy_config is not None:
        import fixed_proxy
        extra = (fixed_proxy.Proxy(proxy, trust) if proxy is not None else
                 fixed_proxy.Template(proxy_config, trust))
    requests = None
    if pair_scope is not None:
        import fixed_pair_scope
        requests = fixed_pair_scope.read(pair_scope)

    def modules(programs):
        earlier, later = programs
        _, pairs = compatible_profiles(earlier, later)
        if extra is not None and not pairs:
            raise ValueError("proxy upgrades require Fixed contracts with pair tables")
        return dependencies(earlier, keep_behavior, requests is not None) + (extra.modules if extra else ())

    def check(items, trust):
        if extra is not None:
            extra.prepare(items[0])
        return replay_upgrade(items, trust, keep_abi=keep_abi, keep_behavior=keep_behavior,
                              requests=requests, extra=extra)

    items = views.join(((old, first), (new, second)), trust, out, modules, check)
    pairs = views.pair_layout(items[0][0])
    qualifier = "supported " if "assumptions.json" in items[-1][2] else ""
    print(f"Checked both Fixed images, unchanged storage and {qualifier}direct histories after replacement.")
    if requests is not None:
        print(f"Preserved the full pair table and proved separation over both images for {len(requests)} requests.")
    elif pairs:
        print("Preserved the full pair table. Physical agreement requires one separated scope covering both histories.")
    if extra is not None:
        if proxy_config is None:
            print(f"Checked proxy creation, {extra.count} calls, outputs, both code images and an authorized upgrade.")
            print("Proved pair separation for this proxy history.")
        else:
            print("Checked proxy constructor, admin, implementation addresses and both DSL interfaces.")
        print("Verified arbitrary direct proxy histories after any successful constructor, given installed images,")
        print("fresh zero-value calls without fee accounting and separated pair keys outside the version slot.")
        if extra.launch:
            print("Verified three consecutive CREATE addresses, constructor executions and installed state.")
        else:
            print("Assumes both implementation runtimes are installed at the declared addresses.")
        if proxy_init is not None:
            proxy_init.parent.mkdir(parents=True, exist_ok=True)
            with proxy_init.open("x") as stream:
                stream.write((extra.wrapper + extra.arguments).hex() + "\n")
            if proxy_config is None:
                print(f"Verified proxy creation input including constructor arguments at {proxy_init}.")
            else:
                print(f"Verified proxy creation bytes at {proxy_init}. Append the original constructor arguments.")
    if keep_abi or keep_behavior:
        print("Preserved all published methods, return types, view flags, indexed event fields and declared errors.")
    if keep_behavior:
        print("Verified the original DSL methods on the projected state for each identical request and transcript.")
        print("The comparison covers outputs, logs and failures. Gas and peer availability may change.")
