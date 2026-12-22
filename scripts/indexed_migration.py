"""Certify the administrative proxy arm and two indexed source models.

The two literal .hence sources are mandatory. Optional indexed Auto packages
add implementation histories and delegated calls. A pair of packages proves
all finite proxy histories across the version switch. The optional launch claim
pins all three creation images, including the initial indexed proxy state.
"""
from dataclasses import dataclass, replace
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_migration
import auto_proxy
import auto_recode
import auto_trust
from auto_proof import render_layout
from auto_spec import quote
from auto_upgrade import Artifact, read_hex
import indexed_relation
from proxy_runtime import Layout
import verify_auto as checker

MODULE = "Hence.IR.Auto.Relation.Migration"


@dataclass(frozen=True)
class Implementation:
    scope: str
    claim: str
    proof: str
    init: bytes
    runtime: bytes
    batch: bool

    @property
    def witness(self):
        return f"{self.scope}.history"

    def delegation(self, raw, layout, name, cap, proxy, code, *, later):
        version = "true" if later else "false"
        args = " ".join(str(n) for n in proxy)
        kind = "DelegatesBatch" if self.batch else "Delegates"
        claim = (f"IR.Auto.Relation.{kind} {raw} {layout} {quote(name)} {cap} {version} "
                 f"{list(self.runtime)} {list(code)} {args} bounds")
        role, arm = ("Later", 2) if later else ("Earlier", 1)
        relay = ("IndexedUpgrade.relay IndexedUpgrade.bounds IndexedUpgrade.migrationCode "
                 f"IndexedUpgrade.relayChecked (IR.Auto.BoundedABI.widths IndexedUpgrade.validated).{arm}")
        call = (f"Installed.delegates {self.scope}.verified (version := {version}) {relay}"
                if self.batch else f"Verified.delegates (v := {version}) {relay} {self.scope}.verified")
        proof = (f"IR.Auto.Relation.{call} {self.scope}.transparent IndexedUpgrade.isolated{role} "
                 "(by exact True.intro) rfl (by decide)")
        return claim, proof

    @classmethod
    def read(cls, package, item, data, scope, name, cap, limit, trust):
        if cap != indexed_relation.MAX_CAPACITY:
            raise ValueError("indexed Auto packages require capacity 2^95 - 2")
        # In particular recheck the package's own trust receipt, then combine
        # only locally regenerated Lean with the migration proof.
        policy = trust if (package / "trust.json").exists() else None
        init, runtime, local, _ = checker.audit(package, item.raw, data, trust=policy)
        scope_name, raw = scope + "Package", ("firstSource" if scope == "Earlier" else "secondSource")
        if item.parameterized:
            # Preserve the independently validated package order. Constructor
            # writes can reserve slots before other declared fields are placed.
            image = checker.checked_image(package, data, direct=True)
            if image.derived or set(image.slots) != set(item.slots):
                raise ValueError("indexed migration requires direct scalar words")
            if item.slots != image.slots:
                item.slots = image.slots
                item.proof = model_proof(item, data, scope, name, cap, trust)
        layout = render_layout(item.contract, item)
        kind, witness = ("BatchPackage", "Installed") if item.parameterized else ("Package", "Verified")
        claim = (f"IR.Auto.Relation.{kind} {raw} {layout} {quote(name)} {cap} {limit} "
                 f"{list(init)} {list(runtime)}")
        prefix, body = local.decode().split("namespace Hence.Generated\n", 1)
        proof = prefix + f"namespace Hence.{scope_name}\n" + body.replace(
            "end Hence.Generated", f"end Hence.{scope_name}")
        proof += f"""
namespace Hence.{scope_name}
theorem history : IR.Auto.Relation.{kind} source layout relationName capacity {limit} creation code :=
  IR.Auto.Relation.{witness}.package verified
end Hence.{scope_name}
"""
        return cls(scope_name, claim, proof, init, runtime, item.parameterized)


def combine(proof, linked, launch=None):
    if not linked:
        return proof
    batch = any(impl.batch for impl in linked)
    imports = ["import " + MODULE + ("Batch" if batch else "Runtime")]
    if launch:
        imports.append("import " + MODULE + ("BatchDeploy" if batch else "Deploy"))
        proof += launch.proof
    bodies = []
    for impl in linked:
        prefix, body = impl.proof.split("namespace ", 1)
        imports.extend(prefix.strip().splitlines())
        bodies.append("namespace " + body)
    return "\n".join([*dict.fromkeys(imports), *bodies, proof.split("\n", 1)[1]])


def model(raw, data, scope, name, cap, trust):
    d = data["ast"]["contract"]
    slots = {k: i for i, k in enumerate(d["scalars"] + d["addresses"])}
    if len(d["fields"]) > 255 or len(slots) > 32:
        raise ValueError("indexed migration supports up to 255 banks and 32 direct words")
    image = Artifact(raw, data["abi"], b"", b"", "", slots, contract=d, banks=tuple(d["fields"]))
    image.proof = model_proof(image, data, scope, name, cap, trust)
    return image


def model_proof(image, data, scope, name, cap, trust):
    return "\n".join(indexed_relation.generate(image.raw, data, name, cap, trust, scope=scope,
                                               layout=render_layout(image.contract, image)))


def placement(item):
    names = item.contract["scalars"] + item.contract["addresses"]
    if list(item.slots.items()) == list(zip(names, range(len(names)))):
        return "none"
    return "(some [" + ", ".join(f"({quote(k)}, {i})" for k, i in item.slots.items()) + "])"


def placements(a, b):
    maps = [placement(a), placement(b)]
    return "" if maps == ["none", "none"] else " " + " ".join(maps)


def placed(item):
    # Locations include arbitrary functions. Decide the finite name and slot
    # obligations, then match the complete concrete layout definitionally.
    return "rfl" if placement(item) == "none" else "⟨rfl, by decide, by decide, by decide, by decide, rfl⟩"


def retained(tactics):
    # Check the scalar plan against the very same state as the index. In
    # particular Vacant, used for ordinary Auto migrations, is false here.
    return f"""
theorem checked : Migration.Checked migration Earlier.layout Later.layout := by
  unfold Migration.Checked
  {tactics.closed}

theorem retains : Relation.Retains Earlier.spec Later.spec Earlier.layout Later.layout
    Earlier.relationName Earlier.limitCount Later.limitCount migration := by
  intro s prior room
  have valid := prior.ordinary.1
  have safe : ∀ w ∈ migration, Migration.Encoding.Safe (state Earlier.layout s) w.2 := by
    simp [migration,Migration.Encoding.Safe,Migration.Encoding.eval,state,Earlier.layout,List.lookup]
    all_goals repeat' first | apply And.intro | exact valid _ (by decide) | decide
  refine ⟨safe,?_⟩
  intro t e applied
  let u := t.store e Proof.Account.Proxy.tag 1
  have band : Relation.Unchanged s.current u.current := by
    intro k lo hi
    unfold u
    rw [Storage.State.store_other _ _ (by unfold Proof.Account.Proxy.tag modulus; omega),
        applied.1, Migration.unchanged]
    simp [migration,Relation.index] at lo ⊢
    all_goals omega
  have registry := prior.registry.transport (after := Later.limitCount)
    (by decide) (by decide) room band
  have kept : RetainedAcross Earlier.spec Earlier.layout Later.spec Later.layout
      s (Migration.apply migration Earlier.layout s) := by
    constructor
    · simp [Earlier.spec,Later.spec,migration,Migration.apply,Migration.Encoding.eval,
        state,Earlier.layout,Later.layout,List.lookup]
    · simp only [Migration.bank checked]
      simp [Earlier.spec,Later.spec,Earlier.layout,Later.layout,state,banks,List.lookup]
  have ordinary : state Later.layout u = state Earlier.layout s := by
    rw [isolatedLater.independent, Durable.same (by simp [Later.layout, Durable]) applied.1]
    exact Migration.equal
      (by unfold Migration.Declared; {tactics.closed}) (by unfold Migration.Declared; {tactics.closed})
      (by {tactics.closed}) (by {tactics.closed}) kept
  have equal : Relation.decode Later.layout Earlier.relationName u =
      Relation.decode Earlier.layout Earlier.relationName s := by
    funext key
    cases key with
    | scalar k => exact congrFun ordinary (.scalar k)
    | field k owner => exact congrFun ordinary (.field k owner)
    | relation k x y =>
      simp only [Relation.decode]
      split
      next h =>
        exact (registry.exact x y h.2.1 h.2.2).trans
          (prior.registry.exact x y h.2.1 h.2.2).symm
      next => rfl
  have next : t.Valid := by
    simpa only [Storage.State.Valid,applied.1] using Migration.valid valid safe
  have inv : ∀ z, Earlier.spec.invariant z → Later.spec.invariant z := by
    simp [Contract.invariant,Earlier.spec,Later.spec]
  refine ⟨Storage.State.store_at ..,applied.2,band,equal,
    ⟨⟨next.store _ _ (by decide),?_⟩,?_,?_⟩⟩
  · rw [ordinary]; exact inv _ prior.ordinary.2
  · rw [equal]; exact inv _ prior.invariant
  · rw [equal]; exact registry
"""


def request(a, b, name, cap, new_cap, proxy, code, bounds):
    gas, _ = auto_migration.trace(code, proxy=proxy, bound_image=True, layout=bounds)
    admin, first, second = proxy
    return (f"IR.Auto.Relation.Upgrade {list(code)} {admin} {first} {second} {gas} "
            f"{auto_recode.request(a, b)} {quote(name)} {cap} {new_cap} "
            f"{str(a.parameterized).lower()} {str(b.parameterized).lower()}")


def source(scope, item):
    ctor = (", Option.map_some" if item.parameterized else "")
    return (f"⟨by simp only [Version.decoded,ite_true,Bool.false_eq_true,ite_false,"
            f"{scope}.parsed.decoded{ctor}], rfl, {scope}.certified⟩")


def assemble(a, b, name, cap, new_cap, proxy, code, bounds, trust):
    tactics = auto_trust.Tactics(trust)
    earlier, later = (item.proof.split("\n", 1)[1] for item in (a, b))
    return f"""import {MODULE}
{earlier}
{later}
namespace Hence.IndexedUpgrade
open DSL EVM IR.Auto
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000
set_option linter.unusedSimpArgs false

def migration : Migration.Plan := {auto_recode.plan(a, b)}
{auto_migration.proof(a, b, code, tactics, proxy=proxy, layout=bounds)}
{auto_proxy.isolated("Earlier", tactics)}
{auto_proxy.isolated("Later", tactics)}
{retained(tactics)}
theorem validated : BoundedABI.check relay bounds false migrationCode Earlier.spec Later.spec = true :=
  Bool.and_eq_true_iff.mpr ⟨relayChecked, by {tactics.closed}⟩

theorem verified : {request(a, b, name, cap, new_cap, proxy, code, bounds)} Earlier.source Later.source bounds{placements(a, b)} := by
  have abi : Retention.KeepsABI ⟨Earlier.spec,[]⟩ ⟨Later.spec,[]⟩ :=
    Retention.KeepsABI.checked (by {tactics.closed})
  refine ⟨⟨relay,bounds,migrationCode⟩,Earlier.spec,Later.spec,rfl,rfl,⟨rfl,validated,adminChecked⟩,
    {source('Earlier', a)}, {source('Later', b)},
    abi, Retention.KeepsBehavior.checked abi (by {tactics.closed}),
    {placed(a)}, {placed(b)}, rfl, rfl, rfl, by decide,
    by decide, by unfold BankLayout; {tactics.closed}, checked, isolatedEarlier, isolatedLater,
    executes, ?_, retains⟩
  intro i e s hit denied
  have auth := Migration.Admin.allowed (i := i) adminChecked e s hit
  rw [ite_eq_right denied] at auth
  exact auth
end Hence.IndexedUpgrade
"""


@dataclass(frozen=True)
class Launch:
    claim: str
    proof: str

    @classmethod
    def prepare(cls, a, b, name, cap, new_cap, proxy, code, linked, deploy, placement, trust):
        old, new = linked
        admin, first, second = proxy
        route = "none" if placement is None else "(some (" + ",".join(map(str, placement)) + "))"
        prefix = "BeginsBatch firstSource secondSource" if old.batch else "Begins firstSource"
        caps = f"{cap} {new_cap}" if old.batch else str(cap)
        claim = (f"IR.Auto.Relation.{prefix} {render_layout(a.contract, a)} "
                 f"{render_layout(b.contract, b)} {quote(name)} {caps} "
                 f"{list(old.init)} {list(old.runtime)} {list(new.init)} {list(new.runtime)} "
                 f"{list(deploy)} {list(code)} {admin} {first} {second} {route}")
        closed = auto_trust.Tactics(trust).closed
        sequence = ("exact True.intro" if placement is None else
                    f"unfold Relation.Consecutive EVM.Create.Sequence; {closed}")
        init = (f"""theorem initializes : Constructed EarlierPackage.source EarlierPackage.spec
    EarlierPackage.ctor EarlierPackage.layout EarlierPackage.bindings proxyCreation migrationCode True :=
  EarlierPackage.verified.retarget (by {closed}) (by {closed})""" if old.batch else
                f"""theorem initializes : Migration.Boot ⟨[],[],[]⟩ Earlier.layout proxyCreation migrationCode :=
  Genesis.run (by {closed}) (by {closed})""")
        proof = f"""
namespace Hence.IndexedUpgrade
open EVM IR.Auto
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
def proxyCreation : Bytes := {list(deploy)}
{init}
theorem sequence : Relation.Consecutive ⟨{admin},{first},{second},true⟩ {route} := by
  {sequence}
end Hence.IndexedUpgrade
"""
        return cls(claim, proof)


def certify(a, b, proof, name, cap, new_cap, proxy, code, bounds, trust, linked, launch=None):
    batch = any(impl.batch for impl in linked)
    if batch:
        module = MODULE + ("BatchDeploy" if launch else "Batch")
        profile = "upgrade-indexed-batch-launch" if launch else "upgrade-indexed-batch"
    else:
        module = MODULE + ("Deploy" if launch else "Calls" if linked else "")
        profile = "upgrade-indexed-launch" if launch else "upgrade-indexed-runtime" if linked else "upgrade-indexed"
    bind = ""
    if len(linked) == 2:
        module += f"\nimport {MODULE}Series"
        if not launch:
            profile = "upgrade-indexed-batch-series" if batch else "upgrade-indexed-series"
    extra = "".join(" ∧\n  " + impl.claim for impl in linked)
    witness = "IndexedUpgrade.verified"
    scopes = ("Earlier", "Later", "IndexedUpgrade")
    if linked:
        scopes += tuple(impl.scope for impl in linked)
        terms = [impl.witness for impl in linked]
        delegates = []
        for impl in linked:
            later = impl.scope == "LaterPackage"
            item, src, bound = (b, "secondSource", new_cap) if later else (a, "firstSource", cap)
            claim, term = impl.delegation(src, render_layout(item.contract, item), name, bound,
                                          proxy, code, later=later)
            extra += " ∧\n  " + claim
            delegates.append(term)
        if len(linked) == 2:
            # Reuse both terms in the history proof without elaborating the
            # bytecode-level arguments twice. The verifier chooses their order.
            bind = f"\n  let prior := {delegates[0]}\n  let replacement := {delegates[1]}\n  "
            terms.extend(("prior", "replacement"))
            gas, _ = auto_migration.trace(code, proxy=proxy, bound_image=True, layout=bounds)
            old, new = linked
            extra += (f" ∧\n  IR.Auto.Relation.Transition firstSource {list(old.init)} {list(old.runtime)} "
                      f"secondSource {list(new.runtime)} {render_layout(a.contract, a)} "
                      f"{render_layout(b.contract, b)} {quote(name)} {cap} {new_cap} {list(code)} {proxy[0]} {gas}")
            if batch:
                extra += " " + " ".join(str(impl.batch).lower() for impl in linked)
            terms.append(f"IR.Auto.Relation.Upgrade.transition {witness} {old.witness} {new.witness}")
            flags = " ".join(str(impl.batch).lower() for impl in linked)
            addresses = " ".join(str(n) for n in proxy)
            extra += (f" ∧\n  IR.Auto.Relation.Series.Sequences firstSource secondSource {flags} "
                      f"{render_layout(a.contract, a)} {render_layout(b.contract, b)} {quote(name)} {cap} "
                      f"{list(old.runtime)} {list(new.runtime)} {list(code)} {addresses} bounds")
            terms.append(f"IR.Auto.Relation.Series.sequences {witness} prior replacement True.intro True.intro")
        else:
            terms.extend(delegates)
        if launch:
            extra += " ∧\n  " + launch.claim
            owner = "Installed" if batch else "Verified"
            terms.append(f"IR.Auto.Relation.{owner}.begins EarlierPackage.verified LaterPackage.verified "
                         "True.intro IndexedUpgrade.initializes IndexedUpgrade.sequence")
        witness = bind + "⟨" + ", ".join([witness, *terms]) + "⟩"
    expected = f"""import {module}
import Hence.DSL.Source.Json
namespace Hence.Request
set_option maxRecDepth 32000
def firstSource : List Nat := {list(a.raw)}
def secondSource : List Nat := {list(b.raw)}
def bounds : IR.Auto.ProxyWidths.Table := ⟨.{bounds.mode}, {list(bounds.cells)}⟩
def Delivery : Prop :=
  {request(a, b, name, cap, new_cap, proxy, code, bounds)} firstSource secondSource bounds{placements(a, b)}{extra}
def exportABI : IO Unit := match {a.parser} firstSource, {b.parser} secondSource with
  | .ok x, .ok y => IO.println ("ABI [" ++ x.abiJson.compress ++ "," ++ y.abiJson.compress ++ "]")
  | _, _ => throw (IO.userError "invalid DSL")
#eval exportABI
end Hence.Request
"""
    binding = f"""import Expected
import Certificate
namespace Hence.Request
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem delivered : Delivery := {witness}
#print axioms delivered
end Hence.Request
"""
    with TemporaryDirectory(dir=checker.WORK) as tmp:
        return auto_trust.check({"Certificate.lean": proof, "abi.json": json.dumps([a.abi, b.abi])},
                                Path(tmp), expected, binding, trust, scopes,
                                inventory=(profile,
                                           "abi-factory" if a.parameterized or b.parameterized else "abi-auto"))


def upgrade(old, new, name, cap, new_cap, proxy, migration_code, out, *, trust=None, check=False,
            package=None, new_package=None, migration_init=None, migration_create=None):
    quote(name)
    new_cap = cap if new_cap is None else new_cap
    if not 1 <= cap <= new_cap <= indexed_relation.MAX_CAPACITY:
        raise ValueError("expected 1 <= capacity <= new-capacity <= 2^95 - 2")
    if migration_create is not None and migration_init is None:
        raise ValueError("--migration-create requires --migration-init")
    packages = [p.resolve() for p in (package, new_package) if p is not None]
    if migration_init is not None and len(packages) != 2:
        raise ValueError("--migration-init requires both --package and --new-package")
    placement = None
    if migration_create is not None:
        if proxy is not None:
            raise ValueError("choose either --migration-create or --migration-proxy")
        proxy, placement = auto_proxy.derive(*migration_create)
    auto_proxy.validate(proxy)
    output = auto_trust.ProofOutput(out, trust, check, "indexed migration")
    paths = [out.resolve(), out.with_name(out.name + ".trust.json").resolve()]
    for file in (migration_code, migration_init):
        if file is None:
            continue
        dest = file.resolve()
        if any(path == dest or path in dest.parents or dest in path.parents for path in paths):
            raise ValueError("use separate paths for proof, trust report, migration code and initcode")
        if not check:
            auto_trust.check_output(file, None)
        paths.append(dest)
    if any(p == path or p in path.parents for p in packages for path in paths):
        raise ValueError("keep indexed migration files outside the input packages")
    module = MODULE + ("Deploy" if migration_init else "Calls" if packages else "")
    imports = [module, "Hence.DSL.Source.Json"]
    if len(packages) == 2:
        imports.append(MODULE + "Series")
    checker.dependencies(*imports)
    old_raw, new_raw = old.read_bytes(), new.read_bytes()
    prior = checker.parse(old_raw, direct=True)
    later = checker.parse(new_raw, direct=True)
    a = model(old_raw, prior, "Earlier", name, cap, trust)
    b = model(new_raw, later, "Later", name, new_cap, trust)
    if a.banks != b.banks:
        raise ValueError("indexed migration requires unchanged address banks in declaration order")
    if not set(a.contract["scalars"]) <= set(b.contract["scalars"]) or a.contract["addresses"] != b.contract["addresses"]:
        raise ValueError("retain all scalar names and the original address declarations")
    if a.contract["invariants"] != b.contract["invariants"]:
        raise ValueError("indexed migration requires unchanged invariants")
    if len(packages) == 2 and a.parameterized != b.parameterized:
        raise ValueError("use two fixed or two parameterized indexed packages")
    bounds = Layout.propose(prior, later)
    if (package and a.parameterized) or (new_package and b.parameterized):
        checker.dependencies(MODULE + ("BatchDeploy" if migration_init else "Batch"))
    linked = [Implementation.read(path, item, data, scope, name, count, new_cap, trust)
              for path, item, data, scope, count in ((package, a, prior, "Earlier", cap),
                                                     (new_package, b, later, "Later", new_cap))
              if path is not None]
    code = read_hex(migration_code, 24576) if check else bounds.runtime(
        proxy, auto_migration.runtime(a, b, proxy=proxy))
    args = name, cap, new_cap, proxy, code, bounds, trust
    launch = deploy = None
    if migration_init is not None:
        if check:
            deploy = read_hex(migration_init, 49152)
        elif a.parameterized:
            import auto_batch
            deploy = auto_batch.creation(prior, replace(a, runtime=code))
        else:
            deploy = auto_proxy.creation(a, code, layout=bounds)
        launch = Launch.prepare(a, b, name, cap, new_cap, proxy, code, linked, deploy, placement, trust)
    proof = combine(assemble(a, b, *args), linked, launch)
    output.compare(proof)
    report = certify(a, b, proof, *args, linked, launch)
    output.finish(proof, report)
    if not check:
        for path, image in ((migration_code, code), (migration_init, deploy)):
            if path is not None:
                path.parent.mkdir(parents=True, exist_ok=True)
                with path.open("x") as f:
                    f.write(image.hex() + "\n")
    print(f"Verified proxy upgrade() and indexed DSL state for {name}, capacity {cap} to {new_cap}.")
    if new_cap > cap:
        print("Requires zero storage in every newly enabled column.")
    for label, path in (("Earlier", package), ("Replacement", new_package)):
        status = "direct deployment, runtime and storage history" if path is not None else "DSL state only"
        print(f"{label} implementation: {status}.")
    if len(linked) == 2:
        print("Verified both runtime histories connected by the authorized upgrade.")
        print("Verified all finite direct proxy call histories across the version switch.")
    if linked:
        print("Verified proxy forwarding for each attached implementation.")
        print("Complete method calls ignore calldata suffixes at fixed frame gas. "
              f"Length lookup adds {bounds.extra_gas} gas on canonical calls.")
    else:
        print("No implementation supplied. Ordinary proxy calls are outside this proof.")
    if launch:
        print("Verified all three constructors and the initial proxy state.")
        if a.parameterized:
            print("Append ABI constructor arguments to each creation image. The proxy uses the earlier constructor.")
        if placement:
            print("Verified consecutive CREATE addresses", *(f"0x{x:040x}" for x in (*proxy[1:], placement[2])))
        else:
            print("Deployment requires three distinct, vacant, ordinary addresses at the requested placement.")
    else:
        print("Proxy deployment and installation at the configured addresses are outside this proof.")
