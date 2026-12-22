"""Certify the administrative proxy arm and two indexed source models.

The approved inputs are two literal .hence sources. No implementation package
is accepted or inferred. The derived layouts are part of the requested type.
"""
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
import verify_auto as checker

MODULE = "Hence.IR.Auto.Relation.Migration"


def model(raw, scope, name, cap, trust):
    data = checker.parse(raw, direct=True)
    d = data["ast"]["contract"]
    slots = {k: i for i, k in enumerate(d["scalars"] + d["addresses"])}
    if len(d["fields"]) > 255 or len(slots) > 32:
        raise ValueError("indexed migration supports up to 255 banks and 32 direct words")
    image = Artifact(raw, data["abi"], b"", b"", "", slots, contract=d, banks=tuple(d["fields"]))
    image.proof = "\n".join(indexed_relation.generate(raw, data, name, cap, trust,
                                                       scope=scope, layout=render_layout(d, image)))
    return image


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


def request(a, b, name, cap, new_cap, proxy, code):
    gas, _ = auto_migration.trace(code, proxy=proxy, bound_image=True)
    admin, first, second = proxy
    return (f"IR.Auto.Relation.Upgrade {list(code)} {admin} {first} {second} {gas} "
            f"{auto_recode.request(a, b)} {quote(name)} {cap} {new_cap} "
            f"{str(a.parameterized).lower()} {str(b.parameterized).lower()}")


def source(scope, item):
    ctor = (", Option.map_some" if item.parameterized else "")
    return (f"⟨by simp only [Version.decoded,ite_true,Bool.false_eq_true,ite_false,"
            f"{scope}.parsed.decoded{ctor}], rfl, {scope}.certified⟩")


def assemble(a, b, name, cap, new_cap, proxy, code, trust):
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
{auto_migration.proof(a, b, code, tactics, proxy=proxy)}
{auto_proxy.isolated("Earlier", tactics)}
{auto_proxy.isolated("Later", tactics)}
{retained(tactics)}
theorem verified : {request(a, b, name, cap, new_cap, proxy, code)} Earlier.source Later.source := by
  have abi : Retention.KeepsABI ⟨Earlier.spec,[]⟩ ⟨Later.spec,[]⟩ :=
    Retention.KeepsABI.checked (by {tactics.closed})
  refine ⟨relay,Earlier.spec,Later.spec,rfl,rfl,by {tactics.closed},
    {source('Earlier', a)}, {source('Later', b)},
    abi, Retention.KeepsBehavior.checked abi (by {tactics.closed}),
    rfl, rfl, rfl, rfl, rfl, by decide,
    by decide, by unfold BankLayout; {tactics.closed}, checked, isolatedEarlier, isolatedLater,
    executes, ?_, retains⟩
  intro i e s hit denied
  have auth := Proof.Account.Proxy.Recode.allowed relay i e s hit
  rw [ite_eq_right denied] at auth
  exact auth
end Hence.IndexedUpgrade
"""


def certify(a, b, proof, name, cap, new_cap, proxy, code, trust):
    expected = f"""import {MODULE}
import Hence.DSL.Source.Json
namespace Hence.Request
set_option maxRecDepth 32000
def firstSource : List Nat := {list(a.raw)}
def secondSource : List Nat := {list(b.raw)}
def Delivery : Prop :=
  {request(a, b, name, cap, new_cap, proxy, code)} firstSource secondSource
def exportABI : IO Unit := match {a.parser} firstSource, {b.parser} secondSource with
  | .ok x, .ok y => IO.println ("ABI [" ++ x.abiJson.compress ++ "," ++ y.abiJson.compress ++ "]")
  | _, _ => throw (IO.userError "invalid DSL")
#eval exportABI
end Hence.Request
"""
    binding = """import Expected
import Certificate
namespace Hence.Request
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem delivered : Delivery := IndexedUpgrade.verified
#print axioms delivered
end Hence.Request
"""
    with TemporaryDirectory(dir=checker.WORK) as tmp:
        return auto_trust.check({"Certificate.lean": proof, "abi.json": json.dumps([a.abi, b.abi])},
                                Path(tmp), expected, binding, trust, ("Earlier", "Later", "IndexedUpgrade"),
                                inventory=("upgrade-indexed",
                                           "abi-factory" if a.parameterized or b.parameterized else "abi-auto"))


def upgrade(old, new, name, cap, new_cap, proxy, migration_code, out, *, trust=None, check=False):
    quote(name)
    new_cap = cap if new_cap is None else new_cap
    if not 1 <= cap <= new_cap <= indexed_relation.MAX_CAPACITY:
        raise ValueError("expected 1 <= capacity <= new-capacity <= 2^95 - 2")
    auto_proxy.validate(proxy)
    output = auto_trust.ProofOutput(out, trust, check, "indexed migration")
    dest = migration_code.resolve()
    for path in (out.resolve(), out.with_name(out.name + ".trust.json").resolve()):
        if path == dest or path in dest.parents or dest in path.parents:
            raise ValueError("use separate paths for proof, trust report and migration code")
    if not check:
        auto_trust.check_output(migration_code, None)
    checker.dependencies(MODULE, "Hence.DSL.Source.Json")
    a = model(old.read_bytes(), "Earlier", name, cap, trust)
    b = model(new.read_bytes(), "Later", name, new_cap, trust)
    if a.banks != b.banks:
        raise ValueError("indexed migration requires unchanged address banks in declaration order")
    if not set(a.contract["scalars"]) <= set(b.contract["scalars"]) or a.contract["addresses"] != b.contract["addresses"]:
        raise ValueError("retain all scalar names and the original address declarations")
    if a.contract["invariants"] != b.contract["invariants"]:
        raise ValueError("indexed migration requires unchanged invariants")
    code = read_hex(migration_code, 24576) if check else auto_proxy.runtime(
        proxy, auto_migration.runtime(a, b, proxy=proxy))
    args = name, cap, new_cap, proxy, code, trust
    proof = assemble(a, b, *args)
    output.compare(proof)
    report = certify(a, b, proof, *args)
    output.finish(proof, report)
    if not check:
        migration_code.parent.mkdir(parents=True, exist_ok=True)
        with migration_code.open("x") as f:
            f.write(code.hex() + "\n")
    print(f"Verified proxy upgrade() and indexed DSL state for {name}, capacity {cap} to {new_cap}.")
    if new_cap > cap:
        print("Requires zero storage in every newly enabled column.")
    print("Assumes initialized storage in the certified layout. Implementation runtimes, forwarding "
          "and deployment are outside this proof.")
