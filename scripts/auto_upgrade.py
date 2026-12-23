"""Check two deployments and their storage upgrade in one replay."""
from dataclasses import dataclass, field
import json
import re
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
    fees: tuple = ()
    selectors: tuple = ()
    constructor: dict | None = None

    def proxy_inputs(self):
        """Reuse the selectors and wire words from the approved source parser."""
        return {"abi": self.abi, "selectors": self.selectors, "ast": {"contract": self.contract}}

    @property
    def parameterized(self):
        return any(x["type"] == "constructor" for x in self.abi)

    @property
    def parser(self):
        return "DSL.Source.Factory.parse" if self.parameterized else "DSL.Source.parse"

    @property
    def constructor_kind(self):
        return "batch" if self.batch else "parameter" if self.parameterized else None

    @property
    def introduction(self):
        return "." + (self.constructor_kind or "fixed")

    @classmethod
    def read(cls, source, package, *, trust=None):
        raw = source.read_bytes()
        return cls._read(raw, checker.parse(raw), package, trust)

    @classmethod
    def _read(cls, raw, parsed, package, trust, targets=None):
        init, runtime, proof, _ = checker.linked_evidence(package, raw, parsed, trust, price_targets=targets)
        image = checker.checked_image(package, parsed)
        fees = ()
        if proof.startswith(b"import Hence.IR.Auto.FrameGas\n"):
            from auto_gas import limits
            fees = tuple(limits(image, parsed["ast"]["contract"]["methods"]))
        return cls(raw, parsed["abi"], init, runtime, proof.decode(), image.slots,
                   auto_parameter.batch(parsed), image.packing, parsed["ast"]["contract"], image.wide,
                   image.derived, image.banks, fees, tuple(parsed["selectors"]), parsed.get("constructor"))


def read_pair(old, first, new, second, *, trust=None, targets=None):
    earlier, later = old.read_bytes(), new.read_bytes()
    a, b = checker.parse_many(earlier, later)
    return (Artifact._read(earlier, a, first, trust, targets),
            Artifact._read(later, b, second, trust, targets))


def read_hex(path, limit):
    """Migration and viewer files are bare lowercase hex with a final newline."""
    auto_trust.regular(path)
    with path.open("rb") as stream:
        raw = stream.read(2 * limit + 2)
    if len(raw) > 2 * limit + 1 or not re.fullmatch(rb"(?:[0-9a-f]{2})+\n", raw):
        raise ValueError(f"expected canonical hex up to {limit} bytes in {path}")
    return bytes.fromhex(raw.decode("ascii"))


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


def interface(a, b, *, keep_abi=False, keep_behavior=False, migrate_layout=False, execution=None,
              migration_proxy=None, relay_layout=None, deployment=None, placement=None,
              readers=(), reader_sites=(), funded=False, expected=False):
    if relay_layout is not None and migration_proxy is None:
        raise ValueError("bounded relay requires a migration proxy")
    if funded and not readers and not keep_behavior:
        raise ValueError("--funded requires --migration-reader or --keep-behavior")
    if funded and placement is None:
        raise ValueError("--funded requires --migration-create")
    if readers and placement is None:
        raise ValueError("--migration-reader requires --migration-create")
    if (readers or funded) and relay_layout is None:
        raise ValueError("reader and funded certificates require a bounded relay")
    if placement is not None:
        if deployment is None:
            raise ValueError("--migration-create requires --migration-init")
        sender, nonce, target = placement
        if (any(type(a) is not int or not 10 < a < 2**160 for a in (sender, target))
                or type(nonce) is not int or not 0 <= nonce <= 2**64 - 4):
            raise ValueError("invalid CREATE placement")
    static = a.parameterized or b.parameterized
    if deployment is not None:
        if migration_proxy is None:
            raise ValueError("--migration-init requires --migration-proxy")
        if static and relay_layout is None:
            raise ValueError("legacy deployments require argument-free constructors")
        if static and funded and keep_behavior:
            raise ValueError("--funded with --keep-behavior requires argument-free constructors")
    if migration_proxy is not None and execution is None:
        raise ValueError("--migration-proxy requires --migration-code")
    if execution is not None and not migrate_layout:
        raise ValueError("--migration-code requires --migrate-layout")
    flags = " ".join(str(x.parameterized).lower() for x in (a, b))
    if migrate_layout:
        import auto_recode
        params = auto_recode.request(a, b) if expected else "Earlier.layout Later.layout migration"
        abi = str(keep_abi or keep_behavior).lower()
        params = f"{params} {abi} {str(keep_behavior).lower()}"
        if deployment is None or static:
            params += " " + flags
        if execution is not None:
            import auto_migration
            cap, _ = auto_migration.trace(execution, proxy=migration_proxy, layout=relay_layout, bound_image=True)
            code = list(execution) if expected else "migrationCode"
            if migration_proxy is not None:
                addresses = " ".join(map(str, migration_proxy))
                family = "Bounded" if relay_layout is not None else "Proxy"
                if deployment is not None:
                    init = list(deployment) if expected else "proxyCreation"
                    subject = (f"{family}Deployment" if placement is None else
                               f"{family}Sequence {sender} {nonce} {target}")
                    module = "Hence.IR.Auto." + ("BoundedDeploy" if relay_layout is not None else "MigrationDeploy")
                    if static:
                        module = "Hence.IR.Auto.StaticDeployment"
                        route = "none" if placement is None else f"(some ({sender}, {nonce}, {target}))"
                        subject = f"StaticDeployment {route}"
                    if readers or funded:
                        import auto_reader
                        module = "Hence.IR.Auto.StaticReaders" if static else "Hence.IR.Auto.MigrationReader"
                        if funded:
                            module += "Gas"
                            if keep_behavior:
                                module = "Hence.IR.Auto.MigrationRights"
                                if readers:
                                    module = "Hence.IR.Auto.MigrationClients"
                                    if len(reader_sites) != len(readers) or any(
                                            type(s) is not int or not 10 < s < 2**160 for s in reader_sites):
                                        raise ValueError("expected one ordinary CREATE address per reader")
                            subject = auto_reader.funding(readers, a, b, expected, keep_behavior, reader_sites)
                        else:
                            name = "StaticReaders" if static else "ProxyReaders"
                            subject = f"{name} {auto_reader.request(readers, expected)}"
                        subject += f" {sender} {nonce} {target}"
                    return module, f"{subject} {init} {code} {addresses} {cap} {params}"
                module = "BoundedMigration" if relay_layout is not None else "MigrationCalls"
                return "Hence.IR.Auto." + module, f"{family}Migration {code} {addresses} {cap} {params}"
            return "Hence.IR.Auto.RecodeCode", f"ExecutableMigration {code} {cap} {params}"
        return "Hence.IR.Auto.Recode", f"MigratedVersion {params}"
    if keep_abi or keep_behavior:
        return "Hence.IR.Auto.Retention", f"RetainedVersion {str(keep_behavior).lower()} {flags}"
    return "Hence.IR.Auto.Version", "ReplacementFor " + flags


def assemble(a, b, *, trust=None, keep_abi=False, keep_behavior=False, migrate_layout=False, execution=None,
             migration_proxy=None, relay_layout=None, deployment=None, placement=None,
             readers=(), reader_sites=(), funded=False):
    if not migrate_layout and (set(a.packing) != set(b.packing)
            or any(a.slots[p.low] != b.slots.get(p.low) for p in a.packing)):
        raise ValueError("incompatible packed layout, a migration is required")
    tactics = Tactics(trust)
    # Both programs have their own declarations and layout. No equality is
    # assumed from matching field names or matching slot numbers.
    policy = dict(keep_abi=keep_abi, keep_behavior=keep_behavior, migrate_layout=migrate_layout,
                  execution=execution, migration_proxy=migration_proxy, relay_layout=relay_layout,
                  deployment=deployment, placement=placement)
    module, claim = interface(a, b, **policy, readers=readers, reader_sites=reader_sites, funded=funded)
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
    if relay_layout is not None:
        args = (f"bounds, {args}, Bool.and_eq_true_iff.mpr ⟨relayChecked, by {tactics.closed}⟩, "
                "adminChecked, executes, isolatedEarlier, isolatedLater")
    elif migration_proxy is not None:
        args = f"relay, {args}, rfl, rfl, by {tactics.closed}, executes, isolatedEarlier, isolatedLater"
    witness = f"""{header}⟨{args},
    {a.introduction} Earlier.verified, {b.introduction} Later.verified,
    {evidence}, compatible{extra}⟩"""
    if execution is not None:
        import auto_migration
        compatibility += auto_migration.proof(a, b, execution, tactics, proxy=migration_proxy, layout=relay_layout)
        if migration_proxy is not None:
            import auto_proxy
            compatibility += auto_proxy.isolated("Earlier", tactics) + auto_proxy.isolated("Later", tactics)
            if deployment is not None:
                compatibility += auto_proxy.initialization(deployment, tactics, first=a)
                route = (f"by unfold EVM.Create.Sequence; {tactics.closed}, "
                         f"by {tactics.closed}, by {tactics.closed}")
                if a.parameterized or b.parameterized:
                    witness = auto_proxy.static_launch(a, b, witness, route if placement else None)
                else:
                    witness = "⟨" + witness + ",\n   Earlier.spec, Earlier.assignments, Earlier.verified, initializes⟩"
                    if placement is not None:
                        witness = f"⟨{witness},\n   {route}⟩"
        else:
            witness = "⟨executes, " + witness + "⟩"
    code = []
    for name, item in (("Earlier", a), ("Later", b)):
        prefix, body = item.proof.split("namespace Hence.Generated\n", 1)
        imports.update(line for line in prefix.splitlines() if line)
        code.append(f"namespace Hence.{name}\n" +
                    body.replace("end Hence.Generated", f"end Hence.{name}"))
    if readers or funded:
        import auto_reader
        code.extend(r.client(i, placement[2]) for i, r in enumerate(readers))
        _, sequence = interface(a, b, **policy)
        compatibility += f"""
theorem sequence : {sequence} Earlier.source Earlier.creation Earlier.code
    Later.source Later.creation Later.code :=
  {witness}
"""
        witness = auto_reader.proof(readers, tactics, a, b, funded, keep_behavior).replace("\n", "\n  ")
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


def certify(a, b, proof, *, trust=None, keep_abi=False, keep_behavior=False, migrate_layout=False, execution=None,
             migration_proxy=None, relay_layout=None, deployment=None, placement=None,
             readers=(), reader_sites=(), funded=False):
    module, claim = interface(a, b, keep_abi=keep_abi, keep_behavior=keep_behavior,
                              migrate_layout=migrate_layout, execution=execution,
                              migration_proxy=migration_proxy, relay_layout=relay_layout,
                              deployment=deployment, placement=placement,
                              readers=readers, reader_sites=reader_sites, funded=funded, expected=True)
    abi = "".join(f' ++ "," ++ (DSL.abiJson ((DSL.ViewRouter.description {list(r.source)}).contract '
                  f'{placement[2]}).abi).compress' for r in readers)
    scope = "open EVM\n" if migrate_layout else ""
    first, first_proof = checker.uniqueness(a.parameterized, raw="firstSource", runtime=a.runtime, name="Earlier")
    second, second_proof = checker.uniqueness(b.parameterized, raw="secondSource", runtime=b.runtime, name="Later")
    expected = f"""import {module}
import Hence.DSL.Source.Json
import Hence.DSL.Determinism
import Hence.IR.Auto.Extension
namespace Hence.Request
{scope}set_option maxRecDepth 32000
def firstSource : List Nat := {list(a.raw)}
def secondSource : List Nat := {list(b.raw)}
def Delivery : Prop :=
  IR.Auto.{claim} firstSource {list(a.creation)} {list(a.runtime)}
    secondSource {list(b.creation)} {list(b.runtime)} ∧
  {first} ∧
  {second}
def exportABI : IO Unit := match {a.parser} firstSource, {b.parser} secondSource with
  | .ok x, .ok y => IO.println ("ABI [" ++ x.abiJson.compress ++ "," ++ y.abiJson.compress{abi} ++ "]")
  | _, _ => throw (IO.userError "invalid DSL")
#eval exportABI
end Hence.Request
"""
    binding = f"""import Expected
import Certificate
namespace Hence.Request
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem delivered : Delivery :=
  ⟨AutoUpgrade.verified,
    {first_proof},
    {second_proof}⟩
#print axioms delivered
end Hence.Request
"""
    with TemporaryDirectory(dir=checker.WORK) as tmp:
        interfaces = [a.abi, b.abi, *(r.abi for r in readers)]
        inventory = "upgrade-" + claim.split()[0]
        # Reader profiles already specify the exact combined ABI exporter.
        if not readers:
            inventory = (inventory, "abi-factory" if a.parameterized or b.parameterized else "abi-auto")
        return auto_trust.check({"Certificate.lean": proof, "abi.json": json.dumps(interfaces)},
                                Path(tmp), expected, binding, trust, ("Earlier", "Later", "AutoUpgrade"),
                                inventory=inventory)


def upgrade(old, first, new, second, out=None, *, trust=None, keep_abi=False, keep_behavior=False,
            migrate_layout=False, migration_code=None, migration_proxy=None, migration_init=None,
            migration_create=None, migration_readers=(), funded=False, check=False):
    if check and out is None:
        raise ValueError("--check requires --out with an existing upgrade proof")
    if funded and not migration_readers and not keep_behavior:
        raise ValueError("--funded requires --migration-reader or --keep-behavior")
    if funded and migration_create is None:
        raise ValueError("--funded requires --migration-create")
    if migration_readers and migration_create is None:
        raise ValueError("--migration-reader requires --migration-create")
    placement = None
    reader_sites = ()
    if migration_create is not None:
        import auto_proxy
        if migration_proxy is not None:
            raise ValueError("choose either --migration-create or --migration-proxy")
        if migration_init is None or migration_code is None or not migrate_layout:
            raise ValueError("--migration-create requires --migration-init, --migration-code and --migrate-layout")
        migration_proxy, placement = auto_proxy.derive(*migration_create)
        if funded and keep_behavior and migration_readers:
            import auto_reader
            reader_sites = auto_reader.sites(placement, len(migration_readers))
    if migration_init is not None and migration_proxy is None:
        raise ValueError("--migration-init requires --migration-proxy or --migration-create")
    if migration_proxy is not None:
        import auto_proxy
        if migration_code is None:
            raise ValueError("--migration-proxy requires --migration-code")
        auto_proxy.validate(migration_proxy)
    output = auto_trust.ProofOutput(out, trust, check, "upgrade")
    if migration_code is not None:
        if not migrate_layout:
            raise ValueError("--migration-code requires --migrate-layout")
        paths = [] if out is None else [out.resolve()]
        if out is not None and trust:
            paths.append(out.with_name(out.name + ".trust.json").resolve())
        for dest in (migration_code, migration_init):
            if dest is None:
                continue
            if not check:
                auto_trust.check_output(dest, None)
            dest = dest.resolve()
            if any(path == dest or path in dest.parents or dest in path.parents for path in paths):
                raise ValueError("use separate paths for proof, trust report, migration code and initcode")
            paths.append(dest)
    imports = set()
    a, b = read_pair(old, first, new, second, trust=trust, targets=imports)
    policy = dict(keep_abi=keep_abi, keep_behavior=keep_behavior, migrate_layout=migrate_layout)
    # Select the claim before looking at any supplied certificate or runtime.
    layout = None
    if migration_proxy is not None:
        from proxy_runtime import Layout
        layout = Layout.propose(a.proxy_inputs(), b.proxy_inputs())
        policy["relay_layout"] = layout
    if migration_code is not None:
        if check:
            code = read_hex(migration_code, 24576)
        else:
            import auto_migration
            code = auto_migration.runtime(a, b, proxy=migration_proxy)
            if migration_proxy is not None:
                code = layout.runtime(migration_proxy, code)
        if migration_proxy is not None:
            policy["migration_proxy"] = migration_proxy
            if migration_init is not None:
                policy["deployment"] = read_hex(migration_init, 49152) if check else auto_proxy.creation(a, code, layout=layout)
                policy["placement"] = placement
        policy["execution"] = code
    if funded or migration_readers:
        import auto_reader
        policy["funded"] = funded
        policy["reader_sites"] = reader_sites
        peer_trust = trust if (first / "trust.json").is_file() else None
        policy["readers"] = tuple(auto_reader.Reader.read(src, package, a, placement[2], peer_trust, check=check)
                                  for src, package in migration_readers)
    imports.add(interface(a, b, **policy)[0])
    if Tactics(trust).solver:
        imports.add("Hence.Automation.Solver")
    checker.dependencies(*sorted(imports))
    proof = assemble(a, b, trust=trust, **policy)
    output.compare(proof)
    print("Checking both code images and storage compatibility", flush=True)
    try:
        report = certify(a, b, proof, trust=trust, **policy)
    except SystemExit:
        if migration_readers:
            for difference in auto_reader.differences(policy["readers"], a, b):
                print(f"upgrade: {difference}", file=sys.stderr)
        for difference in differences(a, b, keep_abi=keep_abi, keep_behavior=keep_behavior):
            print(f"upgrade: {difference}", file=sys.stderr)
        raise
    output.finish(proof, report)
    if not check:
        for path, key in ((migration_code, "execution"), (migration_init, "deployment")):
            if path is not None:
                path.parent.mkdir(parents=True, exist_ok=True)
                with path.open("x") as f:
                    f.write(policy[key].hex() + "\n")
    if migration_code is not None:
        if migration_proxy is not None:
            print("Proved the one-time upgrade() proxy runtime.", migration_code)
            print(f"Bounded relay ({layout.mode}). Complete ABI requests ignore trailing calldata "
                  "at equal frame gas in both versions.")
            if migration_init is None:
                print("Requires an initialized proxy with version zero and both verified implementations "
                      "installed at the specified addresses. Deployment and initialization are outside this proof.")
            else:
                print("Proved proxy initialization and installation of all three images.", migration_init)
                if a.parameterized or b.parameterized:
                    print("Append canonical ABI constructor arguments separately to each listed image. "
                          "Each tuple must pass its constructor guards. The proxy uses its own inputs and creator.")
                    for label, item in (("FIRST", a), ("SECOND", b), ("PROXY", a)):
                        if item.parameterized:
                            fields = next(x["inputs"] for x in item.abi if x["type"] == "constructor")
                            print(f"  {label}  ({', '.join(x['type'] for x in fields)})")
                if placement is None:
                    print("Use each implementation's creation code at FIRST and SECOND, then this proxy initcode. "
                          "Assumes fresh distinct ordinary addresses, zero value and sufficient gas. "
                          "Address derivation and transaction submission are outside this proof.")
                else:
                    sender, nonce, target = placement
                    print(f"Proved three consecutive CREATE addresses for sender 0x{sender:040x}")
                    for i, (role, addr) in enumerate(zip(("FIRST", "SECOND", "PROXY"),
                                                        (*migration_proxy[1:], target), strict=True)):
                        print(f"  nonce {nonce+i}  {role}  0x{addr:040x}")
                    access = "" if a.parameterized or b.parameterized else ", empty access lists"
                    print(f"Assumes fresh addresses, zero value{access} and sufficient gas. "
                          "No transactions were sent. Nonce management and fees belong to the sender.")
        else:
            print("Proved the exact migration runtime in the storage owner's frame.", migration_code)
            print("WARNING: unguarded runtime only. Never expose as a public upgrade. The caller must authorize, "
                  "invoke once and atomically install the new implementation on success.")
    elif migrate_layout:
        print("Proved the snapshot migration for every admissible state of the earlier layout.")
        print("This certificate covers the storage transform only. It does not execute migration bytecode.")
    else:
        print("Proved in-place storage compatibility for all reachable states.")
    if migration_readers:
        if reader_sites:
            print(f"Proved installation of {len(reader_sites)} supplied reader(s) and availability of each "
                  "after any finite series of direct calls to the proxy and these readers. "
                  "Deploy after the proxy in this order.")
            for i, (reader, site) in enumerate(zip(policy["readers"], reader_sites, strict=True), 1):
                print(f"  nonce {placement[1]+2+i}  READER {i}  0x{site:040x}  gas {max(reader.base, reader.total)}")
        else:
            print(f"Proved successful replies through both proxy versions for {len(migration_readers)} supplied "
                  "reader(s). Requires installed reader, proxy and active implementation and valid proxy storage. "
                  "Reader placement is outside this proof.")
        if funded:
            print("Sufficient reader frame gas for eligible calls when the original DSL returns a value. "
                  "Depth <= 1022 returns that value. Depth >= 1023 reverts with empty data.")
            for index, rows in enumerate(auto_reader.schedule(policy["readers"], a, b), 1):
                for name, left, right in rows:
                    joint = f"  joint {max(left, right)}" if reader_sites else ""
                    print(f"  reader {index}  {name}  before {left}  after {right}{joint}")
        else:
            print("Call availability is outside this proof.")
    if keep_abi or keep_behavior:
        print("Proved retention of the runtime ABI, events and errors.")
    if keep_behavior:
        print("Proved equal DSL plans for prior methods on the same inputs and replies.")
        if funded:
            print("Sufficient proxy frame gas for complete ABI requests when the original DSL succeeds on "
                  "valid active storage with both proxy and implementation installed. "
                  "Depth <= 1023 commits the specified result, state and events. "
                  "Depth >= 1024 reverts with empty data. Appended bytes do not increase the proxy frame budget.")
            scope = "calls to the proxy and these readers" if reader_sites else "proxy calls"
            print(f"After CREATE and any finite series of direct {scope}, the joint budget covers "
                  "either implementation. Minimum left is a lower bound on gas remaining on success at that budget.")
            for name, left, right, budget, floor in auto_reader.joint(a, b):
                print(f"  proxy  {name}  before {left}  after {right}  joint {budget}  minimum left {floor}")
    if migration_proxy is None:
        print("The switch of implementation and its authorization are outside this certificate.")
