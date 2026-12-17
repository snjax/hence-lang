"""Replay two Fixed projects and a client upgrade from trusted project manifests.

Both client histories share the actual storage at replacement. Optional
scopes add checked key sets and token books. With --proxy-config, a separate
provider theorem spans a real upgrade() call to the generated wrapper.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import auto_trust
import fixed_project as project
import fixed_pair_certificate
import fixed_proxy
import fixed_project_replay as network
import fixed_roles
import fixed_upgrade as upgrade
import fixed_upgrade_books as books
import fixed_views as views
import guarded_providers
from verify import unique
from verify_pair_bundle import compare


def read(source, candidates, trust):
    # The caller supplies both manifests and all their inputs independently.
    # Never use files in either delivery as source text, rules or a scope.
    def outside(path):
        if any(path.resolve().is_relative_to(root.resolve()) for root in candidates):
            raise ValueError("supply trusted project inputs outside the candidate directories")

    outside(source)
    spec = json.loads(source.read_text(), object_pairs_hook=unique)

    def check(obj):
        if isinstance(obj, dict):
            for value in obj.values():
                check(value)
        elif isinstance(obj, str):
            outside(source.parent / obj)

    if isinstance(spec, dict):
        check({k: v for k, v in spec.items() if k not in ("optimization", "history")})
        if isinstance(spec.get("history"), dict):
            check(spec["history"].get("file"))
            replay = spec["history"].get("replay")
            if isinstance(replay, list):
                for entry in replay:
                    if isinstance(entry, dict):
                        check(entry.get("file"))
                        check(entry.get("gas"))
    plan = project.read(source)
    fixed_roles.validate(plan.rules.tokens)
    for path in plan.paths:
        views.validate("explain", path, None, trust)
    programs = [path.read_text() for path in plan.paths]
    if not views.pair_layout(programs[0]):
        raise ValueError("expected a pair-table client on both sides")
    return plan, programs


def compatible(first, second):
    old, earlier = first
    new, later = second
    if old.roles != new.roles or old.rules != new.rules:
        raise ValueError("the token roles, provider assignment and flow rules must be unchanged")
    if earlier[1:] != later[1:] or [p.stem for p in old.paths[1:]] != [p.stem for p in new.paths[1:]]:
        raise ValueError("provider contracts must be unchanged")
    if {k: v["rules"] for k, v in old.checks.items()} != {k: v["rules"] for k, v in new.checks.items()}:
        raise ValueError("additional project rules must be unchanged")
    # PairScope.Both decodes the union under *both* ABIs, including any
    # request that first acquires a meaning after replacement.
    rows = (row for plan in (old, new) for opt in [dict(requests=plan.requests), *plan.checks.values()]
            for row in opt["requests"] or ())
    return list(dict.fromkeys(rows)) or None


def roles(version, plan, items):
    """Reconstruct the same field partition as in the two linked proofs."""
    ns = f"_root_.{version}DSL.{items[0][1]}"
    prefix, layout = views.inference_layout(version, True)
    decls = [f"""namespace {version}Peers
def addresses (s : {ns}.State) :=
  (infer_targets {ns}.methods using {prefix} at s) ++
  (infer_call_targets {ns}.methods using {layout} at s)
def requests :=
  (infer_interfaces {ns}.methods using {prefix}) ++
  (infer_call_interfaces {ns}.methods using {layout})"""]
    for i, (_, _, files) in enumerate(items[1:], 1):
        for key in ("creation", "runtime"):
            code = list(bytes.fromhex(files[key + ".hex"]))
            decls.append(f"def {key}{i} : Bytes := {code}")
    rows = []
    for j, (field, i) in enumerate(zip(plan.rules.tokens, plan.indices, strict=True)):
        decls.append(f"def role{j} := infer_role {ns}.State.{field} from addresses with requests")
        rows.append(f'("{field}", s.{field}, role{j}, creation{i}, runtime{i})')
    decls.append(f"""def targets (s : {ns}.State) : List Nat := [{", ".join("s." + f for f in plan.rules.tokens)}]
def roles := [{", ".join(f"role{j}" for j in range(len(rows)))}]
def images := [{", ".join(f"runtime{i}" for i in plan.indices)}]
def assigned (s : {ns}.State) : List (String × Nat × List Header × Bytes × Bytes) :=
  [{", ".join(rows)}]
end {version}Peers""")
    return "\n".join(decls)


class Mixed:
    """Extra declarations and obligations inside the same client Delivery."""

    modules = ("IR.Auto.InferRoles", "IR.Auto.Batch.PairMixedUpgrade", "IR.Auto.Batch.RoleNetwork",
               "IR.Auto.Batch.PairUpgradeBooks", "IR.Auto.Batch.ProjectTemplate",
               "IR.Auto.Batch.ProjectProviders")

    def __init__(self, assignments, groups, plans, trust, *, scoped, proxy=None):
        self.proxy = proxy
        if proxy:
            self.modules += proxy.modules
            proxy.prepare(groups[0][0])
        self.plan = plans[0]
        self.trust = trust
        self.scoped = scoped
        self.peer_requests = books.combined_scope(plans) if scoped else []
        self.providers = groups[0][1:]
        self.declarations = "open EVM IR.Auto.FrameProof DSL.Fixed\n" + assignments
        proof = ["open IR.Auto.FrameProof"]
        actions = fixed_roles.ACTIONS
        for version, plan, items in zip(upgrade.VERSIONS, plans, groups, strict=True):
            methods = f"_root_.{version}DSL.{items[0][1]}.methods"
            targets = version + "Peers.targets"
            names = ", ".join(f"{version}Peers.role{i}" for i in range(len(plan.rules.tokens)))
            proof.append(f"""theorem fixed{version} : FixedPeers {targets} {methods} := by
  verify_peers {methods} with {targets} {actions} {actions}
theorem routes{version} : Routes {version}Peers.roles {targets} {methods} := by
  verify_routes {methods} with {targets} and {version}Peers.roles [{names}, {actions[1:-1]}]""")
        proof.append(f"""theorem supplied :
    Remote.Supplies EarlierPeers.roles EarlierPeers.images ∧
    Remote.Services Remote.quiet EarlierPeers.roles EarlierPeers.images :=
  Remote.networkPeers.sound (by {auto_trust.Tactics(trust).closed})
""")
        self.proof = "\n".join(proof)

    def accounts(self, specs, abi, replacement):
        self.peer_specs = specs
        if not self.peer_requests:
            return
        spec, proof = books.generate(self.plan, specs, abi, self.peer_requests, replacement, self.trust,
                                     providers=self.providers)
        self.declarations += spec
        self.proof += proof
        self.witness = "accounts, " + self.witness

    def provider_histories(self, records, deploys, closed, model, term):
        """Share one set of certified method partitions for each distinct provider image."""
        binders, witnesses, conditions, claims, terms = [], [], [], [], []
        inputs = {}
        for i, (v, name, _, code, _) in enumerate(self.peer_specs, 1):
            mode, _ = fixed_pair_certificate.entry_proof(bytes(code), local=True)
            p = inputs[i] = guarded_providers.Provider(i, v, name, mode)
            binders.append(p.binders)
            witnesses.extend(p.witnesses)
            conditions.append(f"← {v}.safe_eq")
            claims.append(f"PairCertificate {p.args()}")
            terms.append(f"{v}.certified")
            if not self.peer_requests:  # Otherwise the account checker already proves this.
                self.proof += (f"theorem leaf{i} : World.Execution.Coverage.localOnly EarlierPeers.runtime{i} "
                               f"= true := by {closed}\n")
            if mode:
                self.proof += (f"theorem clearImage{i} : ServiceReplay.Unlocked.image EarlierPeers.runtime{i} "
                               f"= true := by {closed}\n")
        txs = (f"(ProjectReplay.ProjectSymbolic.history ((EarlierInit, EarlierImage) :: initialPeers) "
               f"{records} rootDeploy)")
        ns = "ProjectReplay.ProjectNetwork"
        for pos, (i, d) in enumerate(zip(self.plan.indices, deploys, strict=True)):
            p = inputs[i]
            v, args, mode = p.v, p.args(), p.mode
            member, policy = network.role_evidence(pos, i, mode)
            active = f"(ProjectReplay.ProjectSymbolic.active valid rolesMatch {member})"
            rule = (f"({ns}.throughRule (i := {i}) (x := {d}.addr) upgradedCoverage "
                    f"{v}.certified {policy} leaf{i} (by rfl) {member} {active})")
            model = (f"({ns}.combine {model}\n          "
                     f"({ns}.through LaterImage {txs} {d}.addr {args}))")
            term = f"({term}).attach {rule}"
        statement = f"(∃ {' '.join(binders)}, " + " ∧\n    ".join(claims) + " ∧\n    "
        proof = (f"(by\n      refine ⟨{', '.join(witnesses)}, ?_⟩\n"
                 f"      rw [{', '.join(conditions)}]\n      exact ⟨{', '.join(terms)}, ")
        self.provider_inputs = inputs
        return statement, proof, model, term

    def proxy_history(self, name, later, deploys, closed):
        """Keep the implementation CREATEs and wrapper on the same network as the providers."""
        self.declarations += f"""
def proxyConfig : Proof.Account.Proxy.Config := {self.proxy.config}
def proxyInit : Bytes := {list(self.proxy.wrapper)}
def proxyPeers : ProjectReplay.Images :=
  initialPeers ++ [(EarlierInit, EarlierImage), (LaterInit, LaterImage)]
def proxyTargets (a : _root_.{name}.State) :=
  EarlierPeers.targets a ++ [proxyConfig.first.val, proxyConfig.second.val]
"""
        ns = "ProjectReplay.ProjectNetwork"
        host = ns + (".Guarded" if self.proxy.gated else ".Proxy")
        runtime = "proxyConfig.gatedRuntime" if self.proxy.gated else "proxyConfig.runtime"
        validator = host if self.proxy.gated else "PairProxy"
        def check(plan):
            return (f"{validator}.checkTemplate proxyConfig proxyInit {plan} "
                    f"_root_.{name}.methods _root_.{later}.methods = true")

        images = f"((proxyInit, {runtime}) :: proxyPeers)"
        self.proof += f"""
theorem proxyChecked : {check('Earlier.creationPlan')} := by {closed}
theorem proxyCoverage : {images}.all
    (fun i => World.Execution.Coverage.accepts i.2) = true := by {closed}
"""
        all_deploys = [*deploys, "firstImpl", "secondImpl"]
        binders = " ".join(["rootDeploy", *all_deploys])
        records = "[" + ", ".join(all_deploys) + "]"
        peers = list(zip(self.plan.indices, deploys, strict=True))
        first = len(self.plan.paths)
        roles = "[" + ", ".join([*(f"({i}, {d}.addr)" for i, d in peers),
                                  f"({first}, proxyConfig.first)", f"({first + 1}, proxyConfig.second)"]) + "]"
        ps = "ProjectReplay.ProjectSymbolic"
        txs = f"({ps}.history {images} {records} rootDeploy)"
        model = term = None
        for pos, (i, d) in enumerate(peers):
            p = self.provider_inputs[i]
            v, args, mode = p.v, p.args(), p.mode
            member, policy = network.role_evidence(pos, i, mode)
            audit = f"({host}.via proxyConfig {txs} {d}.addr {args})"
            rule = (f"({host}.viaRule (cfg := proxyConfig) (i := {i}) (x := {d}.addr) "
                    f"{v}.certified {policy} leaf{i} (by rfl) {member} "
                    f"({ps}.active valid rolesMatch {member}))")
            model = f"({ns}.combine {model}\n          {audit})" if pos else audit
            term = f"({ns}.Applies.both {term}\n          {rule})" if pos else rule
        claim = f"""{check('pE')} ∧
    Timed.Verified proxyInit {runtime} pE _root_.{name}.init Earlier.slots
      (fun a => Earlier.condition a ∧ Earlier.pairBase a = fun _ _ => 0) ∧
    (∀ {binders} : {ps}.Deploy,
      {ps}.Family proxyInit {runtime} proxyPeers _root_.{name}.init proxyTargets
        {records} rootDeploy {roles} {model}) ∧
    """
        proof = f"""proxyChecked, {host}.template Earlier.certified proxyChecked,
      (fun {binders} =>
        {ps}.family ({host}.template Earlier.certified proxyChecked) proxyCoverage
          (fun valid rolesMatch => {term})), """
        if self.proxy.gated:
            claim += f"{host}.Blocked {runtime} ∧\n    "
            proof += f"{host}.blocked proxyConfig, "
            earlier = fixed_proxy.implementation("Earlier", name)
            newer = fixed_proxy.implementation("Later", later)
            providers = guarded_providers.proofs(
                self.provider_inputs, peers, images, txs, records, network=("proxyPeers", "proxyInit", runtime))
            leaves = ", ".join(f"leaf{i}" for i in dict.fromkeys(self.plan.indices))
            tokens = "[" + ", ".join(f"({i}, {d}.addr)" for i, d in peers) + "]"
            claim += f"""(PairProxy.GuardedProject proxyConfig proxyInit pE _root_.{name}.init
      {earlier} {newer} migrate EarlierPeers.targets EarlierPeers.images ∧
    ∀ {binders} : {ps}.Deploy,
      {ps}.GuardedNetwork proxyConfig proxyInit proxyPeers pE _root_.{name}.init
        {earlier} {newer} migrate {records} rootDeploy {tokens} {first} {first + 1}
        EarlierPeers.targets {providers.domains} {providers.result}) ∧
    """
            for version, client in [("Earlier", name), ("Later", later)]:
                self.proof += f"""
theorem {version}Width : PairProxy.ReplyBound _root_.{client}.methods 100 := by
  verify_reply_bound
"""
            proof += f"""{ps}.withNetwork
      (PairProxy.GuardedMixed.project
        (PairProxy.Delivers.mixedUniversal
          (PairProxy.delivers (PairProxy.Model.verified Earlier.certified)
            (PairProxy.Model.verified Later.certified) compatible
            (PairProxy.relay ({host}.protects proxyConfig Earlier.certified)
              ({host}.protects proxyConfig Later.certified)) EarlierWidth LaterWidth)
          (PairProxy.Model.verified Earlier.certified) ({host}.template Earlier.certified proxyChecked))
        (t₂ := LaterPeers.targets) (roles := EarlierPeers.roles)
        ⟨fixedEarlier, routesEarlier, fixedLater, routesLater, fun _ => rfl, supplied.1⟩)
      (fun linkedProxy {binders} =>
        {ps}.guardedNetwork (a := {providers.concrete_model}) linkedProxy
          ({host}.template Earlier.certified proxyChecked) (by decide +kernel)
          (l := EarlierInit) (r := LaterInit) (by rfl) (by rfl) (by rfl)
          (by simp only [EarlierPeers.images, List.all_cons, List.all_nil, {leaves}, Bool.and_true])
          ({ps}.family ({host}.template Earlier.certified proxyChecked) proxyCoverage
            (fun valid rolesMatch => {providers.rule}))
          {providers.resolve}), """
        return claim, proof

    def claim(self, args, specs):
        """The same plans and router witnesses appear in both histories and the switch."""
        _, name, boot, runtime, _ = specs[0]
        _, later, next_boot, replacement, _ = specs[1]
        indices = self.plan.indices
        others = "[" + ", ".join(f"(EarlierPeers.creation{i}, EarlierPeers.runtime{i})"
                                  for i in range(1, len(self.plan.paths))) + "]"
        deploys = [f"peer{j}" for j in range(len(indices))]
        records = "[" + ", ".join(deploys) + "]"
        roles = "[" + ", ".join(f"({i}, {d}.addr)" for i, d in zip(indices, deploys, strict=True)) + "]"
        binders = " ".join(["rootDeploy", *deploys])
        self.declarations += f"""
def EarlierInit : Bytes := {boot}
def EarlierImage : Bytes := {runtime}
def LaterInit : Bytes := {next_boot}
def LaterImage : Bytes := {replacement}
def initialPeers : ProjectReplay.Images := {others}

/-- Fields taking over reserved slots initially read zero. Projecting
    back preserves every role even after those fields have changed. -/
def ReservedTransition : Prop :=
  (∀ a, (pair_fields _root_.{later}.State) (migrate a) =
    (pair_fields _root_.{name}.State) a ++
      List.replicate (pair_reserved _root_.{name}.State - pair_reserved _root_.{later}.State) 0) ∧
  (∀ b, EarlierPeers.assigned (projectState b) = LaterPeers.assigned b)
"""
        closed = auto_trust.Tactics(self.trust).closed
        self.proof += f"""
theorem initialCoverage :
    ((EarlierInit, EarlierImage) :: initialPeers).all
      (fun i => World.Execution.Coverage.accepts i.2) = true := by {closed}
theorem upgradedCoverage : World.Execution.Coverage.accepts LaterImage = true := by {closed}
"""
        head, evidence, model, result = self.provider_histories(
            records, deploys, closed, f"(ProjectReplay.ProjectNetwork.continuation {args})",
            "(prior.2.upgrade Earlier.certified compatible).continueWith Later.certified upgradedCoverage")
        if self.proxy:
            claim, proof = self.proxy_history(name, later, deploys, closed)
            head += claim
            evidence += proof
        online = "ReservedTransition ∧\n    " + head + f"""(∀ {binders} : ProjectReplay.ProjectSymbolic.Deploy,
      ProjectReplay.ProjectSymbolic.Family EarlierInit EarlierImage initialPeers
        _root_.{name}.init EarlierPeers.targets {records} rootDeploy {roles}
        {model}))"""
        term = "⟨fun _ => rfl, fun _ => rfl⟩, " + evidence + f"""(fun {binders} valid rolesMatch selected =>
        let prior := ProjectReplay.ProjectSymbolic.family (ps := {records}) (c := rootDeploy)
          (targets := EarlierPeers.targets) (declared := {roles})
          Earlier.certified.installed initialCoverage
          (fun _ _ => ProjectReplay.ProjectNetwork.clientRule Earlier.certified) valid rolesMatch selected
        ⟨prior.1, {result}⟩)⟩)"""
        if not self.scoped:
            self.witness = term
            return online
        self.witness = term + ", " + self.witness
        accounts = "TokenAccounts ∧\n    " if self.peer_requests else ""
        return online + " ∧\n    " + accounts + f"""Remote.Supplies EarlierPeers.roles EarlierPeers.images ∧
    Remote.Services Remote.quiet EarlierPeers.roles EarlierPeers.images ∧
    Asset.MixedUpgrade {args}
      EarlierPeers.targets LaterPeers.targets EarlierPeers.roles EarlierPeers.images scopeInputs"""

    witness = """supplied.1, supplied.2,
    Asset.mixedUpgrade compatible Earlier.certified Later.certified
      fixedEarlier routesEarlier fixedLater routesLater (fun _ => rfl) supplied.1 covered"""


class ProviderProxy(fixed_proxy.Template):
    modules = ("IR.Auto.Batch.ProjectProxy",)


class GuardedProxy(ProviderProxy):
    gated = True
    modules = ("IR.Auto.Batch.GuardedNetwork", "IR.Auto.Batch.GuardedUpgrade", "IR.Auto.Batch.GuardedFunding")


def migration(plans, groups, trust, requests, *, proxy=None):
    clients = [items[0] for items in groups]
    assignments = "".join(roles(version, plan, items) + "\n"
                          for version, plan, items in zip(upgrade.VERSIONS, plans, groups, strict=True))
    extra = Mixed(assignments, groups, plans, trust, scoped=bool(requests), proxy=proxy)
    abi, expected, proof, _ = upgrade.assemble(clients, trust, keep_behavior=True, requests=requests, extra=extra)
    expected += project.link.REQUEST_HEAD + "\n"
    expected += """
def ProjectDelivery : Prop :=
  Delivery ∧ ∀ a, EarlierPeers.assigned a = LaterPeers.assigned (migrate a)
end FormalEVM.Request
"""
    binding = """
namespace FormalEVM.Request
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
theorem delivered : ProjectDelivery := ⟨FixedUpgrade.verified, fun _ => rfl⟩
#print axioms delivered
end FormalEVM.Request
"""
    files = {"Certificate.lean": "import Expected\n" + proof, "abi.json": abi}
    providers = [f"Provider{i}" for i in range(1, len(extra.providers) + 1)]
    with TemporaryDirectory() as folder:
        audit = auto_trust.check(files, Path(folder), expected, "import Expected\nimport Certificate\n" + binding,
                                 trust, (*upgrade.VERSIONS, *providers, "FixedUpgrade"))
    return expected + proof + binding, audit


def bind_images(roots, groups):
    """Check every migration input against the rendered files of the linked proofs."""
    for root, items in zip(roots, groups, strict=True):
        for i, (_, _, files) in enumerate(items):
            image = root / (f"provider{i}" if i else "client")
            for key in ("creation.hex", "runtime.hex", "abi.json", "assumptions.json"):
                if ((key in files) != (image / key).exists() or
                        key in files and (image / key).read_bytes() != files[key].encode()):
                    raise ValueError(f"{image.name}/{key} does not match the upgrade proof input")
            if i and root != roots[0]:
                compare(roots[0] / image.name, image)


def verify(old, first, new, second, *, trust=None, out=None, proxy_config=None, gated_proxy=False):
    if gated_proxy and proxy_config is None:
        raise ValueError("--gated-proxy requires --proxy-config ADMIN FIRST SECOND")
    template = GuardedProxy if gated_proxy else ProviderProxy
    proxy = template(proxy_config, trust) if proxy_config is not None else None
    candidates = (first, second)
    for path in candidates:
        if path.is_symlink() or not path.is_dir():
            raise ValueError("expected two project directories")
        if out and out.resolve().is_relative_to(path.resolve()):
            raise ValueError("write the migration proof outside both candidate directories")
    auto_trust.check_output(out, trust)
    sources = [read(path, candidates, trust) for path in (old, new)]
    requests = compatible(*sources)
    plans = [plan for plan, _ in sources]
    modules = upgrade.dependencies(sources[0][1][0], True, bool(requests)) + Mixed.modules
    if proxy:
        modules += proxy.modules
    generated = project.generate_many(sources, trust, extra_modules=modules)
    groups = [result.items for result in generated]
    with TemporaryDirectory() as folder, ThreadPoolExecutor(max_workers=views.workers()) as pool:
        roots = [Path(folder) / name for name in upgrade.VERSIONS]
        for root in roots:
            root.mkdir()
        builds = [pool.submit(project.deliver, plan, result, trust, root)
                  for plan, result, root in zip(plans, generated, roots, strict=True)]
        replay = pool.submit(migration, plans, groups, trust, requests, proxy=proxy)
        for build, root, candidate in zip(builds, roots, candidates, strict=True):
            build.result()
            compare(root, candidate)
        bind_images(roots, groups)
        proof, report = replay.result()
    auto_trust.publish(out, proof, report)
    print("Verified both linked projects independently and preserved provider images, interfaces and addresses.")
    print("Client storage and ABI are preserved. Original methods agree on identical inputs and transcripts.")
    print("Any added scalar fields consume verified zero slots. The two tables keep their locations.")
    print("Fresh deployments and admitted journals cross replacement for the client and every provider.")
    print("DSL histories require separation of each address's combined keys before and after replacement.")
    print("Direct histories require coverage, separated keys and supported child frames in both versions.")
    if requests:
        print(f"Verified pair-key separation for {len(requests)} requests decoded under both client ABIs.")
        print("Mixed execution crosses replacement for direct calls to the client and local-code roots.")
        print("Provider addresses must differ from the client and have the pinned images at deployment.")
    else:
        print("Without a request list, upgradeKeys checks the union of keys from the two actual client histories.")
    peers = books.combined_scope(plans)
    if requests and peers:
        print(f"Token accounts span replacement under the combined provider scope ({len(peers)} requests).")
        print("Provider origins must cover both segments, including direct calls and every child visit.")
    else:
        print("No static allowance domains. Provider histories use the keys of all actual visits.")
    if proxy:
        print("Provider DSL histories also span upgrade() on the generated proxy, including failed calls.")
        print("Both journals require admission and combined key separation per provider, including discarded visits.")
        if proxy.gated:
            print("Locked entries fail, including reads and upgrade(). GuardedNetwork derives admission for")
            print("funded direct requests interleaved across the proxy and its declared local providers.")
            print("Deployment, role and constructor checks are required. Key collisions yield conflict witnesses")
            print("instead of DSL correspondence for the affected scope. Cross-version economics are excluded.")
        else:
            print("Client DSL equivalence under delegation and cross-version economics are outside this theorem.")
    else:
        print("Proxy execution and cross-version economic rules are outside this theorem.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("old_manifest", "old_project", "new_manifest", "new_project"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--trust", choices=auto_trust.POLICIES, help="same policy as both builds, default kernel")
    parser.add_argument("--out", type=Path, help="save the migration theorem and its optional trust report")
    parser.add_argument("--proxy-config", nargs=3, metavar=("ADMIN", "FIRST", "SECOND"),
                        help="verify provider histories across a proxy upgrade at these three 20-byte addresses")
    parser.add_argument("--gated-proxy", action="store_true",
                        help="add a transient lock check before routing all calls, including upgrade()")
    args = parser.parse_args()
    try:
        verify(args.old_manifest, args.old_project, args.new_manifest, args.new_project,
               trust=args.trust, out=args.out, proxy_config=args.proxy_config, gated_proxy=args.gated_proxy)
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        raise SystemExit(str(exc)) from exc


if __name__ == "__main__":
    main()
