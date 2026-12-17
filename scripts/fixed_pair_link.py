"""Compose mixed-table packages. Prove each role against its own DSL and actual image."""
import json
import re
from contextlib import ExitStack
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_trust
import fixed_liquidity_rule
import fixed_pair_scope
import fixed_product
import fixed_project_replay
import fixed_roles
import fixed_upgrade
import fixed_views as views


MODULES = (*fixed_roles.MODULES, "IR.Auto.Batch.PairVisitScope", "IR.Auto.Batch.PairScalar",
           "IR.Auto.Batch.Apart", "IR.Auto.Batch.PairNetwork", "IR.Auto.Batch.ProjectAfter")


def dependencies(rules):
    # Variant callers can request the common dependencies with a bool.
    inferred = ("IR.Auto.Batch.FlowCoverage", "IR.Auto.Batch.QuoteCoverage") if getattr(rules, "complete_flows", False) else ()
    return MODULES + inferred + (("IR.Auto.Batch.PairFlow", "IR.Auto.Batch.PairScopedProvider",
                       "IR.Auto.Batch.PairTriple", "IR.Auto.Batch.PairSupply",
                       "IR.Auto.Batch.PairStock", "IR.Auto.Batch.PairMixedResults") if rules else ())


def selection(fields, field):
    index = fields.index(field)
    eq = "same" + ".2" * index + ".1"
    mem = "List.mem_cons_self"
    for _ in range(index):
        mem = f"(List.mem_cons_of_mem _ {mem})"
    return eq, mem


def domains(inputs, distinct, *, scalar, scoped):
    if scalar:
        domain, cover = ".scalar", "⟨rfl, rfl⟩"
    elif scoped:
        domain, cover = "(.scoped clientInputs)", "scope0"
    else:
        domain, cover = ".manual", "True.intro"
    policies, arguments = [domain], [cover]
    for left, right in combinations(inputs, 2):
        for k, (a, b) in enumerate(distinct):
            if (left, right) == (a, b):
                arguments.append(f"apart{k}")
            elif (left, right) == (b, a):
                arguments.append(f"(fun req args a h => (apart{k} req args a h).symm)")
            else:
                continue
            policies.append("true")
            break
        else:
            policies.append("false")
            arguments.append("True.intro")
    names = ("domain", "xy", "xz", "yz")
    hints = " ".join(f"({name} := {term})" for name, term in zip(names, policies))
    return " ".join(policies), hints, " ".join(arguments)


def settlement(row, fields, indices, client, effects, cert, distinct, *, scalar, scoped, mixed, tag=""):
    ids = [indices[fields.index(f)] for f in row.inputs]
    source = " ".join(f"(mixedProvider{i}{tag} rd{i} wr{i} Provider{i}.condition)" if mixed
                      else f"(provider{i}{tag} rd{i} wr{i})" for i in ids)
    audits = " ".join(f"mixed{i}{tag}" if mixed else f"audit{i}{tag}" for i in ids)
    assets = " ".join(f"{client}.State.{f}" for f in row.inputs)
    law = f"Timed.{row.rule.title()}Flow {row.params}"
    policy, hints, arguments = domains(row.inputs, distinct, scalar=scalar, scoped=scoped)
    statement = ("Mixed" if mixed else "") + ("Triple" if len(ids) == 3 else "") + "History"
    lemma = statement[0].lower() + statement[1:]
    claim = (f"Batch.Asset.{statement} init0 image0 p0 {client}.init Client.slots {client}.methods rd0 wr0 "
             f"targets images ({effects}) {source} {row.endpoint} {assets} ({law}) ({row.result}) {policy}")
    eq, mem = zip(*(selection(fields, f) for f in row.inputs), strict=True)
    selected = (f"by intro {'calls ' if mixed else ''}a s same; simp only [targets, List.cons.injEq] at same; "
                f"exact ⟨{','.join((*eq, *mem))}⟩")
    services = "fixed routed supplied services" if mixed else f"({cert}.withServices fixed routed supplied services)"
    term = (f"Asset.{lemma} (header := {row.header}) {hints} {cert} "
            f"{services} "
            f"{audits} ({selected}) ({row.proof}) Asset.{row.rule} {arguments}")
    return claim, term


def asset(i, ns, abi):
    methods = [row["name"] for row in abi if row["type"] == "function"]
    keys = ("balanceOf", "transfer", "transferFrom")
    for name in keys:
        if methods.count(name) != 1:
            raise ValueError(f"could not verify token balances for {ns}, expected one {name} method")
    ids = ", ".join(str(methods.index(name)) for name in keys)
    v, table = f"Provider{i}", f"_root_.{ns}.methods"
    inputs = f"{v}.accountBase {table}"
    # Only the witness depends on the proposed indices. Lean compares the
    # full header and proves the laws over the actual storage projection.
    method = f"Batch.Asset.Standard {inputs}"
    effect = f"Batch.Asset.Settles {inputs} {v}.slots {v}.pairBase {v}.events"
    return [method, effect], [f"asset{i}", f"asset{i}.settles {v}.certified.routed"], f"""
theorem asset{i} : {method} := by
  first
  | verify_asset {table} at {ids}
  | fail "could not verify token balances for {ns}"
"""


def supply(i, ns, abi):
    methods = [row["name"] for row in abi if row["type"] == "function"]
    if methods.count("totalSupply") != 1:
        raise ValueError(f"could not verify LP inventory for {ns}, expected one totalSupply method")
    v, table = f"Provider{i}", f"_root_.{ns}.methods"
    inputs = f"{v}.accountBase {v}.condition {table}"
    return [f"Batch.Asset.Supply {inputs}",
            f"Batch.Asset.SupplyReceipt {inputs} {v}.slots {v}.pairBase {v}.events"], [
                f"supply{i}", f"supply{i}.settles {v}.certified.routed"], f"""
theorem supply{i} : Batch.Asset.Supply {v}.accountBase {v}.Safe {table} := by
  rw [{v}.safe_eq]
  first
  | verify_supply {table} at {methods.index("totalSupply")} using {v}.condition
  | fail "could not verify LP inventory for {ns}"
"""


def inventory_roles(rules):
    return sorted({lp for side, _, _, _, lp, _ in rules.liquidity
                   if side == "seed" and not lp.endswith(fixed_liquidity_rule.CALLER)})


def read_rules(path, fields=None):
    import fixed_rules
    rules = fixed_rules.read(path, external_inventory=True)
    if rules.query is not None or rules.posts or rules.sends or rules.funded:
        raise ValueError("--flow-rules only accepts token, distinct, product and liquidity")
    if fields is not None and set(fields) != set(rules.tokens):
        raise ValueError("--flow-rules needs exactly one token declaration for each --peer field")
    if not rules.products and not rules.liquidity:
        raise ValueError("--flow-rules needs a product or liquidity rule")
    return rules


REQUEST_HEAD = """
namespace FormalEVM.Request
open EVM IR.Auto IR.Auto.Batch IR.Auto.FrameProof DSL.Fixed
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000"""
PROOF_HEAD = """
namespace FormalEVM.PairLink
open EVM IR.Auto IR.Auto.Batch IR.Auto.FrameProof DSL.Fixed Request
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000"""


def assemble(items, fields, indices, trust, distinct, *, requests=None, peer_requests=None, rules=None, observed=None):
    single, _, _ = _assemble(items, fields, indices, trust, distinct, requests=requests,
                             peer_requests=peer_requests, rules=rules, observed=observed)
    return single


def combined(effects):
    if len(effects) == 1:
        return effects[1]
    return "fun a b j f o => " + " ∨ ".join(f"{law} a b j f o" for law in effects.values())


def service_chain(indices, laws):
    services = []
    for k, i in enumerate(indices):
        h = "h" if i == len(laws) else ".inl h"
        for _ in range(1, i):
            h = f".inr ({h})"
        services.append(f"service{k}.weaken (fun _ _ _ _ _ h => {h})" if len(laws) > 1 else f"service{k}")
    chain = "True.intro"
    for service in reversed(services):
        chain = f"And.intro ({service}) ({chain})"
    return chain


def local_branch(i, images, closed):
    # Only the code running at a visited address can update its book.
    # Compose the same replay rule over the disjunction of all providers.
    branches = []
    for j in images:
        if i == j:
            branches.append(f"(PairHistory.here leaf{i})")
        else:
            if images[i] == images[j]:
                raise ValueError("ambiguous provider models for identical runtime bytes. "
                                 "Reuse one source and package for the matching roles")
            branches.append(f"(PairHistory.elsewhere leaf{j} (by {closed}))")
    branch = branches.pop()
    for term in reversed(branches):
        branch = f"(PairHistory.LocalAt.branch {term} {branch})"
    return branch


def catalogues(items, versions, names):
    # Regenerate declarations from local sources, never from ABI JSON supplied
    # by a package. Preserve the certificate text for clients without errors.
    typed = [bool(re.search(r"\berror\b", source)) for source, _, _ in items]
    interfaces = [views.abi_expression(ns, v + ".") if errors else v + ".abi.json"
                  for v, ns, errors in zip(versions, names, typed, strict=True)]
    return typed[0], interfaces


def _assemble(items, fields, indices, trust, distinct, *, requests=None, peer_requests=None, rules=None, observed=None):
    import fixed_pair_certificate
    if rules:
        distinct = (*distinct, *rules.distinct)
    fixed_roles.validate(fields, distinct)
    if len(fields) != len(indices) or set(indices) != set(range(1, len(items))):
        raise ValueError("one local provider for each external role is required")
    scalar = not views.address_modules(items[0][0])
    for i, (source, _, files) in enumerate(items):
        if (i or not scalar) and not views.pair_layout(source):
            raise ValueError("this link requires both a balance and an allowance table in each package")
        policy = json.loads(files.get("assumptions.json", "{}"))
        if bool(policy.get("calls") or policy.get("staticcalls")) != (i == 0):
            raise ValueError("expected an external client and local providers")
    versions = ["Client", *(f"Provider{i}" for i in range(1, len(items)))]
    imports, parts, proofs, specs, names, abi = fixed_upgrade.scope(items, versions, MODULES)
    closed = auto_trust.Tactics(trust).closed
    client = "_root_." + names[0]
    typed_errors, interfaces = catalogues(items, versions, names)
    actions = fixed_roles.ACTIONS
    prefix, layout = views.inference_layout("Client", not scalar)
    cert = "Client.paired" if scalar else "Client.certified"
    if scalar:
        parts.append(f"""namespace FormalEVM.Client
def pairBase (_ : {client}.State) (_ _ : Nat) : Nat := 0
def pairReadIds : List Nat := []
def pairWriteIds : List Nat := []
end FormalEVM.Client""")
        proofs.append(f"""namespace FormalEVM.Client
open IR.Auto.Batch
theorem paired : PairCertificate boot code creationPlan {client}.init slots pairBase Safe router
    events {client}.methods groups pairReadIds pairWriteIds :=
  PairCertificate.scalar certified (by intro s; simp [slots]) preserved bounded
    ⟨queries, updates.2, remotes.2, calls.2, trivial⟩
end FormalEVM.Client""")
    role_names = ", ".join(f"role{i}" for i in range(len(fields)))
    parts.append(f"""{REQUEST_HEAD}
def targets (s : {client}.State) : List Nat := [{", ".join("s." + f for f in fields)}]
def addresses (s : {client}.State) :=
  (infer_targets {client}.methods using {prefix} at s) ++
  (infer_call_targets {client}.methods using {layout} at s)
def requests :=
  (infer_interfaces {client}.methods using {prefix}) ++
  (infer_call_interfaces {client}.methods using {layout})""")
    for i, field in enumerate(fields):
        parts.append(f"def role{i} := infer_role {client}.State.{field} from addresses with requests")
    parts.append(f"def roles := [{role_names}]")
    proofs.append(f"""{PROOF_HEAD}
theorem fixed : FixedPeers targets {client}.methods := by
  first
  | verify_peers {client}.methods with targets {actions} {actions}
  | fail "an external address field is missing or changes on a successful path"
theorem routed : Routes roles targets {client}.methods := by
  verify_routes {client}.methods with targets and roles [{role_names}, {actions[1:-1]}]""")
    clauses, evidence, binders, args, inputs = [], [], [], [], []
    laws, proved, modes = {}, {}, {}
    audits = []
    issuers = sorted({indices[fields.index(f)] for f in inventory_roles(rules)}) if rules else []
    if scalar:
        binders.append("inv0")
        args.append("Client.Safe")
        clauses.append("(∀ s, inv0 s → Client.condition s)")
        evidence.append("fun _ h => h.2")
    for i, (v, ns, boot, runtime, _) in enumerate(specs):
        parts.append(f"def init{i} : Bytes := {boot}\ndef image{i} : Bytes := {runtime}")
        binders.append(f"p{i} r{i} gs{i} rd{i} wr{i}")
        args.extend(f"{v}.{n}" for n in ("creationPlan", "router", "groups", "pairReadIds", "pairWriteIds"))
        inv = "inv0" if scalar and i == 0 else f"{v}.condition"
        decl = f"""init{i} image{i} p{i} _root_.{ns}.init {v}.slots {v}.pairBase
      {inv} r{i} {v}.events _root_.{ns}.methods gs{i} rd{i} wr{i}"""
        inputs.append(decl)
        mode, total = fixed_pair_certificate.entry_proof(bytes(runtime), local=i != 0)
        clauses += [f"Batch.PairCertificate {decl}{mode}",
                    f"p{i}.allowSuffix = {str(views._suffix_hint(bytes(boot))).lower()}"]
        certificate = f"{v}.certified" if i else cert
        evidence += [certificate, "rfl"]
        clauses.append(f"Batch.PairNetwork.Deployments {decl}{mode}")
        evidence.append(fixed_pair_certificate.network_proof(certificate, mode))
        if scalar and i == 0:
            clauses += ["rd0 = []", "wr0 = []"]
            evidence += ["rfl", "rfl"]
        if i:
            modes[i] = mode
            clauses += [f"Batch.PairHistory.Total {decl}{mode}", f"IR.Auto.Coverage.NoPeers _root_.{ns}.methods gs{i}"]
            evidence += [f"{v}.certified.{total}", "IR.Auto.Coverage.NoPeers.ofLocalRows (by rfl)"]
            law = "RespondsAt false" if mode else "Responds"
            effect = f"PairHistory.{law} image{i} {v}.slots {v}.pairBase"
            laws[i] = (f"{effect} {v}.condition r{i} {v}.events _root_.{ns}.methods "
                       f"gs{i} rd{i} wr{i}")
            proved[i] = (f"{effect} {v}.Safe {v}.router {v}.events _root_.{ns}.methods "
                         f"{v}.groups {v}.pairReadIds {v}.pairWriteIds")
    parts.append("def images := [" + ", ".join(f"image{i}" for i in indices) + "]")
    clauses += [f"FixedPeers targets {client}.methods", f"Routes roles targets {client}.methods"]
    evidence += ["fixed", "routed"]

    def finish(delivery, name):
        claim = " ∧\n    ".join(clauses)
        statement = f"""def {delivery} : Prop :=
  ∃ {" ".join(binders)},
    {claim}
#eval IO.println ("ABI " ++ (Lean.toJson [{", ".join(interfaces)}]).compress)
end FormalEVM.Request
"""
        witnesses = ",\n    ".join(evidence)
        proof = f"""theorem {name} : {delivery} := by
  refine ⟨{", ".join(args)}, ?_⟩
  rw [{", ".join("← " + v + ".safe_eq" for v in versions[int(scalar):])}]
  exact ⟨{witnesses}⟩
end FormalEVM.PairLink
"""
        binding = f"""
namespace FormalEVM.Request
set_option maxRecDepth 64000
theorem delivered : {delivery} := PairLink.{name}
#print axioms delivered
end FormalEVM.Request
"""
        return statement, proof, binding

    # Only invariant facts and their proofs enter the shared modules.
    common, verified, request = finish("BaseDelivery", "baseVerified")
    spec_head, proof_head = "\n".join(parts), "\n".join(proofs)
    base_parts = (json.dumps(abi), "\n".join([*imports, spec_head, common]),
                  proof_head + "\n" + verified, request, (*versions, "PairLink"))
    parts, proofs = [], []
    for k, (left, right) in enumerate(distinct):
        clauses.append(f"Timed.DeployedApart init0 image0 p0 {client}.init {client}.State.{left} {client}.State.{right}")
        proofs.append(f"""theorem apart{k} : Timed.Initially {client}.init (fun a => a.{left} ≠ a.{right}) := by
  first | verify_apart {client}.init | fail "could not verify --distinct {left} {right}"
""")
        evidence.append(f'{cert}.installed.deployedApart apart{k}')
    for k, (field, i) in enumerate(zip(fields, indices, strict=True)):
        check = f"role{k}.all (fun h => decide (h ∈ _root_.{names[i]}.methods.map Endpoint.header)) = true"
        clauses += [check, f"Remote.Service ({laws[i]}) role{k} image{i}"]
        evidence += [f"matches{k}", f"service{k}"]
        proofs.append(f"""theorem matches{k} : {check} := by
  first | {closed} | fail "provider ABI mismatch at {field}"
theorem service{k} : Remote.Service ({proved[i]}) role{k} image{i} :=
  {versions[i]}.certified.service matches{k}{" (fun _ => by rfl)" if modes[i] else ""}""")

    clauses += ["Remote.Supplies roles images", f"Remote.Services ({combined(laws)}) roles images",
                f"Batch.PairHistory.WithRoles {inputs[0]} targets images",
                f"Batch.PairHistory.WithServices {inputs[0]} targets images ({combined(laws)})"]
    evidence += ["supplied", "services", f"{cert}.withRoles fixed routed supplied",
                 f"{cert}.withServices fixed routed supplied services"]
    for i in laws:
        proofs.append(f"""theorem leaf{i} : World.Execution.Coverage.localOnly image{i} = true := by
  {closed}""")
    for rows, label in ((requests, "clientInputs"), (peer_requests, "peerInputs")):
        if rows is not None:
            parts.append(f"def {label} : List PairScope.Request := [\n  {fixed_pair_scope.literals(rows)}]")
    # Preserve the unrestricted proofs alongside the specialization for
    # the exact transaction projection. Never widen an explicit scope.
    executing = isinstance(observed, fixed_project_replay.InputReplay)
    infer_client = executing and requests is None and not scalar
    infer_peers = executing and peer_requests is None
    # Explicit scopes discharge separation on a finite set. Keep a
    # second, conditional theorem for keys outside that set, using
    # precisely the same certificate witnesses as the scoped theorem.
    general = rules and (peer_requests is not None or (requests is not None and not scalar))
    general_tag = "General" if peer_requests is not None else ""
    general_claims, general_terms = [], []
    extra_parts = []
    for i in laws:
        branch = local_branch(i, {k: specs[k][3] for k in laws}, closed)
        mode = modes[i]
        origin = "Activation" if mode else "History"
        suffix = " (by rfl)" if mode else ""

        def tracked(effects):
            law = "RespondsAt false" if mode else "Responds"
            goal = effects[i].replace(f"PairHistory.{law}", "PairHistory.Tracks", 1)
            return f"{goal} ({combined(effects)}){mode}"

        clauses.append(tracked(laws))
        evidence.append(f"tracked{i}")
        clauses.append(f"Batch.PairHistory.From{origin} {inputs[i]} ({combined(laws)})")
        evidence.append(f"PairHistory.from{origin} ({{}} : _root_.{names[i]}.State) "
                        f"{versions[i]}.certified (IR.Auto.Coverage.NoPeers.ofLocalRows (by rfl)) tracked{i}{suffix}")
        proofs.append(f"""theorem tracked{i} : {tracked(proved)} :=
  PairHistory.tracks {branch}""")
        if rules:
            v = versions[i]
            base = f"({v}.scalarSlots ({{}} : _root_.{names[i]}.State)).length"
            guarded = "false" if mode else "true"
            history = evidence[-1]
            physical = f"Asset.physical (fields := {v}.scalarSlots) (fun _ => rfl)"
            net = (f"Asset.net (safe := {v}.Safe) {branch} "
                   f"(asset{i}.settles {v}.certified.routed)")
            clauses += [f"Batch.Asset.Physical {v}.accountBase {v}.slots {base}",
                        f"Batch.Asset.Matches {v}.accountBase {guarded} image{i} {v}.slots "
                        f"{v}.pairBase r{i} {v}.events _root_.{names[i]}.methods gs{i} rd{i} wr{i} "
                        f"({combined(laws)})"]
            evidence += [physical, net]

            def provider_proofs(defs, label, tag="", claims=clauses, terms=evidence):
                scoped = label is not None
                provider, audit = ("scopedProvider", "scopedAudit") if scoped else ("provider", "audit")
                defs.append(f"def provider{i}{tag} (r w : List Nat) := Asset.{provider} init{i} image{i} "
                             f"_root_.{names[i]}.methods r w {base}" + (f" {label}" if scoped else ""))
                claims.append(f"Batch.Asset.Complete (provider{i}{tag} rd{i} wr{i}) ({combined(laws)})")
                terms.append(f"audit{i}{tag}")
                params = (f"(book := {v}.accountBase) (slots := {v}.slots) "
                          f"(pairs := {v}.pairBase) (safe := {v}.Safe) (p := {v}.router) "
                          f"(gs := {v}.groups) (events := {v}.events) (guarded := {guarded}) "
                          f"(plan := {v}.creationPlan) (ctor := _root_.{names[i]}.init) ")
                source = f"(provider{i}{tag} {v}.pairReadIds {v}.pairWriteIds)"
                audits.append(f"theorem audit{i}{tag} : Asset.Complete {source} ({combined(proved)}) :=\n  "
                              f"Asset.{audit} {params}({physical}) ({net}) ({history})"
                              + (f" scope{i}" if scoped else ""))
                mixed = "mixedScoped" if scoped else "mixed"
                defs.append(f"def mixedProvider{i}{tag} (r w : List Nat) (safe : _root_.{names[i]}.State → Prop) := "
                             f"Asset.{mixed}Provider init{i} image{i} _root_.{names[i]}.methods r w "
                             f"{base} {v}.accountBase safe" + (f" {label}" if scoped else ""))
                claims.append(f"Batch.Asset.MixedComplete (mixedProvider{i}{tag} rd{i} wr{i} {v}.condition) "
                               f"({combined(laws)})")
                terms.append(f"mixed{i}{tag}")
                policy = "(fun _ => by rfl)" if mode else "(by simp)"
                msrc = f"(mixedProvider{i}{tag} {v}.pairReadIds {v}.pairWriteIds {v}.Safe)"
                margs = (f"({{}} : _root_.{names[i]}.State) {v}.certified "
                         f"(IR.Auto.Coverage.NoPeers.ofLocalRows (by rfl)) {policy} "
                         f"{branch} asset{i} ({physical})" + (f" scope{i}" if scoped else ""))
                audits.append(f"theorem mixed{i}{tag} : Asset.MixedComplete {msrc} ({combined(proved)}) :=\n  "
                              f"Asset.{mixed}Audit {margs}")
                if i in issuers:
                    claims.append(f"Batch.Asset.MixedCheckedStock (mixedProvider{i}{tag} rd{i} wr{i} {v}.condition) "
                                   f"({combined(laws)})")
                    terms.append(f"mixedStock{i}{tag}")
                    audits.append(f"theorem mixedStock{i}{tag} : Asset.MixedCheckedStock {msrc} "
                                  f"({combined(proved)}) :=\n  Asset.{mixed}CheckStock {margs} "
                                  f"(supply{i}.settles {v}.certified.routed)")
                    claims.append(f"Batch.Asset.CheckedStock (provider{i}{tag} rd{i} wr{i}) ({combined(laws)})")
                    terms.append(f"stock{i}{tag}")
                    keys, check = (f"(some {label})", f"scope{i}") if scoped else ("none", "True.intro")
                    audits.append(f"theorem stock{i}{tag} : Asset.CheckedStock {source} ({combined(proved)}) :=\n  "
                                  f"Asset.checkStock {params}(boot := init{i}) (code := image{i}) "
                                  f"(ds := _root_.{names[i]}.methods) (r := {v}.pairReadIds) "
                                  f"(w := {v}.pairWriteIds) (base := {base}) {keys} ({physical}) {branch} "
                                  f"(asset{i}.settles {v}.certified.routed) "
                                  f"(supply{i}.settles {v}.certified.routed) ({history}) {check}")

            provider_proofs(parts, "peerInputs" if peer_requests is not None else None)
            if peer_requests is not None:
                provider_proofs(parts, None, general_tag, general_claims, general_terms)
            if infer_peers:
                provider_proofs(extra_parts, f"peerInputs{i}", "Observed")
    for i, mode in modes.items():
        if mode:
            proofs.append(f"theorem clearImage{i} : ServiceReplay.Unlocked.image image{i} = true "
                          f":= by {closed}")
    definition, check, theorem, term = fixed_project_replay.family(indices, inputs, modes, cert, closed, client)
    parts.append(definition)
    proofs.append(check)
    admission = fixed_project_replay.static_admission(indices, modes, cert, client)
    theorem, term = fixed_project_replay.automatic(indices, inputs, modes, names, (theorem, term), admission)
    clauses.append(theorem)
    evidence.append(term)
    if observed:
        for k, replay in enumerate(observed.replays):
            definition, claim, proof, term = replay.render(
                k, fields, indices, client, closed, tables=not scalar, typed_errors=typed_errors,
                slots="Client.slots" if scalar else "Client.scalarSlots")
            parts.append(definition)
            clauses.append(claim)
            proofs.append(proof)
            evidence.append(term)
            claim, proof, term = replay.continuations(k, fields, indices, inputs, modes, cert, closed, names)
            clauses.append(claim)
            proofs.append(proof)
            evidence.append(term)
    for rows, label, ids, predicate, lemma in (
        (requests, "clientInputs", [0], "Covered", "requests"),
        (peer_requests, "peerInputs", laws, "VisitScope", "visits"),
    ):
        inferred = infer_client if label == "clientInputs" else infer_peers
        if rows is None and not inferred:
            continue
        for i in ids:
            if inferred:
                label = f"peerInputs{i}" if i else "clientInputs"
                parts.append(f"def {label} := ProjectReplay.requests trace0 {i}")
            v = versions[i]
            cond = f"PairScope.{predicate} _root_.{names[i]}.methods"
            clauses.append(f"Batch.{cond} rd{i} wr{i} {label}")
            proofs.append(f"""theorem scope{i} : {cond} {v}.pairReadIds {v}.pairWriteIds {label} := by
  apply PairScope.{lemma}
  {closed}""")
            evidence.append(f"scope{i}")
            if inferred:
                minimal = f"PairScope.Minimal _root_.{names[i]}.methods"
                journal = f"(ProjectReplay.requests trace0 {i})"
                clauses.append(f"Batch.{minimal} rd{i} wr{i} {label} {journal}")
                evidence.append(f"observedScope{i}")
                proofs.append(f"""theorem observedScope{i} :
    {minimal} {v}.pairReadIds {v}.pairWriteIds {label} {journal} := PairScope.minimal""")
                continue
            if observed is not None:
                obs = f"observed{i}"
                if observed.replays:
                    calls = " ++ ".join(f"ProjectReplay.requests trace{k} {i}"
                                        for k in range(len(observed.replays)))
                else:
                    calls = f"[\n  {fixed_pair_scope.literals(observed.requests[i])}]"
                parts.append(f"def {obs} : List PairScope.Request := {calls}")
                covered = f"PairScope.Contains _root_.{names[i]}.methods"
                clauses.append(f"Batch.{covered} rd{i} wr{i} {label} {obs}")
                evidence.append(f"observedScope{i}")
                proofs.append(f"""theorem observedScope{i} :
    {covered} {v}.pairReadIds {v}.pairWriteIds {label} {obs} := by
  apply PairScope.containsOfAll
  first | {closed} | fail "history exceeds allowance scope for {names[i]}"
""")
            claims, terms, proof = fixed_pair_scope.link_keys(rows, label, i, names[i], v, closed)
            if proof:
                clauses.extend(claims)
                evidence.extend(terms)
                proofs.append(proof)
    parts.extend(extra_parts)
    if rules:
        for i in laws:
            claims, terms, proof = asset(i, names[i], abi[i])
            clauses.extend(claims)
            evidence.extend(terms)
            proofs.append(proof)
        for i in issuers:
            claims, terms, proof = supply(i, names[i], abi[i])
            clauses.extend(claims)
            evidence.extend(terms)
            proofs.append(proof)
        proofs.append(f"""theorem ordered : ∀ d ∈ {client}.methods, Dialogue.Ordered d := by
  verify_dialogues {client}.methods""")
        coverage = []
        for rows, engine in ((rules.products, fixed_product), (rules.liquidity, fixed_liquidity_rule)):
            for row, lemma in engine.obligations(rows, abi[0], client, "init0", "image0", observed=True):
                row = row._replace(proof=row.proof.format(cert=cert))
                if rules.complete_flows:
                    coverage.append(row)
                else:
                    clauses.append(row.claim)
                    evidence.append(row.proof)
                proofs.append(lemma)
                for interleaved in (False, True):
                    statement, term = settlement(row, fields, indices, client, combined(laws), cert,
                                                 distinct, scalar=scalar, scoped=requests is not None,
                                                 mixed=interleaved)
                    clauses.append(statement)
                    evidence.append(term)
                    if infer_client or infer_peers:
                        statement, term = settlement(row, fields, indices, client, combined(laws), cert,
                                                     distinct, scalar=scalar, scoped=True,
                                                     mixed=interleaved, tag="Observed" if infer_peers else "")
                        clauses.append(statement)
                        evidence.append(term)
                    if general:
                        statement, term = settlement(row, fields, indices, client, combined(laws), cert,
                                                     distinct, scalar=scalar, scoped=False,
                                                     mixed=interleaved, tag=general_tag)
                        general_claims.append(statement)
                        general_terms.append(term)
        if general_claims:
            params = ["(p0 : Timed.Plan) (rd0 wr0 : List Nat)"]
            actual = ["p0 rd0 wr0"]
            for i in laws:
                params.append(f"(safe{i} : _root_.{names[i]}.State → Prop) (r{i} : IR.Bucket.Plan) "
                              f"(gs{i} : List (IR.Auto.Coverage.Group _root_.{names[i]}.State)) "
                              f"(rd{i} wr{i} : List Nat)")
                actual.append(f"Provider{i}.condition r{i} gs{i} rd{i} wr{i}")
            # Bind Safe as an argument so that the same rewrites in finish
            # cover both provider domains under the existential witnesses.
            body = " ∧\n    ".join(general_claims)
            for i in laws:
                body = body.replace(f"Provider{i}.condition", f"safe{i}")
            parts.append(f"def GeneralSettlement {' '.join(params)} : Prop :=\n    {body}")
            clauses.append("GeneralSettlement " + " ".join(actual))
            evidence.append("⟨" + ",\n      ".join(general_terms) + "⟩")
        if rules.complete_flows:
            quotes = fixed_product.quote_obligations(rules.quotes, abi[0], client, cert, coverage)
            claim, witness, lemmas = quotes
            clauses.append(claim)
            evidence.append(witness)
            proofs.extend(lemmas)
            # Reuse each individual Flow witness in a single rule table indexed
            # by the actual sequence groups in the bytecode certificate.
            coverage.sort(key=lambda row: row.index)
            entries = ",\n      ".join(f"({r.header}, .{r.rule} {r.params})" for r in coverage)
            clauses.append(f"Batch.PairHistory.CompleteFlows {client}.methods Client.slots Client.pairBase "
                           f"gs0 [\n      {entries}]")
            evidence.append("⟨" + ",\n      ".join(
                [f"⟨{r.endpoint}, rfl, {r.proof}⟩" for r in coverage] + ["True.intro"]) + "⟩")
    statement, verification, binding = finish("Delivery", "verified")
    parts.append(statement)
    chain = service_chain(indices, laws)
    audits_text = "\n".join(audits)
    proofs.append(f"""theorem supplied : Remote.Supplies roles images :=
  Remote.suppliesOfChecks (by {closed})
theorem services : Remote.Services ({combined(proved)}) roles images := {chain}
{audits_text}
{verification}""")
    spec_tail, proof_tail = "\n".join(parts), "\n".join(proofs)
    # Keep standalone output in exactly the same order, including imports.
    modules = dict.fromkeys("import FormalEVM." + m for m in (*views.MODULES, *dependencies(rules)))
    if observed is not None:
        modules["import FormalEVM.IR.Auto.Batch.PairObserved"] = None
        if observed.replays:
            modules["import FormalEVM.IR.Auto.Batch.ModelReplay"] = None
            modules["import FormalEVM.IR.Auto.Batch.ProjectReceipts"] = None
        if executing:
            modules["import FormalEVM.IR.Auto.Batch.ProjectExecution"] = None
            binding += ('#eval IO.println ("FEM_PROJECT " ++ '
                        '(FormalEVM.IR.Auto.Batch.ProjectReplay.executionReport FormalEVM.Request.trace0).compress)\n')
            images = ",\n  ".join(
                f"FormalEVM.IR.Auto.Batch.ProjectReplay.scopeReport _root_.{names[i]}.methods "
                f"FormalEVM.{v}.pairReadIds FormalEVM.{v}.pairWriteIds FormalEVM.Request.trace0 {i}"
                for i, v in enumerate(versions))
            binding += f'#eval IO.println ("FEM_DOMAINS " ++ (Lean.toJson [{images}]).compress)\n'
    modules.update(imports)
    expected = "\n".join([*modules, spec_head, spec_tail])
    proof = proof_head + "\n" + proof_tail
    single = (json.dumps(abi), expected, proof, binding, (*versions, "PairLink"))
    extra = "".join(m + "\n" for m in modules if m not in imports)
    extension = (extra + "import Expected\n" + REQUEST_HEAD + "\n" + spec_tail,
                 PROOF_HEAD + "\n" + proof_tail, binding)
    return single, base_parts, extension


@dataclass(frozen=True)
class Variant:
    out: Path
    pair_scope: Path | None = None
    peer_scope: Path | None = None
    flow_rules: Path | None = None


@dataclass(frozen=True)
class VariantPlan:
    trust: str | None
    base: tuple
    variants: tuple

    def check(self, folder=None, *, diagnostics=None):
        """Replay a fresh set of modules and return (standalone source, audit) per variant."""
        abi, expected, proof, binding, namespaces = self.base
        jobs = []
        for k, (_, (spec, witness, request)) in enumerate(self.variants):
            prefix = f"Variant{k}"
            cert = f"import {prefix}Expected\nimport Certificate\n" + witness
            request = f"import {prefix}Expected\nimport {prefix}Certificate\n" + request
            request, audit = auto_trust.instrument(request, self.trust, namespaces)
            jobs.append((prefix, spec, cert, request, audit))
        files = {"Certificate.lean": "import Expected\n" + proof, "abi.json": abi}
        with TemporaryDirectory(dir=folder) as private:
            auto_trust.check(files, Path(private), expected, "import Expected\nimport Certificate\n" + binding,
                             self.trust, namespaces, extensions=jobs, extension_diagnostics=diagnostics)
        results = []
        for (source, _), job in zip(self.variants, jobs, strict=True):
            audit = job[-1]
            if self.trust and (audit is None or audit.report is None):
                raise ValueError("missing variant trust report")
            results.append((source, audit.report if audit else None))
        return results


def assemble_variants(items, fields, indices, trust, distinct, options):
    """Assemble regenerated views.join items with a sequence of assemble keyword dicts."""
    base, variants = None, []
    for option in options:
        single, shared, extension = _assemble(items, fields, indices, trust, distinct, **option)
        if base is not None and shared != base:
            raise ValueError("variants must share the same client and provider certificates")
        base = shared
        variants.append(("".join(single[1:4]), extension))
    if base is None:
        raise ValueError("at least one link variant is required")
    return VariantPlan(trust, base, tuple(variants))


def _inputs(client, package, peers):
    inputs, fields, indices = [(client, package)], [], []
    for field, source, folder in peers:
        provider = (Path(source), Path(folder))
        if provider not in inputs[1:]:
            inputs.append(provider)
        fields.append(field)
        indices.append(inputs.index(provider, 1))
    return inputs, fields, indices


def link_variants(client, package, peers, variants, *, trust=None, distinct=()):
    """Check each complete statement, publishing only after all replays and package checks."""
    variants = tuple(variants)
    if not variants:
        raise ValueError("at least one link variant is required")
    inputs, fields, indices = _inputs(client, package, peers)
    options, outputs = [], set()
    for row in variants:
        auto_trust.check_output(row.out, trust)
        paths = [row.out]
        if trust:
            paths.append(row.out.with_name(row.out.name + ".trust.json"))
        for path in paths:
            path = path.resolve()
            if any(p == path or p in path.parents or path in p.parents for p in outputs):
                raise ValueError("link variant outputs overlap")
            outputs.add(path)
        rules = read_rules(row.flow_rules, fields) if row.flow_rules is not None else None
        fixed_roles.validate(fields, (*distinct, *(rules.distinct if rules else ())))
        options.append(dict(requests=fixed_pair_scope.read_link(row.pair_scope) if row.pair_scope is not None else None,
                            peer_requests=fixed_pair_scope.read_link(row.peer_scope) if row.peer_scope is not None else None,
                            rules=rules))

    results = []

    def replay(items, policy):
        results.extend(assemble_variants(items, fields, indices, policy, distinct, options).check())
        return "", None

    modules = dependencies(any(option["rules"] for option in options))
    views.join(inputs, trust, None, modules, replay, direct_providers=True)
    _publish_variants(variants, results)


def _publish_variants(variants, results):
    # Stage beside each destination, then install complete files without
    # overwriting concurrent writers. Roll back only links created by us.
    with ExitStack() as staging:
        files, installed = [], []
        for row, (source, report) in zip(variants, results, strict=True):
            row.out.parent.mkdir(parents=True, exist_ok=True)
            folder = Path(staging.enter_context(TemporaryDirectory(dir=row.out.parent)))
            auto_trust.publish(folder / row.out.name, source, report, announce=False)
            files.extend((path, row.out.parent / path.name) for path in folder.iterdir())
        try:
            for path, target in files:
                target.hardlink_to(path)
                installed.append((path, target))
        except BaseException:
            for path, target in reversed(installed):
                if target.exists() and not target.is_symlink() and target.samefile(path):
                    target.unlink()
            raise


def link(client, package, peers, out, trust, distinct, *, pair_scope=None, peer_scope=None, flow_rules=None,
         infer_flows=False):
    if infer_flows and flow_rules is not None:
        raise ValueError("choose either --flow-rules or --infer-flows")
    requests = fixed_pair_scope.read_link(pair_scope) if pair_scope is not None else None
    peer_requests = fixed_pair_scope.read_link(peer_scope) if peer_scope is not None else None
    inputs, fields, indices = _inputs(client, package, peers)
    if infer_flows:
        from fixed_infer_flows import from_source
        rules = from_source(client, fields=fields, distinct=distinct)
    else:
        rules = read_rules(flow_rules, fields) if flow_rules is not None else None
    if rules:
        fixed_roles.validate(fields, (*distinct, *rules.distinct))

    def replay(items, policy):
        abi, expected, proof, binding, namespaces = assemble(
            items, fields, indices, policy, distinct, requests=requests, peer_requests=peer_requests, rules=rules)
        with TemporaryDirectory() as folder:
            files = {"Certificate.lean": "import Expected\n" + proof, "abi.json": abi}
            report = auto_trust.check(files, Path(folder), expected,
                                      "import Expected\nimport Certificate\n" + binding,
                                      policy, namespaces)
        return expected + proof + binding, report

    views.join(inputs, trust, out, dependencies(rules), replay, direct_providers=True)
    print("Verified client history and Fixed provider receipts for", ", ".join(fields))
    if rules:
        distinct = (*distinct, *rules.distinct)
        if rules.complete_flows:
            print("Verified inferred rules for every sequence method in the bytecode certificate.")
            for view, trade, *_ in rules.quotes:
                print(f"Verified {view} and {trade} agree for equal observed reserves and received amount.")
        print("Verified rules on actual requests, replies and client storage for",
              ", ".join([r[0] for r in rules.products] + [r[1] for r in rules.liquidity]))
        print("Verified balanceOf and exact per-account deltas for successful transfer and transferFrom "
              "on each provider, including rollback of failed parent calls.")
        print("Verified execution and settlement for interleaved pool and direct local calls. "
              "Frames run at their own non-precompile addresses. A receipt may be a revert.")
        settled = [r[0] for r in rules.products] + [
            r[1] for r in rules.liquidity if r[4].endswith(fixed_liquidity_rule.CALLER)]
        if settled:
            print("Verified payments against both token ledgers for", ", ".join(settled))
        external = [r[1] for r in rules.liquidity if not r[4].endswith(fixed_liquidity_rule.CALLER)]
        if external:
            print("Verified payments against both reserve ledgers and the external share ledger for",
                  ", ".join(external))
        if inventory_roles(rules):
            print("Verified successful totalSupply replies equal the sum of account balances for",
                  ", ".join(inventory_roles(rules)))
            print("Verified zero balances for all other holders when the opening balanceOf "
                  "and totalSupply replies agree.")
        groups = [r[1:3] for r in rules.products]
        groups.extend((x, y) if lp.endswith(fixed_liquidity_rule.CALLER) else (x, y, lp)
                      for _, _, x, y, lp, _ in rules.liquidity)
        pending = {tuple(sorted(pair)) for group in groups for pair in combinations(group, 2)}
        pending.difference_update(tuple(sorted(pair)) for pair in distinct)
        if pending:
            print("Requires distinct addresses for", ", ".join(f"{a} and {b}" for a, b in sorted(pending)))
        if rules.liquidity:
            print("Liquidity payment bounds apply when sender differs from the pool.")
    if distinct:
        print("Verified distinct addresses on deployment for", ", ".join(f"{a} and {b}" for a, b in distinct))
    if requests is not None:
        print("Verified client key separation from", len(requests), "requests")
    if peer_requests is not None:
        print("Verified provider key separation from", len(peer_requests),
              "requests for prior, direct and child calls within the inferred key set")
    if rules and (peer_requests is not None or requests is not None):
        print("Additional settlement proof for arbitrary histories requires separation of all accessed keys.")
    if requests is None and views.address_modules(Path(client).read_text()):
        print("Requires separation of all client keys accessed in the history.")
    if peer_requests is None:
        print("Requires separation of all provider keys accessed in the history.")
    print("Requires the installed images and provider deployment histories, including prior direct calls. "
          "Replays parent rollbacks.")
