"""Token accounting on both sides of a client-only image replacement."""
import auto_trust
import fixed_pair_certificate
import fixed_pair_link as link
import fixed_pair_scope


def combined_scope(plans):
    rows = (row for plan in plans for opt in [dict(peer_requests=plan.peer_requests), *plan.checks.values()]
            for row in opt["peer_requests"] or ())
    return list(dict.fromkeys(rows))


def generate(plan, specs, abi, requests, replacement, trust, *, providers=()):
    """Check every provider replay, common domain and service against one effect law."""
    closed = auto_trust.Tactics(trust).closed
    images = {i: spec[3] for i, spec in enumerate(specs, 1)}
    laws, modes, claims, terms, proof, binders, witnesses = {}, {}, [], [], [], [], []
    for i, ((v, name, _, runtime, _), interface) in enumerate(zip(specs, abi, strict=True), 1):
        mode, _ = fixed_pair_certificate.entry_proof(bytes(runtime), local=True)
        modes[i] = mode
        guarded = "false" if mode else "true"
        code = f"EarlierPeers.runtime{i}"
        boot = f"EarlierPeers.creation{i}"
        methods = f"_root_.{name}.methods"
        source = providers[i - 1][0] if providers else ""
        local = fixed_pair_certificate.no_peers(f"_root_.{name}", source)
        initial = f"({{}} : _root_.{name}.State)"
        base = f"({v}.scalarSlots {initial}).length"
        laws[i] = (f"PairHistory.RespondsAt {guarded} {code} {v}.slots {v}.pairBase {v}.Safe {v}.router "
                   f"{v}.events {methods} {v}.groups {v}.pairReadIds {v}.pairWriteIds")
        binders.append(f"plan{i} router{i} groups{i} rd{i} wr{i}")
        witnesses.extend(f"{v}.{n}" for n in ("creationPlan", "router", "groups", "pairReadIds", "pairWriteIds"))
        visit = f"PairScope.VisitScope {methods}"
        claims += [f"PairCertificate {boot} {code} plan{i} _root_.{name}.init {v}.slots {v}.pairBase "
                   f"{v}.condition router{i} {v}.events {methods} groups{i} rd{i} wr{i}{mode}",
                   f"{visit} rd{i} wr{i} peerInputs",
                   f"Asset.ThroughUpgrade {guarded} {boot} {code} {v}.slots {v}.pairBase {v}.condition "
                   f"{methods} rd{i} wr{i} {base} {v}.accountBase peerInputs replacement P"]
        branch = link.local_branch(i, images, closed)
        policy = "(fun _ => by rfl)" if mode else "(by simp)"
        terms += [f"{v}.certified", f"scope{i}",
                  f"Asset.throughUpgrade {initial} {v}.certified ({local}) "
                  f"{policy} {branch} asset{i} (Asset.physical (fields := {v}.scalarSlots) (fun _ => rfl)) "
                  f"scope{i} distinct{i}"]
        proof.append(link.asset(i, name, interface)[2])
        proof.append(f"""theorem leaf{i} : World.Execution.Coverage.localOnly {code} = true := by
  {closed}
theorem distinct{i} : replacement ≠ {code} := by
  {closed}
theorem scope{i} : {visit} {v}.pairReadIds {v}.pairWriteIds peerInputs := by
  apply PairScope.visits
  {closed}""")
    for k, i in enumerate(plan.indices):
        v, name, *_ = specs[i - 1]
        rule = f"EarlierPeers.role{k}"
        proof.append(f"""theorem matches{k} :
    {rule}.all (fun h => decide (h ∈ _root_.{name}.methods.map Endpoint.header)) = true := by
  {closed}
theorem service{k} : Remote.Service ({laws[i]}) {rule} EarlierPeers.runtime{i} :=
  {v}.certified.service matches{k}{" (fun _ => by rfl)" if modes[i] else ""}""")
    service = "EarlierPeers.roles EarlierPeers.images"
    goals = " ∧\n    ".join(claims)
    spec = f"""def peerInputs : List PairScope.Request := [
  {fixed_pair_scope.literals(requests)}]
def replacement : Bytes := {replacement}
def TokenAccounts : Prop :=
  ∃ P, Remote.Services P {service} ∧
  ∃ {" ".join(binders)},
    {goals}
"""
    safe = ", ".join(f"← {v}.safe_eq" for v, *_ in specs)
    evidence = ",\n    ".join(terms)
    proof.append(f"""theorem accounts : TokenAccounts := by
  refine ⟨({link.combined(laws)}), {link.service_chain(plan.indices, laws)}, {", ".join(witnesses)}, ?_⟩
  rw [{safe}]
  exact ⟨{evidence}⟩
""")
    return spec, "\n".join(proof)
