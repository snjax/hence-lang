"""Join Fixed clients to a different certified provider for each address field."""
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import auto_trust
from fixed_link import join
from fixed_token_link import DEFAULT, interleaved, literal
from fixed_upgrade import scope

MODULES = ("IR.Auto.Batch.RoleValues", "IR.Auto.Batch.RoleHistory", "IR.Auto.InferRoles")
ACTIONS = "[readWord, transfer, transferFrom, send, unchanged]"


def validate(fields):
    if not fields or len(set(fields)) != len(fields):
        raise ValueError("supply a unique field for every external role")
    if not all(re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]*", f) for f in fields):
        raise ValueError("invalid external field name")


def injections(terms):
    """Map each provider proof into its alternative in a right-nested Or."""
    for index, term in enumerate(terms):
        result = "h" if index == len(terms)-1 else ".inl h"
        for _ in range(index):
            result = f".inr ({result})"
        yield f"({term}.service.weaken (fun _ _ _ _ _ h => {result}))"


def observations(client, code, fields, names):
    # One ordered execution. Every invocation has a provider law, including
    # calls later followed by a revert. Entry-state answers are an additional
    # corollary only for endpoints proven free of mutable external requests.
    answers, proofs, laws, services = [], [], [], []
    for i, field in enumerate(fields):
        if i+1 < len(names):
            model = "_root_." + names[i+1]
            answers.append(f"Timed.Calls.GetterAnswers s.{field} role{i} image{i} layout{i} "
                           f"{model}.methods j f tr")
            proofs.append(f"path.getterAnswers values{i} rfl a.{field}")
            laws.append(f"Batch.Local.getterLaw image{i} layout{i} {model}.methods caller req j f o")
            services.append(f"values{i}")
        else:
            answers.append(f"Timed.Calls.TokenAnswers s.{field} role{i} j f tr")
            proofs.append(f"path.tokenAnswers effects{i} a.{field}")
            laws.append("TokenPeer.law tokenBody caller req j f o")
            services.append(f"effects{i}")
    law = " ∨\n  ".join(laws)
    answers = " ∧\n  ".join(answers)
    answer_proof = proofs[0] if len(proofs) == 1 else "⟨" + ", ".join(proofs) + "⟩"
    declarations = f"""def providerLaw : Remote.EffectLaw := fun caller req j f o =>
  {law}
def answers (s : {client}.State) (j : World.Execution.State) (f : World.Frame) (tr : Transcript) :=
  {answers}"""
    claims = [f"Interfaces requests {client}.methods",
              "Remote.Services providerLaw roles images",
              f"Timed.BoundRoles rc {client}.methods gc Client.slots targets images providerLaw",
              f"Timed.ThreadedRoles rc {client}.methods gc Client.slots targets images providerLaw",
              f"""Timed.BoundAnswers {code} rc {client}.methods gc Client.slots
      (Views.ready Client.slots ic) requests targets answers"""]
    witnesses = ["uses", "laws", "Client.certified.boundRoles routed laws",
                 "Client.certified.threadedRoles routed laws", "results"]
    glue = f"""
theorem uses : Interfaces requests {client}.methods := by
  unfold Interfaces
  verify_requests {client}.methods with
    [requests, List.nil_append, List.cons_append, {ACTIONS[1:-1]}]
theorem laws : Remote.Services providerLaw roles images :=
  ⟨{", ".join(injections(services))}, trivial⟩
theorem results : Timed.BoundAnswers Client.code Client.router {client}.methods Client.groups
    Client.slots Client.ready requests targets answers := by
  apply (Client.certified.reads ⟨fixed,uses⟩).answers
  intro a j f final tr path
  exact {answer_proof}
"""
    return declarations, claims, witnesses, glue


def assemble(items, fields, token, trust):
    validate(fields)
    versions = ["Client"] + [f"Peer{i}" for i in range(len(items)-1)]
    modules = MODULES
    imports, parts, proofs, specs, names, abi = scope(items, versions, modules)
    if specs[0][-1] != "TotalWithPeers" or any(s[-1] != "Total" for s in specs[1:]):
        raise ValueError("expected a remote Fixed client and local getter providers")
    if len(fields) < len(items)-1 or bool(token) != (len(fields) >= len(items)):
        raise ValueError("role count differs from provider count")
    closed = auto_trust.Tactics(trust).closed
    client = "_root_." + names[0]
    _, _, boot, code, _ = specs[0]
    targets = ", ".join("s." + f for f in fields)
    roles = [f"role{i}" for i in range(len(fields))]
    decls = [f"""
namespace FormalEVM.Request
open EVM IR.Auto IR.Auto.Batch IR.Auto.FrameProof DSL.Fixed
set_option maxRecDepth 64000
def targets (s : {client}.State) : List Nat := [{targets}]
def addresses (s : {client}.State) :=
  (infer_targets {client}.methods using Client.slots at s) ++
  (infer_call_targets {client}.methods using Client.slots at s)
def requests :=
  (infer_interfaces {client}.methods using Client.slots) ++
  (infer_call_interfaces {client}.methods using Client.slots)"""]
    for name, field in zip(roles, fields, strict=True):
        decls.append(f"def {name} := infer_role {client}.State.{field} from addresses with requests")
    decls.append(f"def roles := [{', '.join(roles)}]")
    claims = [f"""Timed.Certified {boot} {code} pc {client}.init Client.slots ic rc
      Client.events {client}.methods gc (Views.ready Client.slots ic)""",
              "(∀ a, ic a → Client.condition a)", f"FixedPeers targets {client}.methods",
              f"Routes roles targets {client}.methods"]
    variables = ["pc ic rc gc"]
    witnesses = ["Client.certified", "fun _ h => h.2", "fixed", "routed"]
    glue = [f"""
namespace FormalEVM.RoleLink
open EVM IR.Auto IR.Auto.Batch IR.Auto.FrameProof DSL.Fixed Request
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
theorem fixed : FixedPeers targets {client}.methods := by
  first
  | verify_peers {client}.methods with targets {ACTIONS} {ACTIONS}
  | fail "an external address field is missing or changes on a successful path"
theorem routed : Routes roles targets {client}.methods := by
  verify_routes {client}.methods with targets and roles [{", ".join(roles)}, {ACTIONS[1:-1]}]
"""]
    codes = []
    for i, (peer, ns, init, runtime, _) in enumerate(specs[1:]):
        model, role = "_root_." + ns, roles[i]
        codes.append(f"image{i}")
        decls.append(f"""def image{i} : Bytes := {runtime}
def layout{i} := infer_reads ({model}.methods.filter fun d => d.header.view) using {peer}.slots""")
        variables.append(f"p{i} i{i} r{i} g{i}")
        claims += [f"""Timed.Certified {init} image{i} p{i} {model}.init {peer}.slots i{i} r{i}
      {peer}.events {model}.methods g{i} (Views.ready {peer}.slots i{i})""",
                   f"(∀ a, i{i} a → {peer}.condition a)",
                   f"""Timed.Total {init} image{i} p{i} {model}.init {peer}.slots i{i} r{i}
      {model}.methods g{i} (Views.ready {peer}.slots i{i})""",
                   f"Surface.Projection layout{i} {peer}.slots",
                   f"(∀ a s, Views.ready {peer}.slots i{i} a s → Surface.Represents layout{i} a s)",
                   f"Batch.Local.GetterValues {role} image{i} layout{i} {model}.methods"]
        witnesses += [f"{peer}.certified", "fun _ h => h.2", f"{peer}.total",
                      f"bound{i}", f"represents{i}", f"values{i}"]
        glue.append(f"""
open {peer} in
theorem serves{i} : Remote.Local.Serves {role} image{i} :=
  Batch.Local.serveGetters (layout := fields) (reads := readIds) (tags := tags) (ts := paths)
    entries destinations (by verify_read_paths) (by replay_reads) wired rfl (by {closed})
open {peer} in
theorem values{i} : Batch.Local.GetterValues {role} image{i} layout{i} {model}.methods :=
  Batch.Local.getterValues (ds := {model}.methods) (reads := readIds) queries (by {closed})
theorem bound{i} : Surface.Projection layout{i} {peer}.slots := by verify_projection layout{i}
theorem represents{i} : ∀ a s, Views.ready {peer}.slots {peer}.Safe a s →
    Surface.Represents layout{i} a s := by
  intro a s h
  exact (bound{i}.represents_iff h.1 h.2.1 (by simp [{peer}.slots, modulus])).mpr h.2.2.1
""")
    if token:
        decls.append(f"def tokenInit : Bytes := {token[0]}\ndef tokenBody : Bytes := {token[1]}")
        claims.extend(["TokenPeer.Installed tokenInit tokenBody", "Token.Implements tokenBody"])
        witnesses.extend(["TokenPeer.installed", "Token.certified"])
        first_token = len(codes)
        token_fields = ", ".join("s." + f for f in fields[first_token:])
        tokens = roles[first_token:]
        decls.append(f"""def tokenTargets (s : {client}.State) : List Nat := [{token_fields}]
def tokenABI := {" ++ ".join(tokens)}""")
        for i in range(first_token, len(roles)):
            codes.append("tokenBody")
            claims.append(f"TokenPeer.Effects role{i} tokenBody")
            witnesses.append(f"effects{i}")
            glue.append(f"""
theorem serves{i} : Remote.Local.Serves role{i} tokenBody :=
  Remote.Local.indexed (limit := 320) (by {closed})
theorem effects{i} : TokenPeer.Effects role{i} tokenBody :=
  TokenPeer.effects (hs := role{i}) (by first | {closed} | fail "ERC20 ABI mismatch at {fields[i]}")
""")
        claims += [f"Timed.TokenRoutes tokenABI tokenTargets {client}.methods"]
        witnesses += ["mutableRoutes"]
        glue.append(f"""
theorem mutableRoutes : Timed.TokenRoutes tokenABI tokenTargets {client}.methods := by
  verify_token_routes {client}.methods with tokenTargets and tokenABI
    [{", ".join(tokens)}, {ACTIONS[1:-1]}]
""")
        # The predictive claim uses only strict acknowledgements. Arbitrary
        # read replies instead use the observed TokenThread relation below.
        if not interleaved(items[0][2]):
            claims.append(f"""Timed.BoundTokenEffects {code} rc {client}.methods gc Client.slots
      (Views.ready Client.slots ic) tokenABI tokenTargets""")
            witnesses.append("payments")
            combined = f"effects{first_token}"
            for i in range(first_token + 1, len(roles)):
                combined = f"(TokenPeer.Effects.append {combined} effects{i})"
            glue.append(f"""
theorem payments : Timed.BoundTokenEffects Client.code Client.router {client}.methods
    Client.groups Client.slots Client.ready tokenABI tokenTargets := by
  refine Timed.AllTokenEffects.boundFor ?_ mutableRoutes
  apply Client.certified.allTokenEffects {combined}
  · intro a b; cases a; cases b; simp [Client.slots]
  · verify_token_actions {client}.methods
""")
    decls.append(f"def images := [{', '.join(codes)}]")
    if token:
        claims.append(f"Timed.TokenThread rc {client}.methods gc Client.slots targets images")
        claims.append(f"Timed.TokenHistory {boot} {code} pc {client}.init targets images")
        witnesses.extend(["ledger", "Client.certified.tokenHistory fixed routed providers catalog"])
        glue.append(f"""
theorem catalog : Timed.Calls.checkRoles roles images = true := by {closed}
theorem ledger : Timed.TokenThread Client.router {client}.methods Client.groups Client.slots targets images :=
  Client.certified.tokenThread routed catalog
""")
    declared, results, derived, evidence = observations(client, code, fields, names)
    decls.append(declared)
    claims.extend(results)
    witnesses.extend(derived)
    glue.append(evidence)
    claims += ["Remote.Supplies roles images",
               f"""Timed.TotalWithChecks (fun world ns => Remote.pins world ns images = true)
      {boot} {code} pc {client}.init Client.slots ic rc {client}.methods gc
      (Views.ready Client.slots ic) targets"""]
    witnesses += ["providers", "Client.certified.totalWithRoles fixed routed providers"]
    statement = " ∧\n    ".join(claims)
    abis = ", ".join(v + ".abi.json" for v in versions)
    decls.append(f"""def Delivery : Prop :=
  ∃ {" ".join(variables)},
    {statement}
#eval IO.println ("ABI " ++ (Lean.toJson [{abis}]).compress)
end FormalEVM.Request
""")
    providers = "True.intro"
    for i in reversed(range(len(roles))):
        providers = f"And.intro serves{i} ({providers})"
    glue.append(f"""theorem providers : Remote.Supplies roles images := {providers}
theorem verified : Delivery :=
  ⟨{"_, " * (4 * len(items))}{", ".join(witnesses)}⟩
end FormalEVM.RoleLink
""")
    binding = """
namespace FormalEVM.Request
set_option maxRecDepth 64000
theorem delivered : Delivery := RoleLink.verified
#print axioms delivered
end FormalEVM.Request
"""
    return (json.dumps(abi), "\n".join([*imports, *parts, *decls]),
            "\n".join([*proofs, *glue]), binding, (*versions, "RoleLink"))


def replay(items, fields, token, trust):
    abi, expected, proof, binding, namespaces = assemble(items, fields, token, trust)
    with TemporaryDirectory() as folder:
        files = {"Certificate.lean": "import Expected\n" + proof, "abi.json": abi}
        report = auto_trust.check(files, Path(folder), expected,
                                  "import Expected\nimport Certificate\n" + binding,
                                  trust, namespaces)
    return expected + proof + binding, report


def link(client, package, peers, tokens, out=None, *, trust=None):
    fields = [name for name, _, _ in peers] + tokens
    validate(fields)
    inputs = [(client, package)] + [(Path(path), Path(directory)) for _, path, directory in peers]
    token = None
    if tokens:
        token = (literal(DEFAULT / "token.creation.hex"), literal(DEFAULT / "token.runtime.hex"))
    join(inputs, trust, out, MODULES,
         lambda items, policy: replay(items, fields, token, policy))
    print("Verified external roles:", ", ".join(fields))
    if tokens:
        print("Certified token reads and writes use the ordered observed child frames. "
              "This requires the initial token representation and separated keys.")
    print("Deployment must match the listed runtime images. Getter and token effects require "
          "represented peer states. The result does not guarantee call success.")
