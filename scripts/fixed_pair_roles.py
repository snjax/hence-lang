"""Bind a paired Fixed client's entire direct-call history to certified token images."""
import json

import auto_trust
import fixed_funding
import fixed_liquidity_rule
import fixed_product
import fixed_roles
import fixed_token_link
import fixed_views


MODULES = (*fixed_roles.MODULES, "IR.Auto.Batch.PairDialogue")


def modules(distinct, products=(), liquidity=(), *, funded=False):
    return (MODULES + (("IR.Auto.Batch.Apart",) if distinct else ())
            + (("IR.Auto.Batch.PairProduct",) if products else ())
            + (("IR.Auto.Batch.PairLiquidity",) if liquidity else ())
            + (fixed_funding.MODULES if funded else ()))


def obligation(name, files, trust, fields, token, suffix, *, requests=None, distinct=(),
               products=(), liquidity=(), table=None, callbacks=True):
    """Generate an independent role request, its bytecode proof and audit binding."""
    fixed_roles.validate(fields, distinct, token_only=True, products=products, liquidity=liquidity)
    if type(suffix) is not bool:
        raise ValueError("expected a boolean constructor suffix mode")
    policy = json.loads(files.get("assumptions.json", "{}"))
    if not policy.get("calls") and not policy.get("staticcalls"):
        raise ValueError("token roles require a Fixed client with external requests")
    closed = auto_trust.Tactics(trust).closed
    dsl = "_root_." + name
    boot, code = (list(bytes.fromhex(files[k + ".hex"])) for k in ("creation", "runtime"))
    inputs = f"""clientBoot clientRuntime p {dsl}.init FixedRequest.slots FixedRequest.pairBase FixedRequest.condition
      router FixedRequest.events {dsl}.methods gs reads writes"""
    prefix, layout = fixed_views.inference_layout("FixedRequest", address=True)
    targets = ", ".join("s." + field for field in fields)
    roles = [f"role{i}" for i in range(len(fields))]
    role_names = ", ".join(roles)
    images = ", ".join("tokenBody" for _ in fields)
    role_defs = "\n".join(f"def {role} := infer_role {dsl}.State.{field} from addresses with requests"
                          for role, field in zip(roles, fields, strict=True))
    effects = " ∧\n    ".join(f"TokenPeer.Effects {role} tokenBody" for role in roles)
    isolation = f"Batch.PairHistory.RoleCallbacks {inputs} targets images ∧\n    " if callbacks else ""
    isolated = ("IR.Auto.Batch.PairHistory.WithRoles.reentry (FixedRequest.certified.withRoles fixed routed providers),\n    "
                if callbacks else "")
    dependencies = modules(distinct, products, liquidity, funded=table is not None)
    imports = "".join(f"import FormalEVM.{module}\n" for module in dependencies)
    claims, witnesses, lemmas = [], [], []
    funding = ""
    if table is not None:
        if not table:
            raise ValueError("expected a gas schedule for token methods")
        funding, _, _, schedule = fixed_funding.statements(
            dsl, "FixedRequest", table, closed, grouped=fixed_funding.grouped_reads(files), address=True)
        claims.append("funded clientRuntime router FixedRequest.condition ∧\n    ")
        witnesses.append("schedule,\n    ")
        lemmas.append(f"""
theorem schedule : funded FixedRequest.code FixedRequest.router FixedRequest.Safe := by{schedule}
""")
    for rows, engine in ((products, fixed_product), (liquidity, fixed_liquidity_rule)):
        if rows:
            for claim, witness, lemma in engine.obligations(
                    rows, json.loads(files["abi.json"]), dsl, boot, code, base="FixedRequest", pair_inputs=inputs):
                claims.append(claim + " ∧\n    ")
                witnesses.append(witness + ",\n    ")
                lemmas.append(lemma)
    apart_claim = "".join(f"Timed.DeployedApart clientBoot clientRuntime p {dsl}.init "
                          f"{dsl}.State.{left} {dsl}.State.{right} ∧\n    " for left, right in distinct)
    apart_witness = "".join(
        f"FixedRequest.certified.installed.deployedApart (by first | verify_apart {dsl}.init "
        f'| fail "could not verify --distinct {left} {right}"), ' for left, right in distinct)
    scope_decl = scope_claim = scope_proof = scope_witness = ""
    if requests is not None:
        import fixed_pair_scope
        imports += "import FormalEVM.IR.Auto.Batch.PairScope\n"
        scope_decl = f"""def scopeInputs : List PairScope.Request := [
  {fixed_pair_scope.literals(requests)}]
"""
        scope_claim = f"Batch.PairScope.Covered {dsl}.methods reads writes scopeInputs ∧\n    "
        scope_proof = f"""theorem covered : PairScope.Covered {dsl}.methods FixedRequest.pairReadIds
    FixedRequest.pairWriteIds scopeInputs := by
  apply PairScope.requests
  {closed}
"""
        scope_witness = "covered, "
    spec = f"""
namespace FormalEVM.Request
open EVM IR.Auto IR.Auto.Batch IR.Auto.FrameProof DSL.Fixed
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
def clientBoot : Bytes := {boot}
def clientRuntime : Bytes := {code}
def targets (s : {dsl}.State) : List Nat := [{targets}]
def addresses (s : {dsl}.State) :=
  (infer_targets {dsl}.methods using {prefix} at s) ++
  (infer_call_targets {dsl}.methods using {layout} at s)
def requests :=
  {fixed_token_link.interfaces(dsl, "FixedRequest", address=True)}
{role_defs}
def roles := [{role_names}]
def tokenInit : Bytes := {token[0]}
def tokenBody : Bytes := {token[1]}
def images := [{images}]
{scope_decl}{funding}def RoleDelivery : Prop :=
  ∃ p router gs reads writes,
    Batch.PairCertificate {inputs} ∧
    p.allowSuffix = {str(suffix).lower()} ∧
    FixedPeers targets {dsl}.methods ∧
    Routes roles targets {dsl}.methods ∧
    TokenPeer.Installed tokenInit tokenBody ∧
    Token.Implements tokenBody ∧
    {effects} ∧
    Remote.Supplies roles images ∧
    {apart_claim}{scope_claim}{"".join(claims)}(∀ d ∈ {dsl}.methods, Dialogue.Ordered d) ∧
    Batch.PairHistory.DialogueSeries {inputs} targets images ∧
    {isolation}Batch.PairHistory.WithRoles {inputs} targets images
#eval IO.println ("ABI " ++ FixedRequest.abi.json.compress)
end FormalEVM.Request
"""
    actions = fixed_roles.ACTIONS
    proofs = "\n".join(f"""theorem effects{i} : TokenPeer.Effects role{i} tokenBody :=
  TokenPeer.effects (hs := role{i}) (by first | {closed} | fail "ERC20 ABI mismatch at {field}")"""
                       for i, field in enumerate(fields))
    evidence = ", ".join(f"effects{i}" for i in range(len(fields)))
    providers = "True.intro"
    for _ in roles:
        providers = f"And.intro (Remote.Local.servesAll scanned) ({providers})"
    proof = f"""
namespace FormalEVM.RoleLink
open EVM IR.Auto IR.Auto.Batch IR.Auto.FrameProof DSL.Fixed Request
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
theorem fixed : FixedPeers targets {dsl}.methods := by
  first
  | verify_peers {dsl}.methods with targets {actions} {actions}
  | fail "an external address field is missing or changes on a successful path"
theorem routed : Routes roles targets {dsl}.methods := by
  verify_routes {dsl}.methods with targets and roles [{role_names}, {actions[1:-1]}]
{proofs}
theorem scanned : Remote.TotalImage tokenBody := Remote.TotalImage.scanned (by {closed})
theorem providers : Remote.Supplies roles images :=
  {providers}
theorem catalog : Timed.Calls.checkRoles roles images = true := by {closed}
theorem ordered : ∀ d ∈ {dsl}.methods, Dialogue.Ordered d := by
  verify_dialogues {dsl}.methods
{scope_proof}{"".join(lemmas)}theorem verified : RoleDelivery := by
  refine ⟨FixedRequest.creationPlan, FixedRequest.router, FixedRequest.groups,
    FixedRequest.pairReadIds, FixedRequest.pairWriteIds, ?_⟩
  rw [← FixedRequest.safe_eq]
  exact ⟨FixedRequest.certified, rfl, fixed, routed, TokenPeer.installed, Token.certified,
    {evidence}, providers, {apart_witness}{scope_witness}{"".join(witnesses)}ordered,
    FixedRequest.certified.dialogueSeries fixed routed providers catalog,
    {isolated}FixedRequest.certified.withRoles fixed routed providers⟩
end FormalEVM.RoleLink
"""
    binding = """
namespace FormalEVM.Request
set_option maxRecDepth 64000
theorem delivered : RoleDelivery := RoleLink.verified
#print axioms delivered
end FormalEVM.Request
"""
    return imports, spec, proof, binding
