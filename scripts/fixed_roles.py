"""Join Fixed clients to a different certified provider for each address field."""
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import account_package
import auto_trust
import fixed_funding as fuel
import fixed_liquidity_rule
import fixed_product
import fixed_views as views
from fixed_views import join
from fixed_token_link import DEFAULT, interleaved, literal, token_effects
from fixed_upgrade import scope, scoped_abi

MODULES = ("IR.Auto.Remote.Scanned", "IR.Auto.Batch.RoleValues", "IR.Auto.Batch.RoleDialogue", "IR.Auto.InferRoles")
BOOK_MODULES = ("IR.Auto.Batch.RoleAccounts", "IR.Auto.Batch.Extension")
ACTIONS = "[readWord, transfer, transferFrom, send, unchanged]"


def modules(accounts, products, distinct=(), *, funded=False, liquidity=()):
    return (MODULES + (BOOK_MODULES if accounts else ()) + (fixed_product.MODULES if products else ())
            + fixed_liquidity_rule.modules(liquidity)
            + (("IR.Auto.Batch.Apart",) if distinct else ()) + (fuel.MODULES if funded else ()))


def require_tokens(token, peers, accounts):
    if not token or peers or accounts:
        raise ValueError("--funded requires --token roles only, without --peer or --account")


def validate(fields, distinct=(), *, products=(), liquidity=(), token_only=False, external_inventory=False):
    if not fields or len(set(fields)) != len(fields):
        raise ValueError("supply a unique field for every external role")
    if not all(re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]*", f) for f in fields):
        raise ValueError("invalid external field name")
    seen = set()
    for fields_pair in distinct:
        if not isinstance(fields_pair, (tuple, list)) or len(fields_pair) != 2:
            raise ValueError("--distinct expects a pair of fields")
        left, right = fields_pair
        if left == right or "_" in (left, right) or left not in fields or right not in fields:
            raise ValueError("--distinct requires two different --token, --peer or --account fields")
        pair = frozenset((left, right))
        if pair in seen:
            raise ValueError(f"duplicate --distinct pair {left} {right}")
        seen.add(pair)
    if products:
        fixed_product.validate(products, fields, token_only)
    if liquidity:
        fixed_liquidity_rule.validate(liquidity, fields, token_only, products, external_inventory=external_inventory)


def injections(terms):
    """Map each provider proof into its alternative in a right-nested Or."""
    for index, term in enumerate(terms):
        result = "h" if index == len(terms)-1 else ".inl h"
        for _ in range(index):
            result = f".inr ({result})"
        yield f"({term}.service.weaken (fun _ _ _ _ _ h => {result}))"


def scope_book(index, name, files, imports, parts, proofs, abi):
    # The proof belongs to a regenerated local package. Only qualify its
    # references to the source so two fields can even use the same book.
    book = f"Book{index}"
    program, declarations = files["Expected.lean"].split("\nnamespace FormalEVM.Request\n", 1)
    parts.append(f"namespace {book}DSL")
    for line in program.splitlines():
        if re.fullmatch(r"import [a-zA-Z_][a-zA-Z_0-9.]*", line):
            imports[line] = None
        else:
            parts.append(line)
    parts.append(f"end {book}DSL")
    ns = f"{book}DSL.{name}"
    declarations = "namespace FormalEVM.Request\n" + declarations
    declarations = (declarations.replace(f"_root_.{name}", f"_root_.{ns}")
                    .replace(f"declared_events {name}", f"declared_events {ns}")
                    .replace(f"declared_invariant {name}", f"declared_invariant {ns}")
                    .replace('#eval IO.println ("ABI " ++ publicABI.compress)', ''))
    parts.append(declarations.replace("FormalEVM.Request", "FormalEVM." + book))
    proof = files["Certificate.lean"].removeprefix("import Expected\n")
    binding = files["Request.lean"].removeprefix("import Expected\nimport Certificate\n")
    proofs.append((proof + "\n" + binding.replace("#print axioms delivered", ""))
                  .replace("FormalEVM.Request", "FormalEVM." + book))
    abi.append(json.loads(files["abi.json"]))


def writes_to_accounts(item, fields):
    # Only propose the stronger token-only history when non-token roles
    # serve reads. Lean must still prove TokenRoutes and checkRoles.
    program, name, files = item
    calls = json.loads(files["assumptions.json"]).get("calls", [])
    if not calls:
        return False
    query = ("import FormalEVM.IR.Auto.Batch.Extension\n" + views._prelude(name, program) +
             f"\n#eval IO.println (Lean.toJson (field_names _root_.{name}.State)).compress\n")
    slots = json.loads(views.fixed._lake("env", "lean", "--stdin", source=query).splitlines()[-1])
    return any(i not in call.get("reads", []) and slots[step["target"]] in fields
               for call in calls for i, step in enumerate((call, *call.get("following", []))))


def account_models(accounts, start):
    # Reuse a state type only for the same fully regenerated package,
    # including its source. Every address still has an independent state.
    return {start + i: f"Book{start + accounts.index(model)}" for i, model in enumerate(accounts)}


def observations(client, code, fields, names, books, base):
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
        elif i in books:
            name = books[i]
            book = f"{name}.code {name}.columns {name}.methods"
            answers.append(f"Timed.Calls.AccountAnswers s.{field} role{i} {book} j f tr")
            proofs.append(f"path.accountAnswers account{i} rfl a.{field}")
            laws.append(f"AccountPeer.law {book} caller req j f o")
            services.append(f"account{i}")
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
              f"Timed.BoundRoles rc {client}.methods gc {base}.slots targets images providerLaw",
              f"Timed.ThreadedRoles rc {client}.methods gc {base}.slots targets images providerLaw",
              f"""Timed.BoundAnswers {code} rc {client}.methods gc {base}.slots
      (Views.ready {base}.slots ic) requests targets answers"""]
    witnesses = ["uses", "laws", f"{base}.certified.boundRoles routed laws",
                 f"{base}.certified.threadedRoles routed laws", "results"]
    glue = f"""
theorem uses : Interfaces requests {client}.methods := by
  unfold Interfaces
  verify_requests {client}.methods with
    [requests, List.nil_append, List.cons_append, {ACTIONS[1:-1]}]
theorem laws : Remote.Services providerLaw roles images :=
  ⟨{", ".join(injections(services))}, trivial⟩
theorem results : Timed.BoundAnswers {base}.code {base}.router {client}.methods {base}.groups
    {base}.slots {base}.ready requests targets answers := by
  apply ({base}.certified.reads ⟨fixed,uses⟩).answers
  intro a j f final tr path
  exact {answer_proof}
"""
    return declarations, claims, witnesses, glue


def _parts(items, fields, token, trust, *, accounts=(), products=(), distinct=(), table=None, extension=False,
           liquidity=()):
    if extension or table is not None:
        require_tokens(token, items[1:], accounts)
    distinct = tuple(distinct)
    validate(fields, distinct, products=products, liquidity=liquidity,
             token_only=token and len(items) == 1 and not accounts)
    has_reads = interleaved(items[0][2])
    if products and not has_reads:
        raise ValueError("--product requires interleaved token reads and payments")
    if any(row[0] != "seed" for row in liquidity) and not has_reads:
        raise ValueError("liquidity requires interleaved token reads and payments")
    dependencies = modules(accounts, products, distinct, funded=table is not None, liquidity=liquidity)
    if extension:
        # The base modules already publish the trusted DSL under its original
        # name. Import Expected for the role claim and Certificate only for its
        # proof. No DSL rescoping or re-elaboration of the bytecode certificate.
        (_, name, files), = items
        if "assumptions.json" not in files:
            raise ValueError("token roles require a Fixed client with external requests")
        versions, names = ["FixedRequest"], [name]
        imports = dict.fromkeys("import FormalEVM." + m for m in dependencies)
        parts, proofs, abi = [], [], [json.loads(files["abi.json"])]
        boot, code = (list(bytes.fromhex(files[k+".hex"])) for k in ("creation", "runtime"))
        specs = [(versions[0], name, boot, code, "TotalWithPeers")]
        delivery = "RoleDelivery"
    else:
        versions = ["Client"] + [f"Peer{i}" for i in range(len(items)-1)]
        imports, parts, proofs, specs, names, abi = scope(items, versions, dependencies)
        delivery = "Delivery"
    if specs[0][-1] != "TotalWithPeers" or any(s[-1] != "Total" for s in specs[1:]):
        raise ValueError("expected a remote Fixed client and local getter providers")
    first_book = len(items) - 1
    first_token = first_book + len(accounts)
    if len(fields) < first_token or bool(token) != (len(fields) > first_token):
        raise ValueError("role count differs from provider count")
    closed = auto_trust.Tactics(trust).closed
    client = "_root_." + names[0]
    base, _, boot, code, _ = specs[0]
    address = bool(views.address_modules(items[0][0]))
    prefix, call_layout = views.inference_layout(base, address)
    targets = ", ".join("s." + f for f in fields)
    roles = [f"role{i}" for i in range(len(fields))]
    decls = [f"""
namespace FormalEVM.Request
open EVM IR.Auto IR.Auto.Batch IR.Auto.FrameProof DSL.Fixed
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
def targets (s : {client}.State) : List Nat := [{targets}]
def addresses (s : {client}.State) :=
  (infer_targets {client}.methods using {prefix} at s) ++
  (infer_call_targets {client}.methods using {call_layout} at s)
def requests :=
  (infer_interfaces {client}.methods using {prefix}) ++
  (infer_call_interfaces {client}.methods using {call_layout})"""]
    for name, field in zip(roles, fields, strict=True):
        decls.append(f"def {name} := infer_role {client}.State.{field} from addresses with requests")
    decls.append(f"def roles := [{', '.join(roles)}]")
    claims = [f"""Timed.Certified {boot} {code} pc {client}.init {base}.slots ic rc
      {base}.events {client}.methods gc (Views.ready {base}.slots ic)""",
              f"(∀ a, ic a → {base}.condition a)", f"FixedPeers targets {client}.methods",
              f"Routes roles targets {client}.methods"]
    variables = ["pc ic rc gc"]
    witnesses = [f"{base}.certified", "fun _ h => h.2", "fixed", "routed"]
    claims.append(f"""Timed.FixedNetwork.Deployments {boot} {code} pc {client}.init {base}.slots ic rc
      {client}.methods gc (Views.ready {base}.slots ic)""")
    witnesses.append(f"Timed.FixedNetwork.deployments {base}.certified")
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
                   f"""Timed.FixedNetwork.Deployments {init} image{i} p{i} {model}.init {peer}.slots i{i} r{i}
      {model}.methods g{i} (Views.ready {peer}.slots i{i})""",
                   f"Surface.Projection layout{i} {peer}.slots",
                   f"(∀ a s, Views.ready {peer}.slots i{i} a s → Surface.Represents layout{i} a s)",
                   f"Batch.Local.GetterValues {role} image{i} layout{i} {model}.methods"]
        witnesses += [f"{peer}.certified", "fun _ h => h.2", f"{peer}.total",
                      f"Timed.FixedNetwork.deployments {peer}.certified",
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
    books = account_models(accounts, first_book)
    for i, (name, files) in enumerate(accounts, first_book):
        book = books[i]
        if book == f"Book{i}":
            scope_book(i, name, files, imports, parts, proofs, abi)
            claims.append(f"{book}.Checked")
            witnesses.append(f"{book}.delivered")
        else:
            abi.append(json.loads(files["abi.json"]))
        codes.append(f"{book}.code")
        role = f"AccountPeer.Role role{i} {book}.code {book}.columns {book}.methods"
        claims.append(role)
        witnesses.append(f"account{i}")
        glue.append(f"""
theorem serves{i} : Remote.Local.Serves role{i} {book}.code :=
  Remote.Local.servesAll (Remote.TotalImage.scanned (by {closed}))
theorem account{i} : {role} :=
  ⟨AccountPeer.values {book}.issued.runtime
     (by first | {closed} | fail "Accounts getter ABI mismatch at {fields[i]}"),
   AccountPeer.effects {book}.issued.runtime {book}.issued.stable
     (by first | {closed} | fail "Accounts action ABI mismatch at {fields[i]}")⟩
""")
    token_only = token and not (accounts and writes_to_accounts(items[0], fields[first_book:first_token]))
    if token:
        decls.append(f"def tokenInit : Bytes := {token[0]}\ndef tokenBody : Bytes := {token[1]}")
        claims.extend(["TokenPeer.Installed tokenInit tokenBody", "Token.Implements tokenBody"])
        witnesses.extend(["TokenPeer.installed", "Token.certified"])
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
  Remote.Local.servesAll (Remote.TotalImage.scanned (by {closed}))
theorem effects{i} : TokenPeer.Effects role{i} tokenBody :=
  TokenPeer.effects (hs := role{i}) (by first | {closed} | fail "ERC20 ABI mismatch at {fields[i]}")
""")
    if token_only:
        claims += [f"Timed.TokenRoutes tokenABI tokenTargets {client}.methods"]
        witnesses += ["mutableRoutes"]
        glue.append(f"""
theorem mutableRoutes : Timed.TokenRoutes tokenABI tokenTargets {client}.methods := by
  verify_token_routes {client}.methods with tokenTargets and tokenABI
    [{", ".join(tokens)}, {ACTIONS[1:-1]}]
""")
        # The predictive claim uses only strict acknowledgements. Arbitrary
        # read replies instead use the observed TokenThread relation below.
        if not has_reads:
            claims.append(f"""Timed.BoundTokenEffects {code} rc {client}.methods gc {base}.slots
      (Views.ready {base}.slots ic) tokenABI tokenTargets""")
            witnesses.append("payments")
            combined = f"effects{first_token}"
            for i in range(first_token + 1, len(roles)):
                combined = f"(TokenPeer.Effects.append {combined} effects{i})"
            glue.append(f"""
theorem payments : Timed.BoundTokenEffects {base}.code {base}.router {client}.methods
    {base}.groups {base}.slots {base}.ready tokenABI tokenTargets := by
  refine Timed.AllTokenEffects.boundFor ?_ mutableRoutes
  {token_effects(base, combined, address, "  ")}
  · verify_token_actions {client}.methods
""")
    decls.append(f"def images := [{', '.join(codes)}]")
    if token_only:
        claims.append(f"Timed.TokenThread rc {client}.methods gc {base}.slots targets images")
        claims.append(f"Timed.TokenHistory {boot} {code} pc {client}.init targets images")
        witnesses.extend(["ledger", f"{base}.certified.tokenHistory fixed routed providers catalog"])
        glue.append(f"""
theorem catalog : Timed.Calls.checkRoles roles images = true := by {closed}
theorem ledger : Timed.TokenThread {base}.router {client}.methods {base}.groups {base}.slots targets images :=
  {base}.certified.tokenThread routed catalog
""")
        if has_reads or liquidity:
            claims.append(f"Timed.DialogueHistory {boot} {code} pc {client}.init targets images {client}.methods")
            witnesses.append(f"{base}.certified.dialogueHistory fixed routed providers catalog ordered")
            glue.append(f"""
theorem ordered : ∀ d ∈ {client}.methods, Dialogue.Ordered d := by
  verify_dialogues {client}.methods
""")
    if len(set(books.values())) == 1:
        book = books[first_book]
        model = f"{book}.code {book}.columns {book}.methods"
        steps = ([f"Timed.Calls.historyGetter (by {closed}) (by {closed})" for _ in range(first_book)]
                 + [f"account{i}.historyService" for i in books]
                 + [f"Timed.Calls.historyToken effects{i}" for i in range(first_token, len(roles))])
        glue.append(f"""
theorem bookServices : Remote.Services (Timed.Calls.accountOrToken {model}) roles images :=
  ⟨{", ".join(steps)}, trivial⟩
theorem distinctBook : {book}.code ≠ Token.code := by {closed}
""")
        claims.append(f"Timed.AccountHistory {boot} {code} pc {client}.init targets images {model}")
        witnesses.append(f"{base}.certified.accountHistory fixed routed providers bookServices distinctBook")
    for rules, engine in ((products, fixed_product), (liquidity, fixed_liquidity_rule)):
        if not rules:
            continue
        for claim, witness, lemma in engine.obligations(rules, abi[0], client, boot, code, base=base):
            claims.append(claim)
            witnesses.append(witness)
            glue.append(lemma)
    for left, right in distinct:
        claims.append(f"Timed.DeployedApart {boot} {code} pc {client}.init {client}.State.{left} "
                      f"{client}.State.{right}")
        witnesses.append(f"{base}.certified.deployedApart (by verify_apart {client}.init)")
    if table is not None:
        definitions, _, _, proof = fuel.statements(client, base, table, closed,
                                                   grouped=fuel.grouped_reads(items[0][2]), address=address)
        decls.append(definitions)
        claims.append(f"funded {code} rc ic")
        witnesses.append("schedule")
        glue.append(f"""
theorem schedule : funded {base}.code {base}.router {base}.Safe := by{proof}
""")
    declared, results, derived, evidence = observations(client, code, fields, names, books, base)
    decls.append(declared)
    claims.extend(results)
    witnesses.extend(derived)
    glue.append(evidence)
    claims += ["Remote.Supplies roles images",
               f"""Timed.TotalWithChecks (fun world ns => Remote.pins world ns images = true)
      {boot} {code} pc {client}.init {base}.slots ic rc {client}.methods gc
      (Views.ready {base}.slots ic) targets"""]
    witnesses += ["providers", f"{base}.certified.totalWithRoles fixed routed providers"]
    statement = " ∧\n    ".join(claims)
    interfaces = [scoped_abi(source, name, version)
                  for (source, _, _), name, version in zip(items, names, versions, strict=True)]
    abis = ", ".join(interfaces + [book + ".publicABI" for book in books.values()])
    abi_expr = interfaces[0] if extension else f"(Lean.toJson [{abis}])"
    decls.append(f"""def {delivery} : Prop :=
  ∃ {" ".join(variables)},
    {statement}
#eval IO.println ("ABI " ++ {abi_expr}.compress)
end FormalEVM.Request
""")
    providers = "True.intro"
    for i in reversed(range(len(roles))):
        providers = f"And.intro serves{i} ({providers})"
    glue.append(f"""theorem providers : Remote.Supplies roles images := {providers}
theorem verified : {delivery} :=
  ⟨{"_, " * (4 * len(items))}{", ".join(witnesses)}⟩
end FormalEVM.RoleLink
""")
    binding = f"""
namespace FormalEVM.Request
set_option maxRecDepth 64000
theorem delivered : {delivery} := RoleLink.verified
#print axioms delivered
end FormalEVM.Request
"""
    texts = ("\n".join(imports) + "\n", "\n".join([*parts, *decls]), "\n".join([*proofs, *glue]), binding)
    return texts, abi, (*versions, "RoleLink")


def assemble(items, fields, token, trust, *, accounts=(), products=(), distinct=(), table=None):
    (imports, spec, proof, binding), abi, namespaces = _parts(
        items, fields, token, trust, accounts=accounts, products=products, distinct=distinct, table=table)
    return json.dumps(abi), imports + spec, proof, binding, namespaces


def obligation(item, fields, token, trust, *, products=(), distinct=(), table=None, liquidity=()):
    parts, _, _ = _parts([item], fields, token, trust, products=products, distinct=distinct,
                         table=table, extension=True, liquidity=liquidity)
    return parts


def replay(items, fields, token, trust, *, accounts=(), products=(), distinct=(), table=None):
    abi, expected, proof, binding, namespaces = assemble(
        items, fields, token, trust, accounts=accounts, products=products, distinct=distinct, table=table)
    with TemporaryDirectory() as folder:
        files = {"Certificate.lean": "import Expected\n" + proof, "abi.json": abi}
        report = auto_trust.check(files, Path(folder), expected,
                                  "import Expected\nimport Certificate\n" + binding,
                                  trust, namespaces)
    return expected + proof + binding, report


def link(client, package, peers, tokens, out=None, *, trust=None, accounts=(), products=(), distinct=(),
         funded=False, pair_scope=None, peer_scope=None, flow_rules=None, infer_flows=False):
    if funded:
        require_tokens(tokens, peers, accounts)
    fields = [name for name, _, _ in (*peers, *accounts)] + tokens
    distinct = tuple(distinct)
    validate(fields, distinct, products=products, token_only=tokens and not peers and not accounts)
    if peers and not (tokens or accounts) and (
            views.pair_layout(client.read_text()) or all(views.pair_layout(Path(p).read_text()) for _, p, _ in peers)):
        import fixed_pair_link
        return fixed_pair_link.link(client, package, peers, out, trust, distinct,
                                    pair_scope=pair_scope, peer_scope=peer_scope, flow_rules=flow_rules,
                                    infer_flows=infer_flows)
    if infer_flows:
        raise ValueError("--infer-flows requires mixed-table --peer links")
    if pair_scope is not None or peer_scope is not None or flow_rules is not None:
        raise ValueError("--pair-scope, --peer-scope and --flow-rules require mixed-table --peer links")
    inputs = [(client, package)] + [(Path(path), Path(directory)) for _, path, directory in peers]
    token = None
    if tokens:
        token = (literal(DEFAULT / "token.creation.hex"), literal(DEFAULT / "token.runtime.hex"))
    books = []
    if accounts:
        auto_trust.check_output(out, trust)
        verified = {}
        for _, source, directory in accounts:
            key = Path(source), Path(directory)
            if key not in verified:
                verified[key] = account_package.run("verify", *key)
            books.append((key[0].stem, verified[key]))

    def recheck():
        for (_, _, directory), (_, files) in zip(accounts, books, strict=True):
            account_package.compare(Path(directory), files)

    table = None

    def verify_roles(items, policy):
        nonlocal table
        if peers and views.pair_layout(items[0][0]):
            raise ValueError("mixed-table Fixed peers cannot be combined with other role types")
        if funded:
            # Use the pinned source and regenerated files from join. Never change
            # the package undergoing standalone verification in the other task.
            (program, name, files), = items
            files = fuel.named_package(client, package, policy, program, files)
            table = fuel.proposal(program, name, files)
            items = [(program, name, files)]
        return replay(items, fields, token, policy, accounts=books, products=products,
                      distinct=distinct, table=table)

    join(inputs, trust, out, modules(books, products, distinct, funded=funded),
         verify_roles, before_publish=recheck)
    announce(fields, products, distinct, table, tokens=tokens, books=books)


def announce(fields, products, distinct, table, *, tokens, books=(), liquidity=()):
    print("Verified external roles:", ", ".join(fields))
    fuel.announce(table)
    if distinct:
        pairs = ", ".join(f"{left} and {right}" for left, right in distinct)
        print("Verified distinct addresses on deployment for", pairs)
    if products:
        print("Verified product rules for", ", ".join(row[0] for row in products))
    seed = [row[1] for row in liquidity if row[0] == "seed"]
    proportional = [row[1] for row in liquidity if row[0] != "seed"]
    if seed:
        print("Verified zero supply, two acknowledged deposits and initial caller shares for",
              ", ".join(seed))
    if proportional:
        print("Verified proportional rounding against balance replies and current supply for",
              ", ".join(proportional))
    if books:
        if len(set(account_models(books, 0).values())) == 1:
            print("The joint history uses initially represented books, conserved supply and distinct "
                  "slots for observed allowance pairs and token keys.")
        else:
            print("Different Accounts packages give per-call effects only. Each child requires a "
                  "represented book, agreement at each read or spent pair, and conservation for writes.")
    if tokens and not books:
        print("Certified token reads and writes use the ordered observed child frames. "
              "This requires the initial token representation and separated keys.")
    print("Deployment must match the listed runtime images. Getter and token effects require "
          "represented peer states. The result does not guarantee call success.")
