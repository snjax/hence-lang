"""Emit a checked CREATE plan and arbitrary-request theorems for linked roots.

The caller supplies Lean templates for each kind of constructor and for
the service interface. Only numeric data is interpolated from the workload.
"""
from value_replay import account, uint, transaction_access

MODULES = ("FormalEVM.Proof.Bundle", "FormalEVM.IR.Auto.ServiceNetwork",
           "FormalEVM.IR.Auto.ServiceRoots")
OPEN = "open Proof IR.Auto.ServiceReplay\n"


def generate(replay, roles, constructors, root_index, *, arguments, properties, prove, root_proof,
             extension=None):
    """Lift the caller's serviceSpec and root_proof to single and mixed histories."""
    names, items, receipts, roots = [], [], [], []
    for i, (role, image) in enumerate(roles.items()):
        name = f"site{i}"
        names.append(name)
        if image == root_index:
            roots.append(i)
        target = account(replay.addresses[role])
        limit = uint(replay.rows[i]["gasLimit"], 64)
        paid = uint(replay.used[i], 64)
        post, proof = constructors[image]
        access = transaction_access(replay.rows[i])
        state = f"(EVM.Deployment.initial ({target} : World.Address).val {access})"
        items.append(f"""def {name} : Bundle.Item where
  target := {target}
  init := init{image}
  image := image{image}
  limit := {limit}
  paid := {paid}
  access := {access}
  post := {post.format(target=target, initial=state)}
""")
        receipts.append(f"  have receipt{i} : {name}.Receipt creator :=\n    {proof.format(site=name)}\n")
    if not roots:
        raise ValueError("deployment has no service root")
    # Positional witnesses avoid reducing equality of whole runtime images
    # (and function-valued postconditions) while searching for a duplicate.
    goals = " ∧\n  ".join(f"Histories {names[i]}" for i in roots)
    proofs = "".join(f"  have rule{i} : serviceSpec.Rule {names[i]} := "
                     f"{root_proof.format(site=names[i], index=i)}\n" for i in roots)
    calls = ",\n    ".join(f"serviceSpec.single (linked {names[i]} "
                           f"(List.getElem_mem (l := Request.plan) (n := {i}) (by decide))) rule{i}"
                           for i in roots)
    rules = "(List.forall_mem_nil serviceSpec.Rule)"
    for i in reversed(roots):
        rules = f"(List.forall_mem_cons.mpr ⟨rule{i}, {rules}⟩)"
    members = "List.Sublist.slnil"
    for i in reversed(range(len(names))):
        ctor = "cons_cons" if i in roots else "cons"
        members = f"(List.Sublist.{ctor} {names[i]} {members})"
    creator = account(replay.rows[0]["from"])
    extra_goal, extra_proof = "", ""
    if extension is not None:
        claim, term = extension
        extra_goal = f" ∧\n  {claim}"
        extra_proof = f",\n    {term}"
    declarations = OPEN + f"def creator : World.Address := {creator}\n" + "".join(items) + f"""
def plan : List Bundle.Item := [{", ".join(names)}]

def serviceRoots : List Bundle.Item := [{", ".join(names[i] for i in roots)}]

def matchesPlan (txs : List ValueReplay.Transaction) (ds : List Bundle.Item) : Bool :=
  let rows := txs.take ds.length
  rows.length == ds.length && (rows.zip ds).all fun (t,d) =>
    t.sender == creator && t.target == d.target && t.limit == d.limit && t.used == d.paid &&
    t.access == d.access && t.value == 0 && t.input.isEmpty && t.logs == d.post.logs && t.children.isEmpty &&
    t.result == .returned d.image && (t.deploy.bind fun i => images[i]?) == some (d.init,d.image)

-- The CREATE prefix pays actual fees in the finite replay. For subsequent
-- service invocations only, start with the checked ETH balances and the
-- creator liveness marker. Bundle installs code, storage and contract nonces.
def settled : Bundle.Ledger where
  state := {{}}
  balance := fun a =>
    let book := ((trace.take plan.length).getLast?.map (·.balances)).getD []
    (book.lookup a).getD 0
  nonce := fun a => if a = creator then 1 else 0

def launched := Bundle.result settled plan

{properties}

def Histories (root : Bundle.Item) : Prop :=
  serviceSpec.Single root plan launched World.Execution.Coverage.Ordinary

def NetworkDelivery : Prop :=
  matchesPlan trace plan = true ∧
  Bundle.Certified creator 0 plan ∧
  Bundle.Deployed creator settled plan launched ∧
  {goals} ∧
  ServiceRoots.Histories serviceRoots plan launched World.Execution.Coverage.Ordinary ∧
  serviceSpec.Audits serviceRoots plan launched World.Execution.Coverage.Ordinary{extra_goal}
"""
    valid = "Bundle.receiptsNil"
    for i in reversed(range(len(names))):
        valid = f"(Bundle.receiptsCons receipt{i} {valid})"
    binding = OPEN + f"""
{prove}

theorem networkDelivery {arguments} : NetworkDelivery := by
{''.join(receipts)}  have cert : Bundle.Certified creator 0 Request.plan :=
    Bundle.Valid.certify (sender := creator) (nonce := 0) (ds := Request.plan)
      ⟨by unfold Bundle.Placed; native_decide, {valid}⟩
  have free : Bundle.Free settled Request.plan := by
    intro a mem
    have different : a ≠ creator := fun eq => cert.valid.1.2.2.2.1 (eq ▸ mem)
    exact ⟨ite_eq_right different, rfl⟩
  have checked : (Request.plan.map Bundle.Item.image ++ []).all World.Execution.Coverage.accepts = true :=
    by native_decide
  have linked (d : Bundle.Item) (mem : d ∈ Request.plan) :
      ServiceNetwork d Request.plan launched World.Execution.Coverage.Ordinary :=
    ServiceNetwork.dynamic cert free mem (extra := []) (fun _ _ => .inl rfl) checked
  have subset : serviceRoots ⊆ Request.plan := List.Sublist.subset {members}
  have shared := ServiceRoots.certify (cert.deployed settled free).installed linked subset
{proofs}  have rules : ∀ d ∈ serviceRoots, serviceSpec.Rule d := {rules}
  have audits := serviceSpec.audits shared rules
  exact ⟨by native_decide, cert, cert.deployed settled free,
    {calls},
    shared, audits{extra_proof}⟩
"""
    return declarations, binding


def market(replay, roles, receipt, *, extra="", **kwargs):
    constructors = {
        0: ("{initial}", receipt),
        1: ("Token.Creation.installed creator.val ({target} : World.Address).val {initial}",
            "(token creator.val {site}.target.val {site}.limit {site}.access (fun _ => False) "
            "(by decide) creator.isLt (by decide)).1"),
        2: ("{initial}", "Bundle.Item.Receipt.priced (gas := {site}.limit) provider.deployed "
            "creator {site}.target {site}.access (by native_decide)"),
    }
    return generate(replay, roles, constructors, 0,
        arguments="(token : TokenPeer.Installed init1 image1) (provider : Registry.Certified registry init2 image2)"
                  + extra, **kwargs)


def report(replay, roles, *, audit="Market.Audit", guarantees=()):
    results = [audit, "Exchange.Represents", *guarantees]
    return dict(
        creator=replay.rows[0]["from"], firstNonce=0, deployments=len(roles),
        roots=[name for name, i in roles.items() if i == 0], oneRootPerHistory=False,
        initialBalances="afterCreatePrefix", transactionFees=False,
        interleaved=dict(requires=["Request.payable", "ServiceRoots.Admits", "Coverage.Ordinary"],
                         guarantees=["driveJournal", "order", "codePreserved", "Coverage.Network",
                                     "ServiceNetwork.Observed"],
                         projectionRequires=["ServiceRoots.Stable"],
                         sufficientForStability="ServiceRoots.safeVisits owner (fun _ => false) calls",
                         auditRequires=["Market.Replay.Inputs", "LP.Separate", "ServiceRoots.Stable"],
                         auditGuarantees=results),
        auditScope="singleRootAndStableProjections",
        requires=["LP.Separate", "Request.payable", "Market.Replay.Inputs", "Coverage.Ordinary"],
        guarantees=["driveJournal", *results, "ServiceNetwork.Observed"])
