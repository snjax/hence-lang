"""Link the reusable LP ledger and two-slot initialization proofs into a service."""
import market_views
import segments

MODULE = "FormalEVM.Market.SetupReplay"
METHODS = {"approve": "spender", "transfer": "receiver", "transferFrom": "fromPair",
           "setup": "cleanAsset"}
SETUP = {"first": "cleanAsset", "tokenRead": "oldToken", "vacant": "vacant",
         "factoryRead": "oldFactory", "freshPC": "setAsset", "assetWrite": "assetWrite",
         "creatorWrite": "creatorWrite", "reject": "reject"}
STEPS = ("getAsset", "unused", "getCreator", "fresh", "assetUpdate", "creatorUpdate")


def claim(labels):
    return ("Market.UpdateReplay.Certificate raw code plan targets "
            f"{labels['receive']} gates readers")


def bindings(code, labels):
    from market_replay import market
    fields = market.lp.binding_fields(labels, decision="native_decide")
    ledger_steps = {line.split("Paths.")[1] for line in fields if "Paths." in line}
    # Keep the generated native facts directly in the audited Candidate namespace.
    for name, start, stop, stack, memory in market.exchange.sections(labels):
        if name in STEPS or name in ledger_steps:
            yield segments.segment("path_" + name, start, stop, stack, memory, code=code, native_region=True)
    yield "def ledger : LP.Fragment code where"
    for field in fields:
        yield field.replace("Paths.", "path_")
    yield "def setupLayout : Market.UpdateReplay.Setup code where"
    for key, label in SETUP.items():
        yield f"  {key} := {labels[label]}"
    for field in ("deny", "tokenOp", "factoryOp", "assetOp", "creatorOp"):
        yield f"  {field} := by native_decide"
    yield "  halt := by intros; rfl"
    for name in STEPS:
        yield f"  {name} := path_{name}"


def update(name, key):
    intro = f"""theorem {name}Body : UpdateReplay.Body .{name} {key} code := by
  intro i e st live s origin ok who used sep rep v p"""
    if name == "setup":
        return intro + """
  exact setupLayout.verify ok who v rep p"""
    args = {"approve": "ledger p v.lp rep.lp sep used",
            "transfer": "ledger.toShared p lp v.lp rep.lp who",
            "transferFrom": "ledger p lp v.lp rep.lp sep used"}
    return intro + f"""
  have link : Exchange.inherited .{name} = some .{name} := rfl
  have lp := Exchange.lpOK ok link
  refine Exchange.verifiedLedger link ok who v rep ?_
  rw [LP.result]
  exact LP.{name} {args[name]}"""


def generate(plan, code, labels):
    proofs = [*bindings(code, labels), "section", "open Market IR.Auto.ServiceReplay"]
    rows = {row["name"]: i for i, row in enumerate(plan["surface"]["abi"])}
    paths = []
    for name, target in METHODS.items():
        key = f"decode{rows[name]}"
        proofs.extend(market_views.prefix(name, key, code, labels[name + ".body"], labels[target]))
        proofs.append(update(name, key))
        paths.append(f"    · exact ⟨{key}, by simp [readers], by native_decide, {name}Prefix, {name}Body⟩")
    proofs.append(f"""theorem updates : {claim(labels)} where
  decoding := decoding
  parsed := by native_decide
  bounded := by native_decide
  paths := by
    intro m member
    simp only [UpdateReplay.methods,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with {" | ".join(["rfl"] * len(paths))}
{chr(10).join(paths)}
end""")
    return "\n".join(proofs)
