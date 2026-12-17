"""Conditional Fixed frame estimates using the same ordered ERC-20 model as --funded."""
import hashlib
import json

from backend import fixed, fixed_remote
import fixed_forecast_receipts
import verify


MODULE = "IR.Auto.Batch.TokenEstimates"
READS, MOVES = "tokenReads", "tokenMoves"
PREDICTIONS = {READS: "PredictedReads", MOVES: "PredictedMoves"}


def enabled(files):
    # Archived proofs with inline semantics do not expose these two witnesses.
    return bool(files and "assumptions.json" in files and
                "theorem readSemantics :" in files["Certificate.lean"] and
                json.loads(files["assumptions.json"])["profile"] != "local")


def build():
    fixed._lake("build", "FormalEVM." + MODULE)


def groups(files):
    # A remote read can itself be the body of an action (e.g., sync).
    return [(READS, "remoteIds", None), (MOVES, "sendIds", False)] if enabled(files) else []


def source(ns, *, address=False):
    reads = "scalarSlots" if address else "slots"
    calls = "scalarSlots with_book accountBase" if address else "slots"
    return f"""
theorem tokenEffects : Batch.TokenPeer.Effects
    (Batch.TokenPeer.entries.map Batch.TokenPeer.interface) Token.code :=
  Batch.TokenPeer.effects (by decide +kernel)

def tokenReads := Calls.tokenEstimates
  (meaning := fun d (t : Remote.Hint) => Calls.ReadFunded code router
    (Eventful.Ready (fun a => FrameProof.Words slots a ∧ Safe a) slots) slots d t.2)
  (fun methods t => Calls.readEstimate methods t.2) router
  (infer_read_groups _root_.{ns}.methods using {reads})
  (Calls.readSchedule (indices := remoteIds) (ts := remoteTraces)
    entries destinations wired (by verify_remote_paths) readSemantics)

def tokenMoves := Calls.tokenEstimates
  (meaning := fun d t => Calls.MoveFunded code router
    (Eventful.Ready (fun a => FrameProof.Words slots a ∧ Safe a) slots) slots d t)
  Calls.moveEstimate router
  (infer_call_groups _root_.{ns}.methods using {calls})
  (Calls.moveSchedule (indices := sendIds) (ts := callTraces)
    entries destinations wired (by verify_sequence_paths) moveSemantics)

def externalJson (ids : List Nat) (table : Option (List (Option Calls.TokenEstimate))) : Json :=
  Json.mkObj [("indices", toJson ids), ("bounds", toJson (table.map fun rows =>
    rows.map fun row => row.map fun b => Json.mkObj [
      ("signature",toJson b.signature), ("body",toJson b.body), ("frame",toJson b.frame),
      ("requests",toJson (b.requests.map (·.canonical)))]))]
"""


def check_requests(files, data):
    """Check the exported order against the client's own external-call manifest."""
    manifest = json.loads(files["assumptions.json"], object_pairs_hook=verify.unique)
    for name, key in ((READS, "staticcalls"), (MOVES, "calls")):
        table = data[name]
        for index, bound, row in zip(table["indices"], table["bounds"], manifest.get(key, []), strict=True):
            if data["methods"][index]["signature"].partition("(")[0] != row["name"]:
                raise ValueError("Fixed token estimate for the wrong endpoint")
            if bound is None:
                continue
            if name == READS:
                requests = [f"{step['method']}({','.join(fixed_remote.argument_types(step))})"
                            for step in fixed_remote.steps([row])]
            else:
                requests = [step["signature"] for step in (row, *row.get("following", []))]
            if requests != bound["requests"]:
                raise ValueError("Fixed token schedule differs from the external ABI")


def describe(report, data, files):
    check_requests(files, data)
    code = bytes.fromhex((verify.ROOT / "backend/token.runtime.hex").read_text().strip().removeprefix("0x"))
    if list(code) != data["tokenRuntime"] or any(type(b) is not int for b in data["tokenRuntime"]):
        raise ValueError("Fixed token image differs from certified Token.code")
    if not any("prediction" in h for h in report["methods"]):
        return
    report["conditions"].append(
        "Methods with prediction also require token.conditions and a successful DSL path.")
    report["token"] = {
        "runtime": {"bytes": len(code), "sha256": hashlib.sha256(code).hexdigest()},
        "effects": "FormalEVM.FixedGas.tokenEffects",
        "scope": "Only methods with prediction. Sufficient for a successful model path with "
                 "the listed requests in order. No guarantee for arbitrary ABI peers or failure paths.",
        "conditions": [
            "Calls.Ready: each listed peer is distinct from the client and not a precompile, "
            "runs the specified Token.code and represents a reachable token state with the "
            "required keys covered and separated.",
            "The client runs at its own address with valid arguments, declared storage representation, "
            "word bounds and invariant. Actions are writable. Depth + 1 <= 1024.",
            "PredictedReads uses the initial token book. PredictedMoves additionally requires a "
            "nonzero client address and updates the book after each successful transfer. "
            "Model checks include balances and allowances.",
        ],
    }


FORECAST = "IR.Auto.Batch.ForecastReceipt"
SERIES = "IR.Auto.Batch.ForecastSeries"
THEOREM = "FormalEVM.FixedGas.verifiedForecast"


def _independent(ns, address):
    slots = "slots, scalarSlots" if address else "slots"
    return f"""
def forecastRows := Calls.Forecast.price code forecast creationPlan <|
  Calls.Forecast.materialize forecast <| Calls.Forecast.certify _root_.{ns}.init forecast
  (Calls.Forecast.table (reads := true) tokenReads (fun h e => Calls.Forecast.ofRead tokenEffects h e))
  (Calls.Forecast.table (reads := false) tokenMoves (fun h e => Calls.Forecast.ofMove h e))

def answers := (forecastRows.map Subtype.val).getD []

theorem verifiedForecast :
    Calls.Forecast.CheckedWorld boot code creationPlan _root_.{ns}.init slots forecast (answers.map Prod.fst) ∧
    Calls.Forecast.Priced code forecast creationPlan answers := by
  have ok := Calls.Forecast.extract forecastRows (by native_decide)
  exact ⟨Calls.Forecast.linked entries (Calls.Forecast.launch (safe := Safe) deployed (by intro a h; first | exact h | exact h.1)
    (by intro a; simp [{slots}, EVM.modulus]) (by decide +kernel) (by decide +kernel)
    ok.1.1) ok.1.2,ok.2⟩
"""


def _series(ns, paired):
    methods = f"_root_.{ns}.methods"
    ctor = f"_root_.{ns}.init"
    if paired:
        ids = "pairReadIds pairWriteIds"
        path = (f"PairPath code forecast creationPlan {ctor} slots pairBase Safe "
                f"router events {methods} groups {ids}")
        link = "linkPair certified created native direct scope ran"
        pairs = f"""
  let pairViews ← Calls.Forecast.localRows {methods} pairReadIds
    (((pairReads.map Subtype.val).getD []).map fun (q : Calls.GetterEstimate) => some (q.signature,q.frame))
  let pairUpdates ← Calls.Forecast.localRows {methods} pairWriteIds
    (((pairActions.map Subtype.val).getD []).map fun (q : Option Calls.MoveEstimate) => q.map fun (x : Calls.MoveEstimate) => (x.signature,x.frame))"""
        extra = " ++ pairViews ++ pairUpdates"
    else:
        ids = "[] []"
        path = f"ScalarPath code forecast creationPlan {ctor} slots router {methods} groups ready"
        link = "linkScalar certified created native direct ran"
        pairs = extra = ""
    return f"""
def schedule := do
  let reads ← Calls.Forecast.table (reads := true) tokenReads (fun h e => Calls.Forecast.ofRead tokenEffects h e)
  let moves ← Calls.Forecast.table (reads := false) tokenMoves (fun h e => Calls.Forecast.ofMove h e)
  let views ← Calls.Forecast.localRows {methods} ids
    (checked.val.map fun (q : Calls.GetterEstimate) => some (q.signature,q.frame))
  let updates ← Calls.Forecast.localRows {methods} actionIds
    (((actions.map Subtype.val).getD []).map fun (q : Calls.MoveEstimate) => some (q.signature,q.frame)){pairs}
  return (reads ++ moves).map Calls.Forecast.forSeries ++ views ++ updates{extra}

def forecastRows := Calls.Forecast.replay code creationPlan {ctor} forecast {methods} {ids} schedule
def answers := (forecastRows.map Subtype.val).getD []

theorem verifiedForecast :
    Calls.Forecast.Completed boot code creationPlan {ctor} forecast {methods} {ids} schedule
      (Calls.Forecast.{path}) answers := by
  have ok := Calls.Forecast.extract forecastRows (by native_decide)
  refine Calls.Forecast.complete deployed (by decide +kernel) (by decide +kernel) ?_ ok
  intro l fs rs k created native direct scope ran
  exact Calls.Forecast.{link}
"""


def forecast_source(ns, *, address=False, paired=False, sequential=False):
    proof = _series(ns, paired) if sequential else _independent(ns, address)
    return proof + """

def childJson (x : World.Execution.Observation) : Json :=
  Json.mkObj [
    ("sender", toJson x.frame.sender.val), ("target", toJson x.frame.codeAt.val),
    ("data", toJson (x.frame.data.map UInt8.toNat)),
    ("output", toJson ((World.Calls.data x.exit).map UInt8.toNat)),
    ("static", toJson (x.kind == .staticCall)), ("gas", toJson x.frame.gas),
    ("used", toJson (x.frame.gas - x.gasLeft))]

def logJson (x : Storage.Log) : Json :=
  Json.mkObj [("address", toJson x.address), ("topics", toJson x.topics),
    ("data", toJson (x.data.map UInt8.toNat))]

def forecastJson (x : Calls.Forecast.Quote) : Json :=
  let (a,r) := x
  Json.mkObj [
    ("intrinsic", toJson r.intrinsic), ("gross", toJson r.gross),
    ("refund", toJson r.refund), ("used", toJson r.used),
    ("logs", toJson (r.logs.map logJson)), ("children", toJson (r.children.map childJson)),
    ("signature", toJson a.signature), ("frame", toJson a.frame),
    ("returns", toJson a.returns), ("requests", toJson a.requests),
    ("cells", toJson (a.cells.map fun (peer, cell) =>
      Json.mkObj [("token", toJson peer.val), ("slot", toJson cell.slot)]))]
"""


def forecast_report(report, data, raw, audit):
    calls = data["forecasts"]
    inputs = json.loads(raw, object_pairs_hook=verify.unique)
    digest = hashlib.sha256(raw).hexdigest()
    if data.get("forecastInput") != digest or data.get("forecastSeries") is not inputs.get("sequential", False):
        raise ValueError("Fixed forecast input or mode changed during verification")
    peers = {seed["address"] for seed in inputs["certifiedTokens"]}
    methods = {m["selector"]: m for m in report["methods"] if "prediction" in m or
               (inputs.get("sequential") and m.get("status") == "conditional" and "requests" not in m)}
    if not calls or "token" not in report:
        raise ValueError("Missing certified Fixed token predictions")
    if type(data["deployment"]) is not int or data["deployment"] <= 0:
        raise ValueError("Invalid Fixed forecast deployment gas")
    for request, call in zip(inputs["requests"], calls, strict=True):
        method = methods.get(request["data"][:10].lower())
        if (not method or type(call.get("frame")) is not int or
                call.get("requests") != method.get("requests", []) or
                any(call.get(k) != method[k] for k in ("signature", "frame"))):
            raise ValueError("Forecast differs from certified method")
        fixed_forecast_receipts.validate(request, call, inputs["client"])
        if any(child["target"] not in peers for child in call["children"]):
            raise ValueError("Unlisted Fixed forecast token")
    report["token"]["requests"] = {
        "sha256": digest,
        "deployment": data["deployment"],
        "scope": "Independent calls from the constructor result and declared token seeds. "
                 "Deployment includes intrinsic and deposit, with fresh address, zero value, "
                 "empty access list and no suffix. The constructor establishes the invariant. "
                 "Each frame budget guarantees success and ABI return words for that input "
                 "in a concrete journal with the client's deployed storage and the certified "
                 "token code and slots computed from the seeds. Calls start with zero value, "
                 "depth and transient storage. Only sender, client and precompiles start warm. "
                 "Exact costs and receipts use the specified frame budget, including calldata "
                 "and the capped refund in used. No live state or token deployment "
                 "history is verified.",
        "trust": audit,
        "calls": calls,
    }
    if inputs.get("sequential"):
        report["token"]["requests"].update(
            sequential=True,
            scope="One deployment and an ordered history of successful transactions at the "
                  "specified frame budgets. The client starts at the constructor result and "
                  "the certified tokens at the declared seeds. Each request inherits persistent "
                  "state and resets transaction-local state. Calls start with zero value, depth "
                  "and transient storage. Only sender, client and precompiles start warm. The "
                  "source history, ABI results, ordered token requests, replies, logs and prices "
                  "refer to the same execution. All seeded and accessed token balances and "
                  "allowances match the model after every transaction. Used gas includes "
                  "calldata and capped refunds. "
                  "Deployment includes intrinsic and deposit with a fresh address, zero value, "
                  "empty access list and no suffix. No live state or token deployment history "
                  "is verified.")
