"""Export bounds only from a freshly replayed Fixed image, never from package code."""
import hashlib
import json
import re

import auto_trust
import fixed_prediction_inputs

import fixed_action_gas
import fixed_query_gas
import fixed_ramp_action_gas
import fixed_token_gas
import lake_build
import verify
from backend import fixed


PAIR_MODULE = "IR.Auto.Batch.PairGas"
PAIR_REASON_MODULE = "IR.Auto.Batch.PairReasonGas"
SEQUENCE_MODULE = "IR.Auto.Batch.SequenceGas"


def local_sequences(files):
    # Sequence traces can also contain external calls. These need a different
    # price. Lean independently excludes every nonterminal frontier here.
    return (files and "def errors : List ErrorDecl :=" in files.get("Certificate.lean", "") and
            not fixed_token_gas.enabled(files))


def modules(shared, arithmetic=False):
    return ("IR.Auto.Batch.GetterGas", *fixed_query_gas.modules(shared, arithmetic),
            *fixed_action_gas.modules(shared))


def tables(shared, files=None):
    # Each row group supplies a proof root, a list of ABI indices and whether
    # its methods are views. Different groups may interleave in the DSL.
    groups = [("checked", "ids", True)]
    if shared:
        rows = fixed_query_gas.arithmetic_rows(files)
        if rows:
            groups.extend((f"queries{i}", f"queryIds{i}", True) for i, _ in rows)
        else:
            groups.append(("queries", "queryIds", True))
        groups.extend((f"rampActions{i}", f"rampIds{i}", False)
                      for i, _ in fixed_ramp_action_gas.rows(files))
    groups.append(("actions", "actionIds", False))
    if local_sequences(files):
        groups.append(("localSequences", "sendIds", False))
    if fixed_action_gas.paired(files):
        groups.append(("pairReads", "pairReadIds", True))
        groups.append(("pairActions", fixed_action_gas.pair_indices(files), False))
    groups.extend(fixed_token_gas.groups(files))
    return groups


def source(ns, code, *, shared, paths, files, requests=None):
    """Check the final byte image against the DSL-derived subset in source order.

    For a shared kernel, the public reads use a different proof namespace and
    an empty read list can be omitted by the emitter. In both cases the DSL
    selects getters independently, so omitting a nonempty trace list fails.
    """
    entry, wire, router = ("entry", "wiring", "table") if shared else ("entries", "wired", "router")
    scope = "open FixedRequest.Image" if shared else ""
    arithmetic = bool(fixed_query_gas.arithmetic_rows(files))
    imports = "\n".join("import Hence." + name for name in modules(shared, arithmetic))
    audits, output = [], []
    external = fixed_token_gas.enabled(files)
    paired = fixed_action_gas.paired(files)
    address = not shared and "def fields := infer_address_reads " in files["Certificate.lean"]
    inputs = forecast = local = ""
    if local_sequences(files):
        imports += "\nimport Hence." + SEQUENCE_MODULE
        local = """
def localSequences := Calls.estimateRows
  (meaning := Calls.SequenceFunded code router
    (Eventful.Ready (fun a => FrameProof.Words slots a ∧ Safe a) slots) slots)
  (Calls.priceSequence router)
  (Calls.sequenceSchedule (indices := sendIds) (ts := callTraces)
    entries destinations wired (by verify_sequence_paths) moveSemantics)
"""
    typed_pair = fixed_action_gas.pair_errors(files)
    pair_schedule = ""
    if paired:
        pair_schedule = fixed_action_gas.pair_source(
            ns, typed=typed_pair and "def pairChanges : List PairWrites.Trace" in files["Certificate.lean"],
            indices=fixed_action_gas.pair_indices(files))
    if typed_pair:
        imports += "\nimport Hence." + PAIR_REASON_MODULE
    if local_sequences(files) or typed_pair:
        declarations = "pairErrors" if typed_pair else "errors"
        output.append(f'''("errors", toJson (FixedRequest.{declarations}.map fun e => Json.mkObj [
    ("signature", toJson e.canonical), ("selector", toJson e.selector),
    ("words", toJson ((e.inputs.flatMap DSL.Fixed.Field.layout).map DSL.Fixed.Atom.abi))]))''')
    if requests is not None:
        if shared or not external:
            raise ValueError("Fixed token forecast requires a certified external call schedule")
        inputs, sequential = fixed_prediction_inputs.parse(requests)
        imports += "\nimport Lean.Elab.Tactic.ElabTerm\nimport Lean.Util.CollectAxioms"
        imports += "\nimport Hence." + (fixed_token_gas.SERIES if sequential else fixed_token_gas.FORECAST)
        forecast = fixed_token_gas.forecast_source(ns, address=address, paired=paired, sequential=sequential)
        audits.append("#print axioms " + fixed_token_gas.THEOREM)
        audits.append(auto_trust.REPORT.replace("Hence.Request.delivered", fixed_token_gas.THEOREM))
        output.append('("forecasts", toJson (answers.map forecastJson))')
        output.append(f'("forecastInput", toJson "{hashlib.sha256(requests).hexdigest()}")')
        output.append(f'("forecastSeries", toJson {str(sequential).lower()})')
        output.append('("deployment", toJson (Calls.Forecast.deployment boot code creationPlan forecast))')
    if address:
        selector, getter = "infer_address_read_rows", "infer_address_reads"
        layout = "scalarSlots with_book accountBase"
        estimate = ("Calls.getterEstimatesWith Batch.AddressReads.endpoint "
                    "Batch.AddressReads.size Batch.AddressReads.agreesAt")
        projection = "verify_address_projection layout, slots, scalarSlots, accountBase"
    else:
        selector, getter, layout = "infer_read_rows", "infer_reads", "slots"
        estimate = "Calls.getterEstimates"
        projection = "verify_projection layout"
    if external:
        imports += "\nimport Hence.IR.Auto.InferRemote\nimport Hence.IR.Auto.InferSends"
        imports += "\nimport Hence." + fixed_token_gas.MODULE
        audits.append("#print axioms Hence.FixedGas.tokenEffects")
        output.append('("tokenRuntime", toJson (Token.code.map UInt8.toNat))')
    if paired:
        imports += "\nimport Hence." + PAIR_MODULE
    for root, indices, _ in tables(shared, files):
        audits.append("#print axioms Hence.FixedGas." + root)
        if root in fixed_token_gas.PREDICTIONS:
            output.append(f'("{root}", externalJson {indices} ({root}.map (·.val)))')
            continue
        if root == "pairActions":
            rows = f"({root}.map (·.val)).map fun rows => rows.map fun row => row.map"
        elif root == "checked":
            rows = "checked.val.map"
        else:
            rows = f"(({root}.map (·.val)).getD []).map"
        output.append(f'''("{root}", Json.mkObj [("indices", toJson {indices}),
      ("bounds", toJson ({rows} fun b => Json.mkObj [
        ("signature",toJson b.signature), ("body",toJson b.body), ("frame",toJson b.frame)]))])''')
    exports = ",\n  ".join(output)
    audit = "\n".join(audits)
    return f"""{imports}
import Certificate
{inputs}
namespace Hence.FixedGas
open EVM IR IR.Auto IR.Auto.FrameProof DSL.Fixed IR.Auto.Batch.Timed FixedRequest Lean
{scope}
set_option maxHeartbeats 16000000
set_option maxRecDepth 64000

def ids := {selector} _root_.{ns}.methods using {layout}
def layout := {getter} (pick _root_.{ns}.methods ids) using {layout}
def checked : {{bs : List Calls.GetterEstimate //
    FixedEntry.Checked {list(code)} {router} (_root_.{ns}.methods.map DSL.Fixed.Endpoint.header) rows ∧
    Surface.Projection layout slots ∧
    obligations (Calls.GetterEstimate.Valid {list(code)} layout)
      (pick _root_.{ns}.methods ids) bs}} := by
  let cert := {estimate} (layout := layout) (ts := {paths})
    _root_.{ns}.methods ids {entry} destinations
    (by verify_read_paths) (by replay_reads) {wire} rfl
  exact ⟨cert.val, {entry}, by {projection}, cert.property⟩

{fixed_query_gas.source(ns, shared=shared, files=files)}
{fixed_ramp_action_gas.source(ns, shared=shared, files=files)}
{fixed_action_gas.source(ns, shared=shared, files=files)}
{pair_schedule}
{local}
{fixed_token_gas.source(ns, address=address) if external else ""}
{forecast}
def dispatch (h : DSL.Fixed.Header) :=
  Calls.frameEstimate {router} {{ h with «view» := true }} 0

theorem dispatch_eq {{h : DSL.Fixed.Header}} {{f : World.Frame}}
    (hit : Region.sig (World.Pure.input f) = FixedEntry.tag h)
    (ok : Region.allowed h.size (World.Pure.input f)) :
    dispatch h = FixedEntry.fee {router} f h :=
  Calls.frameEstimate_eq (p := {router}) (h := {{ h with «view» := true }}) (budget := 0) hit ok

def header (h : DSL.Fixed.Header) : Json :=
  Json.mkObj [("signature", toJson h.canonical), ("selector", toJson (FixedEntry.tag h)),
    ("view", toJson h.view), ("minCalldataBytes", toJson h.size),
    ("entryFee", toJson (dispatch h))]

#eval IO.println ("FIXED_GAS " ++ (Json.mkObj [
  ("methods", toJson (_root_.{ns}.methods.map fun d => header d.header)),
  {exports}
  ]).compress)
end Hence.FixedGas
{audit}
#print axioms Hence.FixedGas.dispatch_eq
"""


def _forecast_audit(output, facts, trust):
    if (trust or {}).get("policy") != "native":
        raise ValueError("Fixed token forecast requires --trust native")
    audit = auto_trust.Audit("native", namespaces=("FixedGas", "FixedRequest"))
    audit.collect(facts, "", output)
    audit.report["theorem"] = fixed_token_gas.THEOREM
    # All imported native claims must agree with the independently replayed
    # certificate. Only the result of the selected forecast may add a decision.
    base = {row["name"]: row for row in trust.get("additional", [])}
    decisions = []
    for row in audit.report["additional"]:
        if row["name"].startswith(fixed_token_gas.THEOREM + "._native."):
            decisions.append(" ".join(row["claim"].split()))
        elif row != base.get(row["name"]):
            raise ValueError("Unexpected Fixed forecast assumption")
    if decisions != ["decide (Hence.FixedGas.forecastRows.isSome = true) = true"]:
        raise ValueError("Missing or unexpected Fixed forecast decision")
    return audit.report


def _error_index(errors):
    # Same reserved selectors as DSL.Fixed.ErrorDecl.catalogValid. Dispatch by
    # selector alone, never use payload length to resolve a collision.
    by_tag = {}
    for row in errors:
        tag = row["selector"]
        if (not re.fullmatch(r"0x[0-9a-f]{8}", tag) or tag in by_tag or
                tag in {"0x00000000", "0xffffffff", "0x08c379a0", "0x4e487b71"}):
            raise ValueError("Invalid or ambiguous Fixed error selector")
        by_tag[tag] = row
    return by_tag


def decode_revert(report, raw: bytes):
    """Read a reverted frame with the checked report for that runtime.

    Return the signature and static ABI words (vectors flattened), or None for
    empty REVERT. This display helper is not an input to the Lean certificate.
    """
    if not isinstance(raw, bytes):
        raise TypeError("Expected raw REVERT bytes")
    errors = _error_index(report["errors"])
    if not raw:
        return None
    row = errors.get("0x" + raw[:4].hex())
    if row is None or len(raw) != 4 + 32 * len(row["words"]):
        raise ValueError("Unknown selector or wrong Fixed error length")
    values = []
    for i, kind in enumerate(row["words"]):
        value = int.from_bytes(raw[4+32*i:36+32*i], "big")
        if kind == "int128":
            value = value if value < 2**255 else value - 2**256
            valid = -2**127 <= value < 2**127
        else:
            valid = value < {"uint256": 2**256, "bool": 2, "address": 2**160}.get(kind, 0)
        if not valid:
            raise ValueError("Noncanonical Fixed error argument")
        values.append(value)
    return row["signature"], values


def parse(output, files, trust, *, shared, requests=None):
    # Any native facts must already have been audited on the base certificate.
    roots = re.findall(r"^'Hence\.FixedGas\.(\w+)' depends on axioms: \[([^\]]*)\]$", output, re.M)
    lines = re.findall(r"^FIXED_GAS (.+)$", output, re.M)
    groups = tables(shared, files)
    expected = ["dispatch_eq", *(name for name, _, _ in groups)]
    if fixed_token_gas.enabled(files):
        expected.append("tokenEffects")
    if requests is not None:
        expected.append("verifiedForecast")
    if sorted(k for k, _ in roots) != sorted(expected) or len(lines) != 1:
        raise ValueError("Missing or ambiguous Fixed gas evidence")
    used = {item.strip() for key, items in roots if key != "verifiedForecast" for item in items.split(",")}
    allowed = verify.ALLOWED | {fact["name"] for fact in (trust or {}).get("additional", [])}
    if used - allowed:
        raise ValueError(f"Unexpected Fixed gas axioms: {sorted(used - allowed)}")
    if requests is not None:
        facts = {item.strip() for item in dict(roots)["verifiedForecast"].split(",")}
        audit = _forecast_audit(output, facts, trust)
        used.update(facts)
    data = json.loads(lines[0], object_pairs_hook=verify.unique)
    methods = data["methods"]
    abi = json.loads(files["abi.json"], object_pairs_hook=verify.unique)
    signatures = [d["name"] + "(" + ",".join(a["type"] for a in d["inputs"]) + ")"
                  for d in abi if d["type"] == "function"]
    if signatures != [h["signature"] for h in methods]:
        raise ValueError("Fixed gas methods differ from ABI")
    for h in methods:
        if type(h["entryFee"]) is not int or h["entryFee"] <= 0:
            raise ValueError("Invalid entry fee")
        h.update(selector=f"0x{h['selector']:08x}", status="unknown", frame=None, body=None)
    seen = set()
    paired = fixed_action_gas.paired(files)
    for root, _, view in groups:
        last = -1
        table = data[root]
        if not isinstance(table["bounds"], list):
            raise ValueError("Missing Fixed gas schedule")
        for i, row in zip(table["indices"], table["bounds"], strict=True):
            if type(i) is not int or not last < i < len(methods) or i in seen:
                raise ValueError("Invalid or duplicate gas index")
            seen.add(i)
            last = i
            h = methods[i]
            if root in fixed_token_gas.PREDICTIONS:
                if row is None:  # No proof for this external ABI or trace.
                    h["reason"] = "No certified token prediction for this external ABI or trace."
                    continue
                h.update(prediction=fixed_token_gas.PREDICTIONS[root], requests=row["requests"])
            if root == "pairActions" and row is None and h["view"] is False:
                h["reason"] = "No certified gas bound for this pair update trace."
                continue
            if ((view is not None and h["view"] is not view) or h["signature"] != row["signature"] or
                    type(row["body"]) is not int or row["body"] <= 0 or
                    type(row["frame"]) is not int or
                    row["frame"] != h["entryFee"] + row["body"] + (0 if h["view"] else 105)):
                raise ValueError("Gas bound does not match the checked method")
            h.update(status="conditional", body=row["body"], frame=row["frame"])
    for h in methods:
        if h["status"] == "unknown":
            h.setdefault("reason", "No checked frame schedule for this method.")
    code = bytes.fromhex(files["runtime.hex"])
    report = {
        "format": "hence-fixed-gas-v1",
        "runtime": {"bytes": len(code), "sha256": hashlib.sha256(code).hexdigest()},
        "basis": {"table": "Hence.FixedGas.checked", "entryRule": "Hence.FixedGas.dispatch_eq",
                  "axioms": sorted(used),
                  "tables": ["Hence.FixedGas." + name for name, _, _ in groups]},
        "scope": {
            "entryFee": "Dispatch and minimum calldata length. Excludes body, argument widths "
                        "and lock acquisition.",
            "frame": "Sufficient gas for the checked outcome, including entryFee and body. "
                     "Includes 105 gas for an action guard or probe. Local traces cover index, condition "
                     "and arithmetic reverts. Excludes transaction and deployment gas.",
            "body": "Trace ceiling including cold accesses and, for actions, ABI widths, writes, "
                    "logs and a conservative exit charge.",
            "unknown": "No whole-frame gas estimate supplied.",
        },
        "conditions": [
            "Matching non-precompile runtime and selector, zero call value, sufficient calldata, "
            "and clear transient lock in the owner's storage.",
            "For local actions, a writable call to the runtime at its own address, accepted "
            "argument widths, declared storage representation, word bounds and contract invariant.",
            "For local getters, the owner's slots represent the declared fields and values fit the ABI.",
        ],
        "methods": methods,
    }
    if paired:
        report["conditions"].append(
            "Pair reads include rejection of noncanonical addresses. For a valid pair, DSL "
            "agreement requires the accessed cell to match and its value to fit one word. "
            "A delegated spend requires the caller's allowance cell for the supplied owner "
            "to match the DSL value and fit one word. Histories require LP.Separate and "
            "PairHistory.Covers over the accessed pairs.")
    if local_sequences(files) or fixed_action_gas.pair_errors(files):
        errors = data["errors"]
        expected = [e["name"] + "(" + ",".join(p["type"] for p in e["inputs"]) + ")"
                    for e in abi if e["type"] == "error"]
        if [e["signature"] for e in errors] != expected:
            raise ValueError("Fixed gas errors differ from ABI")
        for e in errors:
            e["selector"] = f"0x{e['selector']:08x}"
        _error_index(errors)
        report["errors"] = errors
        if fixed_action_gas.pair_indices(files) == "ordinaryPairIds":
            report["scope"]["errors"] = ("Declared contract errors. Writers with deferred checks "
                                           "have no separate whole-frame gas estimate.")
        else:
            sources = [name for name, enabled in (("local sequence", local_sequences(files)),
                                                   ("pair update", fixed_action_gas.pair_errors(files))) if enabled]
            report["scope"]["errors"] = (
                f"Declared contract errors. The {' and '.join(sources)} bound includes the checked typed "
                "REVERT payload. An empty REVERT carries no typed error.")
    if fixed_token_gas.enabled(files):
        fixed_token_gas.describe(report, data, files)
    if requests is not None:
        fixed_token_gas.forecast_report(report, data, requests, audit)
    return report


def evaluate(folder, ns, files, trust, *, shared, requests=None):
    # The private replay directory contains only regenerated and checked modules.
    code = bytes.fromhex(files["runtime.hex"])
    paths = "paths"
    if shared:
        paths = "readPaths" if "def readPaths :" in files["Certificate.lean"] else "[]"
    extra = [module for module, enabled in ((fixed_token_gas.MODULE, fixed_token_gas.enabled(files)),
                                            (SEQUENCE_MODULE, local_sequences(files)),
                                            (PAIR_REASON_MODULE, fixed_action_gas.pair_errors(files)),
                                            (PAIR_MODULE, fixed_action_gas.paired(files))) if enabled]
    if requests is not None:
        if (trust or {}).get("policy") != "native":
            raise ValueError("Fixed token forecast requires --trust native")
        _, sequential = fixed_prediction_inputs.parse(requests)
        extra.append(fixed_token_gas.SERIES if sequential else fixed_token_gas.FORECAST)
    text = source(ns, code, shared=shared, paths=paths, files=files, requests=requests)
    if extra:
        fixed._lake("build", *("Hence." + m for m in extra))
    path = folder / "FixedGas.lean"
    path.write_text(text)
    env = verify.environment(folder)
    proc = lake_build.read(["lean", "--trust=0", f"--root={folder}", "-o", path.with_suffix(".olean"),
                            path], env=env, cwd=verify.ROOT, capture_output=True, text=True)
    if proc.returncode:
        diagnostic = proc.stdout + proc.stderr
        if requests is not None and "forecastRows.isSome = true\nis false" in diagnostic:
            raise ValueError("Fixed token forecast failed. Check constructor arguments, selectors, "
                             "token addresses, balances, approvals and method preconditions.")
        # Lean may continue evaluating #eval and printing axioms after an error.
        raise ValueError("\n".join(line for line in diagnostic.splitlines()
                                   if not line.startswith(("FIXED_GAS ", "HENCE_AXIOM "))))
    verify._check_modules(env, "FixedGas")
    return parse(proc.stdout, files, trust, shared=shared, requests=requests)
