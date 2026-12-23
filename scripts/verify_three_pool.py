"""Deliver literal initcode, runtime and ABI for a pinned Lean DSL model.

Treat shipped source as bytes. Never add its directory to the import path.
The independent model and certificate modules come from the local checkout.
"""
import argparse
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import journal_budget
import lake_build
import protocol_cover as coverage
import verify
from service_requests import frame_inputs, read_requests
from verify_market import IMAGES, bounded, images, read

ROOT = verify.ROOT
LABEL = "ThreePool"
APPROVED = ROOT / "Hence/DSL" / LABEL
PUBLIC = "Public.hence"
SOURCES = (PUBLIC, "Contract.lean", "Assets.lean", "Liquidity.lean", "State.lean", "Math.lean")
RECURRENCES = ("Invariant.hence", "Reserve.hence")
FORMULAS = ROOT / "examples/checked/solvers"
MODULE = "Hence.ThreePool.External"
RATE = "ThreePool.hence"
FILES = {*SOURCES, *RECURRENCES, RATE, *IMAGES, "abi.json"}
RATE_MODULE = "Hence.DSL.Checked.Scale"


def interface_query(public):
    """Resolve the public methods and the optional extension in a single namespace."""
    if public is None:
        return "DSL.ThreePool.interfaceFor"
    return f"""(fun (raw : List Nat) => do
      let base ← DSL.ThreePool.publicFor (← DSL.Source.tokenize {list(public)})
      let ext ← DSL.Fixed.Projection.resolve DSL.ThreePool.projections base.methods base.events
        (← DSL.ThreePool.sourceTail raw) DSL.ThreePool.collections
      pure (DSL.Fixed.Interface.mk DSL.ThreePool.init.inputs
        ((base.methods ++ ext.methods).map DSL.Fixed.Endpoint.header) (base.events ++ ext.events)))"""


@lru_cache(maxsize=8)
def parse_config(raw, public=None):
    """Only a compilation hint. The proof below rechecks the exact input."""
    if len(raw) > 4096:
        raise ValueError(f"Oversized {RATE}")
    lake_build.build("Hence.DSL.ThreePool.Contract", stdout=subprocess.DEVNULL)
    query = f'''import Hence.DSL.ThreePool.Contract
open Hence
set_option maxRecDepth 64000
private def symbol : DSL.Checked.Bin → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .div => "/"
private def display : DSL.Checked.Expr → String
  | .arg _ => "delta"
  | .lit n => toString n
  | .bin op a b => "(" ++ display a ++ " " ++ symbol op ++ " " ++ display b ++ ")"
  | .test .. => "<unsupported>"
#eval show IO Unit from do
  let raw := {list(raw)}
  match DSL.Checked.Scale.parse raw "ThreePool" "lpRate" with
  | .ok s =>
    match DSL.ThreePool.sourceTail raw, {interface_query(public)} raw, DSL.ThreePool.Math.governanceFor raw with
    | .ok tokens, .ok abi, .ok g =>
      unless abi.valid do throw (IO.userError "Invalid pool ABI")
      let .ok (divisor, bias) := DSL.Checked.ProductRate.parameters (DSL.ThreePool.Math.chargeSource raw)
        | throw (IO.userError "Invalid fee rule")
      let .ok scale := DSL.ThreePool.Math.pairedScaleFor raw
        | throw (IO.userError "Invalid coin precision")
      let .ok output := DSL.Checked.Adjustment.select (DSL.ThreePool.Math.outputSource raw)
        | throw (IO.userError "Invalid swapOutput deduction or divisor")
      IO.println ("CONFIG " ++ (Lean.toJson (s.numerator, s.denominator, (display output :: tokens),
        [g.maxFee, g.maxAdminFee, g.adminDelay, divisor, bias, scale])).compress)
    | .error e, _, _ | _, .error e, _ | _, _, .error e => throw (IO.userError e)
  | .error e => throw (IO.userError e)
'''
    result = lake_build.run(ROOT, "env", "lean", "--stdin", text=True, input=query, capture_output=True)
    if result.returncode:
        raise ValueError((result.stdout + result.stderr).strip())
    (n, (d, (tokens, policy))), = (json.loads(x[7:]) for x in result.stdout.splitlines() if x.startswith("CONFIG "))
    if not (0 <= n < 2**256 and 0 < d < 2**256):
        raise ValueError("Invalid lpRate operands")
    return n, d, tuple(tokens), tuple(policy)


def parse_rate(raw):
    return parse_config(raw)[:2]


def rate_binding(raw, public):
    n, d = parse_rate(raw)
    return (f"import {RATE_MODULE}\n",
            f"def publicSource : List Nat := {list(public)}\n"
            f"def rateSource : List Nat := {list(raw)}\n",
            '  DSL.ThreePool.PublicRealized publicSource ∧\n'
            '  DSL.Checked.Scale.Realizes rateSource "ThreePool" "lpRate" DSL.ThreePool.Math.lpRate ∧\n'
            '  DSL.Checked.ProductRate.Realizes (DSL.ThreePool.Math.chargeSource rateSource)\n'
            '    DSL.ThreePool.Math.feeDenominator DSL.ThreePool.Math.charge ∧\n'
            '  DSL.Checked.Adjustment.Realizes (DSL.ThreePool.Math.outputSource rateSource)\n'
            '    DSL.ThreePool.Math.swapOutput ∧\n'
            '  (DSL.ThreePool.Math.governanceFor rateSource).toOption = some DSL.ThreePool.governance ∧\n'
            '  (DSL.ThreePool.Math.pairedScaleFor rateSource).toOption = some DSL.ThreePool.Math.pairedScale ∧\n'
            '  (∀ i, DSL.ThreePool.Math.unit i = if i = 0 then 1 else DSL.ThreePool.Math.pairedScale) ∧\n'
            '  DSL.Fixed.Projection.Realizes (DSL.ThreePool.extensionFor rateSource)\n'
            '    DSL.ThreePool.baseMethods DSL.ThreePool.methods\n'
            '    DSL.ThreePool.Events.builtins DSL.ThreePool.Events.all ∧\n'
            '  (DSL.ThreePool.interfaceFor rateSource).toOption = some DSL.ThreePool.abi ∧\n',
            "  have shared : publicSource = DSL.ThreePool.publicBytes := (by decide +kernel)\n"
            "  rw [shared]\n"
            "  refine ⟨DSL.ThreePool.publicRealized, ?_⟩\n"
            f"  refine ⟨DSL.Checked.Scale.realizes ⟨{n}, {d}⟩ (by decide +kernel) (fun _ => rfl), ?_⟩\n"
            "  refine ⟨DSL.Checked.ProductRate.realizes DSL.ThreePool.Math.feeBias (by decide +kernel) (fun _ _ => rfl), ?_⟩\n"
            "  refine ⟨DSL.Checked.Adjustment.realizes DSL.ThreePool.Math.outputRule (by decide +kernel), ?_⟩\n"
            "  refine ⟨by decide +kernel, ?_⟩\n"
            "  refine ⟨by decide +kernel, ?_⟩\n"
            "  refine ⟨fun _ => rfl, ?_⟩\n"
            "  refine ⟨DSL.Fixed.Projection.realizes _ _ _ _ _ (by decide +kernel) rfl rfl, ?_⟩\n"
            "  refine ⟨rfl, ?_⟩\n")


def literal(name, bs):
    # Short chains of appends keep the elaborator independent of image size.
    rows = [bs[i:i+512] for i in range(0, len(bs), 512)]
    parts = [f"{name}_{i}" for i in range(len(rows))]
    chunks = "".join(f"private def {key} : EVM.Bytes := {list(row)}\n"
                     for key, row in zip(parts, rows))
    return chunks + f"def {name} : EVM.Bytes := " + " ++ ".join(parts) + "\n"


def formula_sources(files):
    return (f'def invSource : List Nat := {list(files["Invariant.hence"])}\n'
            f'def reserveSource : List Nat := {list(files["Reserve.hence"])}\n')


ROLES = ("lp", "coin0", "coin1", "coin2")
PROVIDERS = (2, 1, 1, 1)


def receipts(folder):
    from fixed_project_history import read as read_history
    from fixed_project_replay import Replay
    trace = read_history(folder / "history.jsonl", "pool", ROLES, PROVIDERS, static_from=("lp",))
    if any("timestamp" not in row for row in trace.trace):
        raise ValueError("ThreePool history requires each block timestamp")
    return Replay(trace, folder / "gas.tsv", LABEL)


def check_manifest(folder, history, files, peers):
    """Optional benchmark metadata is a consistency check, never a source of code."""
    if folder is None:
        return
    path = folder / "inputs.json"
    if not path.exists() and not path.is_symlink():
        return
    from value_replay import check_images
    manifest = json.loads(bounded(path, 100_000), object_pairs_hook=verify.unique)
    roles = history.workload.roles
    if (not isinstance(manifest, dict) or manifest.get("hardfork") != "Cancun"
            or manifest.get("deployOrder") != [t["role"] for t in history.workload.trace[:len(roles)]]
            or json.dumps(manifest.get("indices"), sort_keys=True) != json.dumps(roles, sort_keys=True)
            or json.dumps(manifest.get("history"), sort_keys=True) != json.dumps(history.report(), sort_keys=True)):
        raise ValueError("ThreePool receipt manifest differs from the Cancun history or role mapping")
    lp, coin = peers
    check_images(manifest.get("images"), [
        tuple(images(files)),
        (peer_image(ROOT / "backend/token.creation.hex"), coin),
        (peer_image(ROOT / "backend/curve_lp.creation.hex"), lp),
    ])


def build_replay():
    lake_build.build("Hence.CurveLP.Replay", "Hence.CurveLP.Bootstrap", "Hence.CurveLP.Catalog",
                     "Hence.IR.Auto.Batch.JournalCheck", "Hence.IR.Auto.Batch.JournalBook", "Hence.CurveLP.Text",
                     "Hence.IR.Auto.Batch.ProjectInputs", "Hence.IR.Auto.Batch.JournalReport",
                     "Hence.IR.Auto.Batch.ServiceLeaves", "Hence.IR.Auto.Batch.JournalWhole",
                     "Hence.IR.Auto.Batch.JournalClosed", "Hence.ThreePool.AddressArguments",
                     "Hence.CurveLP.Wire", "Hence.ThreePool.ShareReads", "Hence.ThreePool.LocalFrames",
                     "Hence.ThreePool.MoveBudgets", "Hence.ThreePool.ReadBudgets",
                     "Hence.ThreePool.ReadSuccess", "Hence.ThreePool.Settlement", "Hence.ThreePool.Launch")


LP_CORE = ["totalSupply", "mint", "burnFrom", "balanceOf", "allowance", "transfer"]
LP_METADATA = ["minter", "decimals", "set_minter", "name", "symbol"]
LP_METHODS = LP_CORE + LP_METADATA
LP_WRITABLE = LP_CORE + ["approve", "transferFrom"] + LP_METADATA


def lp_queries(history):
    # The selector set and both visit counts are independently checked in Lean.
    return sum(row["role"] == "lp" and row["type"] == "CALL" and
               row["input"].lower().startswith("0xe1430e06") for row in history.workload.trace)


def lp_frames(history, cut):
    token = history.workload.addresses["lp"]
    return sum(frame["to"].lower() == token and frame["type"] != "CREATE"
               for row in history.workload.trace[cut:] for frame in (row, *row["children"]))


def lp_suffix(history):
    # The universal law may start at *any* represented boundary. For this
    # workload select the suffix following setup / the last direct LP call.
    rows = history.workload.trace
    cut = max(row["index"] for row in rows if row["role"] == "lp" or
              (row["type"] == "CREATE" and row["role"] == "pool"))
    return cut, lp_frames(history, cut)


def initializations(history):
    """An unconditional LP base plus the optional issuer handoff directly following activation."""
    rows = history.workload.trace
    start, = (t["index"] for t in rows if t["type"] == "CREATE" and t["role"] == "pool")
    creator, = (t["from"] for t in rows if t["type"] == "CREATE" and t["role"] == "lp")
    bases = [dict(transaction=start, issuer=creator.lower())]
    if start < len(rows):
        t = rows[start]
        if (t["role"] == "lp" and t["ok"] and t["input"].lower().startswith("0x1652e9fc")
                and len(t["input"]) >= 74):
            bases.append(dict(transaction=start + 1, issuer="0x" + t["input"][34:74].lower()))
    return bases


def pool_handoff(history):
    bases = initializations(history)
    return len(bases) == 2 and bases[1]["issuer"] == history.workload.addresses["pool"].lower()


def scenario(trace, path):
    if trace is not None:
        return receipts(trace), read_requests(path) if path is not None else None
    if path is None:
        return None, None
    from fixed_project_replay import CreationReplay
    raw = bounded(path, 4 * 1024 * 1024)
    obj = json.loads(raw, object_pairs_hook=verify.unique)
    from fixed_project_replay import _hex
    if not isinstance(obj, dict) or obj.keys() - {"balances"} != {"deployments", "requests"}:
        raise ValueError("--requests requires deployments and requests when --replay is absent")
    frames = frame_inputs(obj["requests"], raw, allow_empty=True)
    history = CreationReplay(obj["deployments"], "pool", ROLES, PROVIDERS, frames[1], allow_prices=True)
    raw_balances = obj.get("balances", {})
    if not isinstance(raw_balances, dict):
        raise ValueError("expected balances by address")
    for account, amount in raw_balances.items():
        address = _hex(account, 20).lower()
        if address in history.balances or type(amount) is not int or not 0 <= amount < 2**256:
            raise ValueError("expected a unique address and uint256 balance")
        history.balances[address] = amount
    if sum(history.balances.values()) >= 2**256:
        raise ValueError("total opening balances exceed uint256")
    return history, frames


def journal_queries(history, requests):
    # A hint for the statement. Lean checks this against all actual frames.
    if requests is None:
        return lp_queries(history)
    return requests[2].count((history.workload.addresses["lp"], "0xe1430e06"))


def replay_report(history, trust, requests=None):
    start, = (t for t in history.workload.trace if t["type"] == "CREATE" and t["role"] == "pool")
    skip, visits = lp_suffix(history)
    lp_history = dict(theorem="ProjectReplay.ProfileAccounting",
                      methods=LP_METHODS,
                      scope="any represented boundary followed by covered direct and nested LP inputs",
                      initialized=dict(theorem="ProjectReplay.Initialized", starts=initializations(history),
                                       scope="all balances and allowances, covered direct and nested LP inputs"),
                      writable=dict(methods=LP_WRITABLE,
                                    scope="any checked LP key set, covered direct and nested LP inputs",
                                    initialized=True, sampledAfter=start["index"],
                                    sampledVisits=lp_frames(history, start["index"]),
                                    keys="Leaf.Ledger.collect", separation="Leaf.Ledger.separated",
                                    selectors="exactly LeafReplay.tags"),
                      sampledAfter=skip, sampledVisits=visits)
    activation = dict(theorem="ProjectReplay.FromActivation", transaction=start["index"],
                      launch=dict(theorem="ThreePool.Launch.Supports", check="ThreePool.Launch.check",
                                  scope="any accepted five constructor inputs, before selecting trades",
                                  prices="optional per CREATE", historyWitness="empty",
                                  policies=["handoff", "decoded"]),
                      address=start["to"].lower(), calls="arbitrary direct invocations",
                      accounting="represented peer states and separated token keys",
                      interleaved=dict(theorem="ProjectReplay.MixedFromActivation",
                                       coins=list(ROLES[1:]), lp="ABI selectors except set_name",
                                       result="exact client storage and DSL history",
                                       accounting="ProjectReplay.TokenAccounting",
                                       scope="sampled coin balances and allowances or checked extension",
                                       lpAccounting=lp_history))
    lp = dict(check="LeafReplay.firstDivergence", model="DSL.CurveLP.program", methods=13,
              scope="supplied trace only, direct and nested, sampled and written slots",
              excluded=["set_name"])
    if queries := lp_queries(history):
        lp.update(methods=14, excluded=[], queries=dict(
            method="set_name", visits=queries, scope="supplied trace only",
            requires=["empty revert on malformed calldata or local gas exhaustion before querying",
                      "isolated STATICCALL to deployed pool view when a query runs"],
            check="executed query, client DSL reply and logical LP string values"))
        writable = lp_history["writable"]
        writable["sampledVisits"] -= queries
        writable.update(excluded=["set_name"], selectors="exactly local LeafReplay.tags",
                        scope="local covered histories only, checked LP keys")
    journals = dict(theorem="ProjectReplay.NetworkFromActivation", calls="arbitrary", selectors="all",
                    contracts=["pool", *ROLES], requires=["Request.payable", "directEntry", "Coverage.Ordinary"],
                    result=["driveJournal", "order", "codePreserved", "FixedNetwork.Path", "Exact", "DSL.Fixed.History"],
                    model="pool", includesDiscarded=True,
                    queries=dict(theorem="ProjectReplay.QueriesFromActivation",
                                 provider="lp", selectors="all", scan="Query.only",
                                 scope="every direct LP call after any admitted prefix",
                                 result=["Gate.Intact", "readOnly subtree", "pool StrictStep"],
                                 includesReverts=True, model="pool",
                                 authorization=dict(method="set_name(string,string)",
                                                    when="accepted header and current issuer equals pool",
                                                    success=["pool unlocked", "sender equals current pool owner"])),
                    books=dict(theorem="ProjectReplay.BooksFromActivation", tokens=list(ROLES[1:]),
                               keys="direct and nested frames of each journal", requires="Token.separated"))
    inputs = dict(afterCreate=start["index"], domain="JournalReplay.Eligible",
                  universal=dict(theorem="JournalReplay.Linked", client="pool",
                                 tokens=list(ROLES[1:]), scope="all eligible requests"),
                  automatic=dict(theorem="JournalReplay.Explained", domain="JournalReplay.requests",
                                 value=0, fee=None, direct=True, keep=[True, False],
                                 calldata="any on pool and coins, local selectors on LP",
                                 result=["driveJournal", "pool projection", "token accounting or key conflict"]),
                  audit="JournalReplay.divergence", models=["ThreePool", "CurveLP", "Token"],
                  tokenInstances=list(ROLES[1:]),
                  scope="selected request sequence", answers="executed",
                  keys=["Leaf.Ledger.separated", "TokenPeers.separate"])
    inputs["localHistory"] = dict(
        theorem="JournalReplay.LocalHistory", domain="JournalReplay.requestsExcept",
        methods=LP_WRITABLE, value=0, fee=None, direct=True, keep=[True, False],
        calldata="arbitrary on pool and coins, all LP except an accepted set_name head",
        excluded=dict(target="lp", selector="0xe1430e06", minBytes=68),
        rejection="exact revert or gas exhaustion, unchanged LP state and no children",
        result="same executed journal, pool projection, independent LP and coin histories or key conflicts",
        scope="all admitted request sequences from activation")
    payment = dict(value="Request.payable", fee="optional, keep=true if priced",
                   settlement="before each call, after previous refunds")
    inputs["prefixHistory"] = dict(
        theorem="JournalReplay.PrefixHistory", domain="JournalReplay.direct",
        methods=LP_WRITABLE + ["set_name"], **payment, direct=True, keep=[True, False],
        calldata="any on pool, coins and LP", scope="every maximal executed prefix from activation",
        result="LP state history or a pair of distinct colliding allowance keys",
        authority="current issuer, actual STATICCALL response",
        callbacks="entire static subtree on the ledger before the write",
        stop="JournalReplay.Diagnosed")
    inputs["jointHistory"] = dict(
        theorem="JournalReplay.JointHistory", domain="JournalReplay.direct",
        scope="every maximal executed prefix from activation", **payment, keep=[True, False],
        calldata="any on pool, coins and LP", shared=["requests", "machine journal", "final ledger"],
        pool="Projected", coins="Accounted or TokenConflict", lp="AuthoredHistory or allowance collision",
        stop="unpayable request or precompile in first unsupported request tree",
        onlyAt=dict(target="lp", method="set_name", issuer="different from pool"))
    inputs["balances"] = dict(theorem="JournalReplay.Balanced", scope="selected requests",
                              accounts=["root senders", "installed sites", "opening balances"],
                              equation="final + sum(gasUsed * gasPrice) = initial", unit="wei")
    if getattr(history, "priced", False):
        inputs["balances"]["activation"] = dict(check="ProjectReplay.creationPaid",
            equation="afterDeployment + sum(createGasUsed * gasPrice) = initial",
            advance="gasLimit * gasPrice before every priced deployment")
        inputs["balances"]["equation"] = "final + sum(callGasUsed * gasPrice) = afterDeployment"
    inputs["selectedNetwork"] = dict(
        theorem="JournalReplay.SelectedNetwork",
        scope="all selected requests", shared=["machine journal", "final ledger"],
        pool="Projected", coins="Accounted", lp="Extended",
        separation="verified on reached keys", requiresSetup=False)
    inputs["addressBook"] = dict(
        theorem="JournalReplay.Participants.Certified",
        accounts="JournalReplay.Participants.infer",
        check="JournalReplay.Participants.inBook",
        scope="completed direct histories with LP pairs and token cells covered by any checked book",
        completion=dict(scope="JournalReplay.setupScope", issuer="pool",
                        condition="LP pairs and coin cells of the inspected prefix are covered",
                        result="complete journal and unchanged issuer"),
        shared=["machine journal", "final ledger"], requiresSetup=False,
        separation="all ordered LP pairs and all token balances and allowances in the book")
    if hasattr(history, "participants"):
        n = len(history.participants)
        inputs["addressBook"].update(
            addresses=[f"0x{a:040x}" for a in history.participants],
            pairs=n*n, cellsPerCoin=n*n+n, lpPairsVisited=history.lp_pairs)
    closed = dict(
        theorem="JournalReplay.Participants.Closed", book="JournalReplay.Participants.ready",
        scope="every finite list of admitted root requests from activation",
        solvency=dict(check="ServiceReplay.Budget.check", source="balances after activation",
                      reserve="sum of value + gas limit * gas price per sender",
                      credits="no future income or refunds"),
        separation="one check for all LP pairs and token cells over the chosen addresses")
    if hasattr(history, "input_participants"):
        who = history.input_participants
        closed.update(addresses=[f"0x{a:040x}" for a in who],
                      pairs=len(who)**2, cellsPerCoin=len(who)**2 + len(who),
                      derivedBy="JournalReplay.Participants.derive")
    inputs["closedHistories"] = dict(
        **closed, policy="handoff", domain="JournalReplay.Participants.admit",
        setup="first retained ordinary LP request hands control to pool",
        excludes=["pool as direct LP sender after handoff"],
        suffix="root inputs only, including discarded requests",
        result="complete execution, projected pool, token and LP histories and unchanged issuer")
    inputs["ordinaryHistories"] = dict(
        **closed, policy="decoded", domain="JournalReplay.Participants.admitDecoded",
        requiresSetup=False, preflight="activation ledger and root inputs only, including discarded requests",
        excluded=dict(target="lp", selector="0xe1430e06", minBytes=68, value=0,
                      minFrameGas=290, validTextBounds=[64, 32]),
        result="one receipt per request, projected pool, token and LP histories",
        issuer="unrestricted", guaranteesSuccess=False)
    if hasattr(history, "input_participants"):
        inputs["closedHistories"]["appliesToInputs"] = history.input_admitted
        inputs["ordinaryHistories"]["appliesToInputs"] = history.ordinary_admitted
    inputs["participantFrames"] = dict(
        theorem="JournalReplay.ParticipantFrames", domain="JournalReplay.direct",
        scope="observed children of non-LP roots in the maximal executable prefix",
        addressArguments=["sender", "self"], includesReverts=True, value=0)
    if hasattr(history, "read_prices"):
        inputs["allMethods"] = dict(
            rule="ThreePool.allMethods", theorem="JournalReplay.Participants.RowSettles",
            scope="each DSL endpoint after every covered direct prefix",
            methods=sum(map(len, (history.local_prices, history.read_prices, history.lp_prices, history.move_prices))),
            requires=["checked participant book containing the pool and sender",
                      "fresh payable direct request with zero value, matching selector and minimum length",
                      "writable frame for state changes"],
            frameGasMinimum=0, guaranteesSuccess=False,
            result="receipt and settlement, restoring the credited world before fees on rejection")
        inputs["coinReads"] = frame_guarantee(history.read_prices, "ReadAfter", "NextRead")
        inputs["lpReads"] = frame_guarantee(history.lp_prices, "LeafAfter", "NextLeaf")
        inputs["localFrames"] = frame_guarantee(history.local_prices, "LocalAfter", "NextLocal")
        inputs["moveFrames"] = frame_guarantee(
            history.move_prices, "After", "afterPrefix", namespace="ThreePool.MoveFrames.")
    inputs["stableRole"] = dict(
        theorem="JournalReplay.StableRole", domain="JournalReplay.afterHandoff",
        setup="successful retained LP call assigning issuer to pool after activation",
        confirmedInTrace=pool_handoff(history), field="issuer", holder="pool",
        scope="every payable direct suffix, arbitrary calldata", **payment,
        excluded="pool as top-level sender to LP", nested="all routed calls",
        result="complete journal and unchanged issuer or distinct colliding LP allowance keys")
    inputs["afterSetup"] = dict(
        theorem="JournalReplay.AfterSetup", domain="JournalReplay.setupScope",
        appliesToInputs=history.setup_scope, checkedBy="Lean evaluation of journalInputs",
        setup="first retained successful LP call leaves the pool as issuer",
        suffix="all payable direct calls except pool as top-level sender to LP", **payment,
        calldata="arbitrary", keep=[True, False],
        shared=["all requests", "machine journal", "final ledger"],
        result="complete pool, LP and coin histories with preserved issuer or conflicting storage keys")
    inputs["probed"] = dict(
        inputs["automatic"], **payment, domain="JournalReplay.complete", calldata="any on pool, coins and LP",
        selected=True, diagnostic=dict(
            theorem="JournalReplay.Diagnosed", domain="JournalReplay.direct",
            result="maximal executed prefix", stop=inputs["jointHistory"]["stop"],
            indexBase=0, issuer="LP issuer before that request"))
    if requests is None:
        inputs.update(source="trace inputs", count=history.workload.rows - start["index"])
    else:
        inputs.update(source="requests", count=len(requests[0]), sha256=requests[1])
    count = journal_queries(history, requests)
    malformed = history.malformed
    inputs["lp"] = dict(theorem="JournalReplay.Catalogued", methods=LP_WRITABLE,
                        requires="every LP frame covered by the local catalog",
                        selected="JournalReplay.Partitioned", covered=count == 0 and malformed == 0,
                        setName=count, malformed=malformed, keys="actual root and nested frames")
    inputs["lp"]["combined"] = dict(
        theorem="JournalReplay.Writable", selected="JournalReplay.SelectedWriter",
        methods=LP_WRITABLE + ["set_name"], covered=True,
        requires=["JournalReplay.Eligible", "JournalReplay.coversWriter"],
        writer="direct set_name, self query limited to a failed static ABI lookup",
        authorization=dict(theorem="JournalReplay.QueryWriterHistory",
                           domain="ServiceRoots.Admits and completed driveJournal",
                           condition="direct set_name with issuer slot equal to the deployed pool",
                           getter="owner()", includesDiscarded=True,
                           result="failure before query or one observed STATICCALL on the pool prefix state",
                           success="unlocked pool and sender equal to decoded owner"),
        result=["DSL write on success", "rollback on failure or discard", "final LP representation"])
    if requests is not None and getattr(history, "execution", None) is not None:
        inputs["execution"] = history.execution
    # Use labels from actual frames, including discarded requests. A call to
    # an ordinary account with no code never counts as a reply from the pool.
    rejected, empty, exhausted = history.before_query, history.no_code, history.exhausted_before_query
    inputs["lp"]["dialogues"] = dict(
        theorem="JournalReplay.Dialogues", scope="selected requests only",
        method="set_name(string,string)", view="owner()", count=count-rejected-empty-exhausted-history.denied_peer,
        rejectedBeforeQuery=rejected, exhaustedBeforeQuery=exhausted, noCode=empty,
        exhaustedAfterQuery=history.exhausted_after_query, exhaustedInQuery=history.exhausted_in_query,
        source="executed STATICCALL", includesDiscarded=True,
        checks=["caller plan", "both ABIs", "client view", "client storage", "child observation"],
        noCodeChecks=["empty runtime", "ordinary address", "empty response", "caller rollback"])
    if history.denied_peer:
        inputs["lp"]["dialogues"].update(
            deniedPeer=history.denied_peer,
            deniedChecks=["deployed provider", "static ABI miss", "isolated failed read", "caller rollback"])
    if history.denied_self:
        inputs["lp"]["dialogues"]["deniedSelf"] = history.denied_self
    journals["inputs"] = inputs
    from fixed_project_replay import CreationReplay
    if isinstance(history, CreationReplay):
        return dict(**history.report(), activation=activation, journals=journals,
                    certificateSHA256=trust["sourceProofSHA256"])
    tokens = dict(check="LeafReplay.firstDivergence", model="DSL.Examples.Token", instances=list(ROLES[1:]),
                  scope="supplied trace only, direct and nested, sampled and written slots")
    return dict(**history.report(), activation=activation, lpModel=lp, tokenModel=tokens, journals=journals,
                certificateSHA256=trust["sourceProofSHA256"])


# Bind local and transfer methods to literal lists alongside the coin and LP read rows.
# An absent or partial table cannot satisfy the delivery statement.
READ_CLAIM = """    JournalReplay.Participants.LocalAfter boot body DSL.ThreePool.methods groups
      ThreePool.storage Ready [(init1,image1),(init2,image2)] trace0 roots lpAddress books journalInputs
      ThreePool.LocalFrames.selected ThreePool.LocalFrames.listed ∧
    (∀ d ∈ DSL.ThreePool.methods, JournalReplay.Participants.RowSettles boot body
        ThreePool.storage Ready [(init1,image1),(init2,image2)] trace0 roots lpAddress books journalInputs d) ∧
    ThreePool.MoveFrames.After [(init1,image1),(init2,image2)] trace0 roots lpAddress books journalInputs
      journalInitial ThreePool.MoveFrames.listed ∧
    ThreePool.MoveForecast.FundedAfter [(init1,image1),(init2,image2)] trace0 roots lpAddress books journalInputs
      journalInitial ThreePool.MoveFrames.listed ∧
    (∃ prices fees, ThreePool.ReadForecast.FundedAfter [(init1,image1),(init2,image2)]
      trace0 roots lpAddress books journalInputs journalInitial prices fees) ∧
    ThreePool.MoveForecast.After [(init1,image1),(init2,image2)] trace0 roots lpAddress books journalInputs
      journalInitial ∧
    ThreePool.ReadForecast.After [(init1,image1),(init2,image2)] trace0 roots lpAddress books journalInputs
      journalInitial ∧
    (∃ prices, JournalReplay.Participants.ReadAfter boot body plan DSL.ThreePool.methods
      ThreePool.storage Ready [(init1,image1),(init2,image2)] trace0 roots lpAddress books journalInputs
      ThreePool.coinMethods ThreePool.remoteRows ThreePool.ReadGas.Coins.traces prices) ∧
    ∃ prices, JournalReplay.Participants.LeafAfter boot body plan DSL.ThreePool.methods
      ThreePool.storage Ready [(init1,image1),(init2,image2)] trace0 roots lpAddress books journalInputs
      CurveLP.External.withKeys journalInitial CurveLP.textSource (CurveLP.Accepts .set_name)
      (fun _ => CurveLP.External.rejection) ThreePool.ReadGas.Shares.peer Leaf.Ledger.Domain.live
      ThreePool.ReadGas.Shares.selected ThreePool.ReadGas.Shares.hints prices"""

def forecast_chain(*, launch):
    separated = "" if launch else """    have disjoint : ThreePool.MoveFrames.separated [(init1,image1),(init2,image2)]
        trace0 lpAddress books = true := by native_decide
"""
    return f"""    have prior := IR.Auto.Batch.JournalReplay.Participants.certify journals origins family stable completed accepted
    have priced : (ThreePool.ReadGas.Coins.table ThreePool.code Token.code).isSome = true := by native_decide
    obtain ⟨prices,measured⟩ := Option.isSome_iff_exists.mp priced
    have shares : (ThreePool.ReadGas.Shares.prices ThreePool.code CurveLP.code).isSome = true := by native_decide
    obtain ⟨fees,quoted⟩ := Option.isSome_iff_exists.mp shares
{separated}    have locals := ThreePool.LocalFrames.afterPrefix (bs := ThreePool.LocalFrames.listed)
      active prior (by native_decide)
    have transfers := ThreePool.MoveFrames.afterPrefix (bs := ThreePool.MoveFrames.listed)
      active prior seedsOK (by native_decide) disjoint
    have moves := ThreePool.MoveForecast.everyBudget active prior seedsOK disjoint
    have reads := ThreePool.ReadForecast.everyBudget active prior seedsOK disjoint
    exact ⟨prior,locals,ThreePool.allMethods locals reads moves,
      transfers,ThreePool.MoveForecast.fundedAfter transfers,
      ⟨prices,fees,ThreePool.ReadForecast.fundedAfter active prior seedsOK disjoint measured quoted
        (by native_decide) (by native_decide)⟩,
      moves,reads,
      ⟨prices,IR.Auto.Batch.JournalReplay.Participants.readAfter active seedsOK prior
      ThreePool.certified (by intro a t h; pool_widths h) ThreePool.installed.screened
      ThreePool.ReadGas.Coins.effects ThreePool.ReadGas.Coins.funded measured⟩,
      fees,IR.Auto.Batch.JournalReplay.Participants.leafAfter active prior
        ThreePool.certified ThreePool.installed.screened IR.Auto.Batch.Leaf.Ledger.Domain.live
        (fun _ => rfl) (by native_decide) ThreePool.ReadGas.Shares.allFunded quoted⟩
"""

READ_DENIAL_EXTRA = 5
READ_REPORT = f"""  let _ : IR.Auto.Batch.Timed.Calls.Disposition.padding (σ := DSL.ThreePool.Pool)
      (.denied []) = {READ_DENIAL_EXTRA} := rfl
  let some prices := ThreePool.ReadGas.Coins.table body coinImage | return ()
  let some shares := ThreePool.ReadGas.Shares.prices body lpImage | return ()
  let rows := fun (bs : List IR.Auto.Batch.Timed.Calls.ReadEstimate) => (Lean.toJson (bs.map fun b => Lean.Json.mkObj [
    ("signature", Lean.toJson b.signature), ("reads", Lean.toJson (b.methods.map (·.canonical))),
    ("body", Lean.toJson b.body), ("frame", Lean.toJson b.frame)])).compress
  IO.println ("HENCE_READ_PRICES " ++ rows prices)
  IO.println ("HENCE_LP_PRICES " ++ rows shares)
  IO.println ("HENCE_LOCAL_PRICES " ++ (Lean.toJson (ThreePool.LocalFrames.listed.map fun b => Lean.Json.mkObj [
    ("signature", Lean.toJson b.signature), ("write", Lean.toJson b.write),
    ("body", Lean.toJson b.body), ("frame", Lean.toJson b.frame)])).compress)
  IO.println ("HENCE_MOVE_PRICES " ++ (Lean.toJson (ThreePool.MoveFrames.listed.map fun b => Lean.Json.mkObj [
    ("signature", Lean.toJson b.signature), ("body", Lean.toJson b.body), ("frame", Lean.toJson b.frame)])).compress)
"""


def frame_prices(report, marker, *, mode="reads"):
    def valid_mode(row):
        if mode is None:
            return True
        if mode == "write":
            return type(row["write"]) is bool
        return (isinstance(row["reads"], list) and row["reads"] and
                all(isinstance(x, str) and x for x in row["reads"]))

    fields = {"signature", "body", "frame"}
    if mode is not None:
        fields.add(mode)
    line, = (x for x in report.splitlines() if x.startswith(marker))
    rows = json.loads(line.removeprefix(marker), object_pairs_hook=verify.unique)
    if (not isinstance(rows, list) or not rows or any(
            not isinstance(row, dict) or row.keys() != fields
            or not isinstance(row["signature"], str) or not row["signature"]
            or not valid_mode(row)
            or type(row["body"]) is not int or type(row["frame"]) is not int
            or not 0 < row["body"] <= row["frame"] for row in rows)
            or len({row["signature"] for row in rows}) != len(rows)):
        raise ValueError("invalid journal frame budgets")
    return rows


def check_frame_coverage(history, abi):
    """Each pool method must occur in exactly one of the four certified tables."""
    methods = {m["name"] + "(" + ",".join(p["type"] for p in m["inputs"]) + ")": m["stateMutability"]
               for m in json.loads(abi, object_pairs_hook=verify.unique) if m["type"] == "function"}
    rows = history.local_prices + history.read_prices + history.lp_prices + history.move_prices
    if (len(history.move_prices) != 6 or len(rows) != len(methods)
            or {row["signature"] for row in rows} != methods.keys()
            or any(methods[row["signature"]] != "nonpayable" for row in history.move_prices)
            or any((methods[row["signature"]] == "nonpayable") != row["write"] for row in history.local_prices)):
        raise ValueError("journal frame budgets do not cover the pool ABI exactly")


def frame_guarantee(rows, theorem, rule, *, namespace="JournalReplay.Participants."):
    report = dict(
        theorem=namespace + theorem,
        rule=namespace + rule,
        scope="next direct pool call after any executed direct prefix covered by any checked book",
        admitted=dict(rule="JournalReplay.Participants.PrefixResult.admitted",
                      book="JournalReplay.Participants.ready",
                      histories=["closedHistories", "ordinaryHistories"], cut="any request boundary"),
        unit="gas excluding transaction intrinsic and access list charges", rows=rows)
    if rule == "NextLocal":
        return dict(
            report,
            requires=["fresh transaction opening, payable request, zero value, matching selector and minimum length",
                      "writable frame for a state change"],
            result="exact journal receipt and settlement, including DSL denials and invalid argument widths",
            gas=dict(threshold="at most the listed frame gas",
                     below="exception with rollback and zero gas left",
                     funded="DSL return or revert with exact bytes and remaining gas",
                     externalCalls=False))
    transfers = rule == "afterPrefix"
    forecast = "ThreePool." + ("Move" if transfers else "Read") + "Forecast."
    requires = ["fresh transaction opening, payable request, zero value and valid ABI envelope",
                "writable frame for a state change", "listed frame gas plus denialExtra on client denial"]
    if transfers:
        requires.append("pool and sender in the checked participant book")
    elif rule == "NextRead":
        requires.append("pool in the checked participant book")
    return dict(
        report,
        requires=requires,
        funded=dict(theorem=forecast + "FundedAfter", rule=forecast + "fundedAfter",
                    prediction="derived from the DSL, request and prefix state"),
        gas=dict(externalCalls=True, denialExtra=0 if transfers else READ_DENIAL_EXTRA),
        result="journal receipt with exact return or revert bytes, every pool storage slot matches "
               "the DSL on success, client denial restores the credited state before settlement")


# Both the concrete replay and the theorem before any trade use these
# same rules for service linking, issuer authorization and participant domains.
def participant_chain(*, launch):
    if launch:
        covered = local = joint = register = ""
        token, books, roots = "s.token", "s.books", "s.roots"
        tags, catalog = "ThreePool.Launch.tags", "CurveLP.External.catalog"
        others, image = "others", "image"
    else:
        token, books, roots = "lpAddress", "books", "roots"
        tags, catalog = "lpTags", "lpCatalog"
        register = "    rw [← lpBytes]\n"
        others = "(by native_decide)"
        image = """(by native_decide : IR.Auto.Batch.ProjectReplay.queryImage
      [(ThreePool.init,ThreePool.code),(init1,image1),(init2,image2)] trace0 lpAddress CurveLP.code = true)"""
        covered = """  have covered := IR.Auto.Batch.ProjectReplay.mixedFromActivation (roots := roots)
      ThreePool.certified ThreePool.fixedPeers routes peers.1 services active access
"""
        local = """  have localProof := IR.Auto.Batch.JournalReplay.certifyHistory
    (catalog := CurveLP.External.withKeys) (c := lpCatalog) (excluded := CurveLP.Accepts .set_name)
    covered present journals origins installed startLP registered (by native_decide)
    CurveLP.External.rejection (fun _ => rfl) (by native_decide) (fun _ => rfl) (fun _ => rfl)
"""
        joint = """  have joint := IR.Auto.Batch.JournalReplay.jointHistory probe.1 probe.2 certifiedPrefix foreign.2
"""
    return f"""  have fit : IR.Auto.Batch.JournalReplay.fits CurveLP.code
      (IR.Auto.Batch.Leaf.Ledger.headers CurveLP.External.withKeys) ThreePool.roles
      [CurveLP.code,Token.code,Token.code,Token.code] = true := by native_decide
  have peers := IR.Auto.FrameProof.Remote.networkPeers.sound ((Bool.and_eq_true _ _).mp network).2
  have services := ThreePool.certified.boundRoles routes (IR.Auto.Batch.JournalReplay.fits.services fit peers.2)
{covered}  have registered : (⟨{token},CurveLP.code,some {tags}⟩ : IR.Auto.Batch.ProjectReplay.Root) ∈ {roots} := by
{register}    exact .head _
{local}  have query := IR.Auto.Batch.ProjectReplay.queriesFromActivation ThreePool.certified journals checked
    {image}
    ThreePool.authorizedByPool
  have probe := IR.Auto.Batch.JournalReplay.probed (providers := [{token}]) journals origins query checked
  have ordinary := (IR.Auto.Batch.JournalReplay.requestsExcept.permitted registered
      (by native_decide : (IR.Auto.Batch.Leaf.Ledger.headers CurveLP.External.withKeys).all
        (fun h => {tags}.contains (EVM.methodID h.canonical)) = true) CurveLP.External.rejection)
  have foreign := IR.Auto.Batch.JournalReplay.foreignEntries (c := {catalog})
    (accepts := CurveLP.Accepts .set_name) ThreePool.certified
    ThreePool.fixedPeers services active journals present {others}
    (ThreePool.certified.network routes network) access ordinary
  have safeFit : IR.Auto.Batch.JournalReplay.fits CurveLP.code ThreePool.lpMethods ThreePool.roles
      [CurveLP.code,Token.code,Token.code,Token.code] = true := by native_decide
  have restricted := ThreePool.certified.boundRoles routes
    (IR.Auto.Batch.JournalReplay.fits.services safeFit peers.2)
  have inner := IR.Auto.Batch.JournalReplay.foreignEntries (c := {catalog})
    (accepts := CurveLP.Accepts .set_name) ThreePool.certified
    ThreePool.fixedPeers restricted active journals present {others}
    (ThreePool.certified.network routes network) access ordinary
  have participants := IR.Auto.Batch.JournalReplay.foreignParticipants (c := {catalog})
    (accepts := CurveLP.Accepts .set_name) ThreePool.certified
    ThreePool.fixedPeers routes ThreePool.localArguments peers.2 active journals present {others}
    (ThreePool.certified.network routes network) access ordinary
  have cert := CurveLP.installedText
  unfold CurveLP.InstalledText at cert
  have family := IR.Auto.Batch.JournalReplay.authoredOn (fun _ => CurveLP.External.rejection)
    foreign.1 startLP (by native_decide) (fun _ => rfl) (fun _ => rfl)
    IR.Auto.Batch.Leaf.Ledger.Domain.live (fun _ => rfl) (fun _ _ _ => Iff.rfl) (fun _ => cert)
  have certifiedPrefix := IR.Auto.Batch.JournalReplay.prefixHistory probe.2 family
{joint}  have stable := IR.Auto.Batch.JournalReplay.stableRole (field := "issuer") probe.2 certifiedPrefix foreign.2
    inner.1 CurveLP.textBinding (fun _ => rfl) IR.Auto.Batch.Leaf.Ledger.Domain.live
    (fun _ _ _ => Iff.rfl) (fun _ => rfl) (by native_decide)
  have abi : IR.Auto.Batch.JournalReplay.Participants.abiOK ThreePool.roles CurveLP.textSource.owner = true :=
    by decide +kernel
  have closed := IR.Auto.Batch.JournalReplay.Participants.closed journals origins family stable query
    participants access ordinary abi
  have reader := CurveLP.installedArguments
  unfold CurveLP.InstalledArguments at reader
  have withoutSetup := IR.Auto.Batch.JournalReplay.Participants.closedDecoded journals origins family stable query
    participants access ordinary abi foreign.2 present reader
"""


def launch_proof():
    return """theorem deriveLaunch (s : ThreePool.Launch.Start) (ok : s.check = true) : s.Law := by
  unfold ThreePool.Launch.Start.check at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨valid,access⟩,checked⟩,seedsOK⟩,present⟩,allowed,clean⟩,image⟩,others⟩,disjoint⟩,completed⟩,trial⟩ := ok
  have clean0 := Bool.and_eq_true_iff.mpr ⟨allowed,clean⟩
  have network : IR.Auto.FrameProof.Remote.networkChecks ThreePool.code ThreePool.roles
      [CurveLP.code,Token.code,Token.code,Token.code] = true := by native_decide
  have linked := ThreePool.link network
  obtain ⟨_,_,routes,_,_,_,_,bound,assets,_,_,_,total,_⟩ := linked
  have active := IR.Auto.Batch.ProjectReplay.fromActivation total assets valid
  have journals := IR.Auto.Batch.ProjectReplay.networkFromActivation
    (IR.Auto.Batch.Timed.FixedNetwork.deployments ThreePool.certified) active checked access
  have origins : IR.Auto.Batch.ProjectReplay.BooksFromActivation ThreePool.init ThreePool.code
      ThreePool.Launch.peers s.txs s.books :=
    IR.Auto.Batch.ProjectReplay.booksFromActivation seedsOK
  have mixed := IR.Auto.Batch.ProjectReplay.mixedFromActivation
      (roots := s.roots) ThreePool.certified ThreePool.fixedPeers routes
      (IR.Auto.FrameProof.Remote.networkPeers.sound ((Bool.and_eq_true _ _).mp network).2).1
      bound active access
  have startLP : ∀ d, IR.Auto.Batch.ProjectReplay.installed ThreePool.init ThreePool.code
      ThreePool.Launch.peers s.txs s.token (CurveLP.External.withKeys d) = true ∧
      IR.Auto.Batch.ProjectReplay.Initialized ThreePool.init ThreePool.code
        ThreePool.Launch.peers s.txs s.roots s.token (CurveLP.External.withKeys d) [] () s.initial := by
    intro d
    have writable := IR.Auto.Batch.ProjectReplay.profileAccounting mixed
      (token := s.token) (c := CurveLP.External.withKeys d) present
    exact ⟨present, IR.Auto.Batch.ProjectReplay.initialized writable
      (CurveLP.Bootstrap.repr s.issuer ThreePool.Launch.lpName ThreePool.Launch.lpSymbol 18 d.live) clean0⟩
""" + participant_chain(launch=True) + """  refine ⟨active,mixed,journals,query,origins,closed,withoutSetup,?_⟩
  · have accepted := IR.Auto.Batch.JournalReplay.admits.sound trial
""" + forecast_chain(launch=True)


def trace_binding(history, requests=None, *, image=literal):
    # Keep the literal images in the statement. Execution must use these
    # exact bytes even when the caller supplied different peer image files.
    queries = lp_queries(history)
    model = "lpProbe" if queries else "lpModel"
    definition, claim, _, _ = history.render(
        0, ROLES, PROVIDERS, "DSL.ThreePool", "native_decide", targets="ThreePool.peerAddresses",
        slots="ThreePool.storage", replay=f"Batch.LeafReplay.firstDivergence [{model}, ServiceTrace.projectToken 1 trace0]")
    coins = image("init1", peer_image(ROOT / "backend/token.creation.hex"))
    lp = image("init2", peer_image(ROOT / "backend/curve_lp.creation.hex"))
    defs = ("open IR.Auto IR.Auto.Batch\ndef init0 := boot\ndef image0 := body\n"
            "def image1 := coinImage\ndef image2 := lpImage\n" + coins + lp + definition + "\n")
    addresses = history.workload.addresses
    rows = [f"⟨{addresses['lp']},lpImage,some lpTags⟩",
            *(f"⟨{addresses[key]},coinImage,none⟩" for key in ROLES[1:])]
    defs += """def lpName := "Curve.fi DAI/USDC/USDT".toUTF8.toList
def lpSymbol := "3Crv".toUTF8.toList
def lpModel := CurveLP.Replay.model 2 trace0 lpName lpSymbol 18 0
def lpTags := LeafReplay.tags lpModel
def roots : List ProjectReplay.Root := [""" + ", ".join(rows) + "]\n"
    creators = {t["role"]: int(t["from"], 16) for t in history.workload.trace if t["type"] == "CREATE"}
    books = [f"⟨{addresses[key]},{creators[key]}⟩" for key in ROLES[1:]]
    defs += "def books : List ProjectReplay.Book := [" + ", ".join(books) + "]\n"
    skip, visits = lp_suffix(history)
    defs += f"""def lpAddress : World.Address := {addresses["lp"]}
def lpCatalog := CurveLP.External.catalog
def lpVisits := ProjectReplay.sampledVisits trace0 {skip} lpAddress
"""
    bases = initializations(history)
    handoff = bases[0]["transaction"]
    confirmed = pool_handoff(history)
    witness = (f"JournalReplay.handoffConfirmed deployment lpAddress CurveLP.textSource.key "
               f"(JournalReplay.inputs (trace0.drop {handoff})) = true ∧\n  " if confirmed else "")
    workload = f"JournalReplay.inputs (trace0.drop {handoff})"
    if requests is not None:
        defs += ("def journalEnvelopes : List (Option ServiceReplay.Request) := [\n  " +
                 ",\n  ".join(requests[0]) + "]\n")
        workload = "journalEnvelopes.filterMap id"
        witness += "journalEnvelopes.all Option.isSome = true ∧\n  "
    priced = getattr(history, "priced", False)
    if priced:
        witness += ("deployment.any (fun a => ProjectReplay.creationPaid trace0Opening trace0Prices "
                    "trace0 a.entry) = true ∧\n  ")
    witnesses = int(confirmed) + int(requests is not None) + int(priced)
    defs += f"""def deployment := JournalReplay.deploy [(init0,image0),(init1,image1),(init2,image2)]
  trace0 roots
def journalKeys := JournalReplay.ledgerKeys [lpAddress] books
def journalInputs : List IR.Auto.ServiceReplay.Request := {workload}
def journalModels (ts : List ProjectReplay.Transaction) :=
  [CurveLP.Replay.withQueries (CurveLP.Replay.model 2 ts lpName lpSymbol 18 0),
   ServiceTrace.projectToken 1 ts]
def journalClient : ProjectReplay.Model DSL.ThreePool.Pool :=
  {{ctor := DSL.ThreePool.init, methods := DSL.ThreePool.methods, slots := ThreePool.storage}}
"""
    for i, base in enumerate(bases):
        defs += f"def issuer{i} : World.Address := {base['issuer']}\n"
        defs += f"def setup{i} := ((trace0.drop {handoff}).take {i}).map ProjectReplay.setup\n"
    defs += "def journalInitial := DSL.CurveLP.initial issuer0.val lpName lpSymbol 18 0\n"
    total = lp_frames(history, handoff)
    extra = ""
    if queries:
        defs += f"""def lpProbe := CurveLP.Replay.withQueries lpModel
def lpInputs := ProjectReplay.sampledVisits trace0 {handoff} lpAddress
def lpFrames := lpInputs.filter fun f => EVM.read 4 f.data != EVM.methodID "set_name(string,string)"
"""
        extra = f"""LeafReplay.tags lpProbe = lpTags ++ [EVM.methodID "set_name(string,string)"] ∧
    lpInputs.length = {total} ∧ """
    else:
        defs += f"def lpFrames := ProjectReplay.sampledVisits trace0 {handoff} lpAddress\n"
    defs += """def lpKeys := Leaf.Ledger.collect lpAddress lpFrames
def lpSelectors (c : Leaf.Catalog Unit) := c.entries.map fun h => EVM.methodID h.canonical
"""
    closed_claim = """JournalReplay.Participants.Closed boot body creationPlan DSL.ThreePool.init ThreePool.storage Bounds
    plan DSL.ThreePool.methods groups Ready [(init1,image1),(init2,image2)] trace0 roots
    lpAddress books CurveLP.External.withKeys journalInitial CurveLP.textSource
    (CurveLP.Accepts .set_name) (fun _ => CurveLP.External.rejection)"""
    statement = f"""  (init1 = Token.init ∧ init2 = CurveLP.init ∧ lpTags.length = 13 ∧ {claim}) ∧
  (lpVisits.length = {visits} ∧ lpCatalog.covers lpAddress lpVisits = true ∧
    lpCatalog.entries.map (·.name) = {json.dumps(LP_METHODS)}) ∧
  (∃ h : Leaf.Ledger.separated lpKeys = true,
    {extra}lpFrames.length = {total - queries} ∧
    (CurveLP.External.withKeys ⟨lpKeys, h⟩).covers lpAddress lpFrames = true ∧
    lpTags.eraseDups.length = 13 ∧
    (lpSelectors (CurveLP.External.withKeys ⟨lpKeys, h⟩)).mergeSort = lpTags.mergeSort) ∧
  ProjectReplay.FromActivation boot body creationPlan DSL.ThreePool.init ThreePool.storage Bounds
    plan DSL.ThreePool.methods groups Ready ThreePool.peerAddresses [lpImage,coinImage,coinImage,coinImage]
    (Timed.Calls.AssetsAccounted CurveLP.External.profile) [(init1,image1),(init2,image2)] trace0 ∧
  ProjectReplay.MixedFromActivation boot body creationPlan DSL.ThreePool.init ThreePool.storage Bounds
    plan DSL.ThreePool.methods groups Ready ThreePool.peerAddresses [lpImage,coinImage,coinImage,coinImage]
    ThreePool.effects [(init1,image1),(init2,image2)] trace0 roots ∧
  ProjectReplay.NetworkFromActivation boot body creationPlan DSL.ThreePool.init ThreePool.storage Bounds
    plan DSL.ThreePool.methods groups Ready [(init1,image1),(init2,image2)] trace0 roots ∧
  ProjectReplay.QueriesFromActivation boot body creationPlan DSL.ThreePool.init ThreePool.storage Bounds
    plan DSL.ThreePool.methods groups Ready [(init1,image1),(init2,image2)] trace0 roots lpAddress lpImage
    ThreePool.authorized ∧
  JournalReplay.Linked boot body creationPlan DSL.ThreePool.init ThreePool.storage Bounds
    plan DSL.ThreePool.methods groups Ready [(init1,image1),(init2,image2)] trace0 roots [lpAddress] books ∧
  JournalReplay.Explained boot body creationPlan DSL.ThreePool.init ThreePool.storage Bounds
    plan DSL.ThreePool.methods groups Ready [(init1,image1),(init2,image2)] trace0 roots [lpAddress] books ∧
  JournalReplay.LocalHistory boot body creationPlan DSL.ThreePool.init ThreePool.storage Bounds
    plan DSL.ThreePool.methods groups Ready [(init1,image1),(init2,image2)] trace0 roots
    lpAddress books CurveLP.External.withKeys journalInitial (CurveLP.Accepts .set_name)
    (fun _ => CurveLP.External.rejection) ∧
  JournalReplay.Explained boot body creationPlan DSL.ThreePool.init ThreePool.storage Bounds
    plan DSL.ThreePool.methods groups Ready [(init1,image1),(init2,image2)] trace0 roots [lpAddress] books
    JournalReplay.complete ∧
  JournalReplay.Diagnosed deployment lpAddress (CurveLP.Accepts .set_name) CurveLP.textSource.key ∧
  JournalReplay.PrefixHistory deployment lpAddress CurveLP.External.withKeys journalInitial
    CurveLP.textSource (CurveLP.Accepts .set_name) (fun _ => CurveLP.External.rejection) ∧
  JournalReplay.JointHistory boot body creationPlan DSL.ThreePool.init ThreePool.storage Bounds
    plan DSL.ThreePool.methods groups Ready [(init1,image1),(init2,image2)] trace0 roots
    lpAddress books CurveLP.External.withKeys journalInitial CurveLP.textSource
    (CurveLP.Accepts .set_name) (fun _ => CurveLP.External.rejection) ∧
  {closed_claim} ∧
  {closed_claim}
    (.decoded (Dynamic.fields DSL.CurveLP.rename.params) (CurveLP.price .set_name + 214)) ∧
  JournalReplay.ParticipantFrames deployment lpAddress ThreePool.roles
    [lpImage, coinImage, coinImage, coinImage] ∧
  JournalReplay.StableRole deployment lpAddress CurveLP.textSource.key ∧
  JournalReplay.AfterSetup boot body creationPlan DSL.ThreePool.init ThreePool.storage Bounds
    plan DSL.ThreePool.methods groups Ready [(init1,image1),(init2,image2)] trace0 roots
    lpAddress books CurveLP.External.withKeys journalInitial CurveLP.textSource
    (CurveLP.Accepts .set_name) (fun _ => CurveLP.External.rejection) ∧
  {witness}deployment.any (fun a => JournalReplay.complete a journalInputs) = true ∧
  JournalReplay.Balanced deployment journalInputs ∧
  JournalReplay.Eligible deployment journalKeys journalInputs ∧
  JournalReplay.SelectedNetwork boot body creationPlan DSL.ThreePool.init ThreePool.storage Bounds
    plan DSL.ThreePool.methods groups Ready [(init1,image1),(init2,image2)] trace0 roots
    lpAddress books CurveLP.External.withKeys journalInitial CurveLP.textSource
    (CurveLP.Accepts .set_name) (fun _ => CurveLP.External.rejection) journalInputs ∧
  (JournalReplay.Participants.Certified boot body creationPlan DSL.ThreePool.init ThreePool.storage Bounds
    plan DSL.ThreePool.methods groups Ready [(init1,image1),(init2,image2)] trace0 roots
    lpAddress books CurveLP.External.withKeys journalInitial CurveLP.textSource
    (CurveLP.Accepts .set_name) (fun _ => CurveLP.External.rejection) journalInputs ∧
{READ_CLAIM}) ∧
  JournalReplay.Catalogued deployment lpAddress books CurveLP.External.withKeys journalInitial ∧
  JournalReplay.Partitioned deployment journalInputs lpAddress CurveLP.External.withKeys journalInitial
    DSL.CurveLP.program (EVM.methodID "set_name(string,string)") {journal_queries(history, requests)} ∧
  JournalReplay.Writable deployment lpAddress books CurveLP.External.withKeys journalInitial
    CurveLP.textSource (CurveLP.Accepts .set_name) ∧
  JournalReplay.QueryWriterHistory deployment plan DSL.ThreePool.methods groups ThreePool.storage Ready Bounds
    lpAddress lpImage books CurveLP.External.withKeys journalInitial
    CurveLP.textSource (CurveLP.Accepts .set_name) DSL.ThreePool.Pool.owner ∧
  JournalReplay.SelectedWriter deployment journalInputs lpAddress CurveLP.External.withKeys journalInitial
    CurveLP.textSource (CurveLP.Accepts .set_name) ∧
  JournalReplay.divergence journalClient journalModels deployment journalInputs = none ∧
  JournalReplay.Dialogues journalClient journalModels deployment journalInputs lpAddress
    (EVM.methodID "set_name(string,string)") (EVM.methodID "owner()") {journal_queries(history, requests)} ∧
  ProjectReplay.BooksFromActivation boot body [(init1,image1),(init2,image2)] trace0 books ∧
  ProjectReplay.TokenAccounting boot body [(init1,image1),(init2,image2)] trace0 roots books ∧
  ProjectReplay.ProfileAccounting boot body [(init1,image1),(init2,image2)] trace0 roots lpAddress CurveLP.External.core ∧
  ProjectReplay.ProfileAccounting boot body [(init1,image1),(init2,image2)] trace0 roots lpAddress lpCatalog ∧
"""

    def starts(catalog):
        return " ∧\n  ".join(
            f"ProjectReplay.Initialized boot body [(init1,image1),(init2,image2)] trace0 roots lpAddress {catalog}\n"
            f"    setup{i} () (DSL.CurveLP.initial issuer{i}.val lpName lpSymbol 18 0)"
            for i in range(len(bases)))

    statement += f"""  {starts("lpCatalog")} ∧
  (∀ d : Leaf.Ledger.Domain,
  let writable := CurveLP.External.withKeys d
  writable.entries.map (·.name) = {json.dumps(LP_WRITABLE)} ∧
  ProjectReplay.ProfileAccounting boot body [(init1,image1),(init2,image2)] trace0 roots lpAddress writable ∧
  {starts("writable")}) ∧
"""
    proof = """  have network : IR.Auto.FrameProof.Remote.networkChecks ThreePool.code ThreePool.roles
      [CurveLP.code,Token.code,Token.code,Token.code] = true := by native_decide
  have linked := ThreePool.link network
  obtain ⟨_,_,routes,_,_,_,_,bound,assets,_,_,_,total,_⟩ := linked
  have active := IR.Auto.Batch.ProjectReplay.fromActivation total assets
    (peers := [(init1,image1),(init2,image2)]) (txs := trace0) (by native_decide)
  have access : IR.Auto.Batch.ProjectReplay.access ThreePool.init ThreePool.code
    [(init1,image1),(init2,image2)] trace0 roots = true := by native_decide
  have checked : IR.Auto.Batch.ProjectReplay.validated
      [(ThreePool.init,ThreePool.code),(init1,image1),(init2,image2)] trace0 = true := by native_decide
  have journals := IR.Auto.Batch.ProjectReplay.networkFromActivation
    (IR.Auto.Batch.Timed.FixedNetwork.deployments ThreePool.certified) active checked access
  have seedsOK : IR.Auto.Batch.ProjectReplay.seeds
      [(ThreePool.init,ThreePool.code),(init1,image1),(init2,image2)] trace0 books = true := by native_decide
  have origins : IR.Auto.Batch.ProjectReplay.BooksFromActivation ThreePool.init ThreePool.code
      [(init1,image1),(init2,image2)] trace0 books :=
    IR.Auto.Batch.ProjectReplay.booksFromActivation seedsOK
  have mixed := IR.Auto.Batch.ProjectReplay.mixedFromActivation
      (roots := roots) ThreePool.certified ThreePool.fixedPeers routes
      (IR.Auto.FrameProof.Remote.networkPeers.sound ((Bool.and_eq_true _ _).mp network).2).1
      bound active access
  have present : IR.Auto.Batch.ProjectReplay.installed ThreePool.init ThreePool.code
    [(init1,image1),(init2,image2)] trace0 lpAddress lpCatalog = true := by native_decide
  have role := IR.Auto.Batch.ProjectReplay.profileAccounting mixed
    (token := lpAddress) (c := lpCatalog) present
"""
    for i in range(len(bases)):
        proof += f"""  have clean{i} : (IR.Auto.Batch.ProjectReplay.permitted roots setup{i} &&
      IR.Auto.Batch.ProjectReplay.Shield.check CurveLP.Bootstrap.protectedKeys lpAddress
        (CurveLP.Bootstrap.metadata issuer{i} lpName lpSymbol 18) ThreePool.init ThreePool.code
        [(init1,image1),(init2,image2)] trace0 setup{i}) = true := by native_decide
"""
    proof += """  have selectedJournal : IR.Auto.Batch.JournalReplay.CheckedJournal journalClient journalModels
      deployment journalInputs (IR.Auto.Batch.JournalReplay.Participants.tested lpAddress books)
      lpAddress CurveLP.External.withKeys DSL.CurveLP.program
      (CurveLP.Accepts .set_name) (EVM.methodID "set_name(string,string)") (EVM.methodID "owner()") """ + str(journal_queries(history, requests)) + """ :=
    IR.Auto.Batch.JournalReplay.checkJournal.sound (by native_decide)
  have admissible := IR.Auto.Batch.JournalReplay.Participants.ledger selectedJournal.eligible
  have startLP : ∀ d, IR.Auto.Batch.ProjectReplay.installed ThreePool.init ThreePool.code
      [(init1,image1),(init2,image2)] trace0 lpAddress (CurveLP.External.withKeys d) = true ∧
      IR.Auto.Batch.ProjectReplay.Initialized ThreePool.init ThreePool.code
        [(init1,image1),(init2,image2)] trace0 roots lpAddress (CurveLP.External.withKeys d) [] () journalInitial := by
    intro d
    have writable := IR.Auto.Batch.ProjectReplay.profileAccounting mixed
      (token := lpAddress) (c := CurveLP.External.withKeys d) present
    exact ⟨present, IR.Auto.Batch.ProjectReplay.initialized writable
      (CurveLP.Bootstrap.repr issuer0 lpName lpSymbol 18 d.live) clean0⟩
  have catalog : IR.Auto.Batch.JournalReplay.Catalogued deployment lpAddress books
      CurveLP.External.withKeys journalInitial := by
    unfold deployment init0 image0
    rw [bootBytes,bodyBytes]
    exact IR.Auto.Batch.JournalReplay.catalogued startLP
  have combined : IR.Auto.Batch.JournalReplay.Writable deployment lpAddress books
      CurveLP.External.withKeys journalInitial CurveLP.textSource (CurveLP.Accepts .set_name) := by
    unfold deployment init0 image0
    rw [bootBytes,bodyBytes]
    have cert := CurveLP.installedText
    unfold CurveLP.InstalledText at cert
    exact IR.Auto.Batch.JournalReplay.writable IR.Auto.Batch.Leaf.Ledger.Domain.live
      (fun _ => rfl) (fun _ _ _ => Iff.rfl) (fun _ => cert.success) startLP
  have installed := admissible.installed
  unfold deployment init0 image0 at installed
  rw [bootBytes,bodyBytes] at installed
  have direct := IR.Auto.Batch.JournalReplay.automatic (providers := [lpAddress]) (books := books)
    mixed installed
""" + participant_chain(launch=False) + """  refine ⟨ThreePool.link network, ThreePool.Launch.supports
    ⟨rfl,rfl,by native_decide,by native_decide⟩ deriveLaunch, by native_decide, ?_, ?_, ?_, active, mixed, journals, query, ?_, direct.explain journals origins,
    localProof, probe.1, ?_, ?_, joint, closed, withoutSetup, participants, ?_,
    IR.Auto.Batch.JournalReplay.afterSetup joint stable,
    """ + ("?_, " * witnesses) + """selectedJournal.probed, selectedJournal.balanced, admissible, ?_, ?_, catalog,
    catalog.partitioned admissible selectedJournal.localABI, combined, ?_,
    combined.selected admissible selectedJournal.written, selectedJournal.audited,
    selectedJournal.queries, origins, ?_, ?_, role, """ + "?_, " * len(bases) + """?_, ?_⟩
  · native_decide
  · native_decide
  · refine ⟨by native_decide, ?_⟩
    native_decide
  · exact IR.Auto.Batch.JournalReplay.linked journals origins
  · unfold deployment init0 image0
    rw [bootBytes,bodyBytes]
    exact probe.2
  · unfold deployment init0 image0
    rw [bootBytes,bodyBytes]
    exact certifiedPrefix
  · unfold deployment init0 image0
    rw [bootBytes,bodyBytes]
    exact stable
""" + ("  · native_decide\n" * witnesses) + """  · have completed := selectedJournal.probed
    unfold deployment init0 image0 at completed admissible
    rw [bootBytes,bodyBytes] at completed admissible
    exact IR.Auto.Batch.JournalReplay.selectedNetwork joint completed admissible
  · have completed := selectedJournal.probed
    have accepted := selectedJournal.eligible
    unfold deployment init0 image0 at completed accepted
    rw [bootBytes,bodyBytes] at completed accepted
""" + forecast_chain(launch=False) + """  · unfold deployment init0 image0 at combined ⊢
    rw [bootBytes,bodyBytes] at combined ⊢
    exact IR.Auto.Batch.JournalReplay.queryWriterHistory (field := DSL.ThreePool.Pool.owner) query combined
  · exact IR.Auto.Batch.ProjectReplay.tokenAccounting mixed (by native_decide)
  · exact IR.Auto.Batch.ProjectReplay.profileAccounting mixed present
"""

    def initialized(role, scope, indent):
        return "".join(
            f"{indent}· exact IR.Auto.Batch.ProjectReplay.initialized {role}\n"
            f"{indent}    (CurveLP.Bootstrap.repr issuer{i} lpName lpSymbol 18 {scope}) clean{i}\n"
            for i in range(len(bases)))

    proof += initialized("role", "CurveLP.External.allPairs", "  ")
    proof += """  · intro d
    have writable := IR.Auto.Batch.ProjectReplay.profileAccounting mixed
      (token := lpAddress) (c := CurveLP.External.withKeys d) present
    refine ⟨rfl, writable, """ + ", ".join(["?_"] * len(bases)) + """⟩
"""
    proof += initialized("writable", "d.live", "    ")
    from fixed_project_replay import CreationReplay
    if isinstance(history, CreationReplay):
        prices = ", ".join("none" if p is None else f"some {p}" for p in history.prices)
        opening = ", ".join(f"({a}, {v})" for a, v in history.balances.items())
    else:
        prices, opening = ", ".join(["none"] * len(addresses)), ""
    defs += f"def launchInputs := ThreePool.Launch.witness trace0 [{opening}] [{prices}]\n"
    statement = """  ThreePool.Launch.Supports boot body init1 init2 ∧
  ThreePool.Launch.check launchInputs = true ∧
""" + statement
    materialize = "import Hence.ThreePool.Launch\n"
    report = "import Hence.IR.Auto.Batch.JournalReport\n"
    return (materialize + report + "import Hence.CurveLP.Replay\nimport Hence.CurveLP.Text\n"
            "import Hence.IR.Auto.Batch.ServiceLeaves\n"
            "import Hence.IR.Auto.Batch.JournalWhole\n"
            "import Hence.CurveLP.Wire\nimport Hence.CurveLP.Arguments\n"
            "import Hence.IR.Auto.Batch.JournalCheck\n"
            "import Hence.IR.Auto.Batch.JournalClosed\n"
            "import Hence.ThreePool.AddressArguments\n"
            "import Hence.ThreePool.ShareReads\n"
            "import Hence.ThreePool.LocalFrames\n"
            "import Hence.ThreePool.MoveBudgets\n"
            "import Hence.ThreePool.ReadBudgets\n"
            "import Hence.ThreePool.ReadSuccess\n"
            "import Hence.ThreePool.Settlement\n"
            "import Hence.CurveLP.Bootstrap\nimport Hence.CurveLP.Catalog\n", defs, statement, proof)


def profile(peers, history, requests):
    from fixed_project_replay import CreationReplay
    if isinstance(history, CreationReplay):
        return "three-create"
    if history is None:
        return "three-linked" if peers is not None else "three"
    return "three-history" + ("-requests" if requests is not None else "")


def request(files, *, peers=None, native_images=False, history=None, requests=None, cover=False):
    if requests is not None and history is None:
        raise ValueError("--requests requires --replay")
    if history is not None and peers is None:
        raise ValueError("--replay requires --link-peers")
    if native_images and peers is None:
        raise ValueError("--native-images requires --link-peers")
    compare = "native_decide" if native_images else "decide +kernel"
    init, runtime = images(files)
    # Pack only for native journal replay. Kernel reduction of large Nats is
    # expensive, and existing standalone deliveries retain their exact source.
    image = verify.native_image if native_images and history is not None else literal
    body = image("body", runtime)
    # Share exactly equal bytes, including in the statement. An independent
    # or altered deployment still goes to Lean in full for comparison.
    if native_images and runtime and len(init) - len(runtime) <= 512 and init.endswith(runtime):
        prefix = list(init[:-len(runtime)])
        literals = body + f"\ndef boot : EVM.Bytes := {prefix} ++ body\n"
    else:
        literals = image("boot", init) + "\n" + body
    defs = ""
    claim = "  IR.FixedEntry.TailIndependent body DSL.ThreePool.abi.methods ∧\n"
    if peers is None:
        imports = "import Hence.ThreePool.KernelTail\n"
        proof = "  refine ⟨ThreePool.kernelTail, ?_⟩\n"
    else:
        lp, coin = peers
        imports = "import Hence.ThreePool.Linked\nimport Hence.ThreePool.StaticTail\n"
        imports += "import Hence.IR.Auto.Batch.MoveBudgets\nimport Hence.IR.Auto.Batch.ReadBudgets\n"
        defs = image("lpImage", lp) + image("coinImage", coin)
        claim += """  IR.Auto.Batch.Timed.Calls.MoveForecast.Supported body Ready storage DSL.ThreePool.methods groups ∧
  IR.Auto.Batch.Timed.Calls.ReadForecast.Supported body Ready storage DSL.ThreePool.methods groups ∧
"""
        claim += "  ThreePool.Linked boot body lpImage coinImage ∧\n"
        proof = f"""  have lpBytes : lpImage = CurveLP.code := by {compare}
  have coinBytes : coinImage = Token.code := by {compare}
  rw [lpBytes,coinBytes]
  refine ⟨ThreePool.staticTail (by native_decide), ?_⟩
  refine ⟨IR.Auto.Batch.Timed.Calls.MoveForecast.supported ThreePool.complete ThreePool.Ready.supplied
    ThreePool.Ready.closed ThreePool.installed.screened, ?_⟩
  refine ⟨IR.Auto.Batch.Timed.Calls.ReadForecast.supported ThreePool.complete ThreePool.Ready.supplied
    ThreePool.Ready.closed ThreePool.installed.screened, ?_⟩
"""
        if history is None:
            proof += "  refine ⟨ThreePool.link (by native_decide), ?_⟩\n"
    if history is not None:
        mod, extra, prop, step = trace_binding(history, requests, image=image)
        imports += mod
        defs += extra
        claim += prop
        proof += step
    mod, source, constraint, binding = rate_binding(files[RATE], files[PUBLIC])
    imports += mod
    defs += source
    claim += constraint
    proof += binding

    cover_proof = ""
    if cover:
        if history is None:
            raise ValueError("coverage requires an execution journal")
        imports += coverage.IMPORT + "import Hence.IR.Auto.Batch.JournalInputAudit\n"
        defs += coverage.THREE
        claim = coverage.CLAIM + """  JournalReplay.Participants.InputAudit deployment lpAddress books
    CurveLP.textSource.key (CurveLP.Accepts .set_name) (Dynamic.fields DSL.CurveLP.rename.params)
    (CurveLP.price .set_name + 214) journalInputs ∧
""" + claim
        cover_proof = coverage.PROVE + (
            "  refine And.intro (IR.Auto.Batch.JournalReplay.Participants.inputAudit (by native_decide)) ?_\n")

    expected = f"""import {MODULE}
import Hence.ThreePool.Solvers
import Hence.IR.Auto.Batch.FixedNetwork
import Hence.DSL.Fixed.Json
{imports}namespace Hence.Request
open ThreePool IR.Auto.Batch.Timed
set_option maxRecDepth 64000
set_option maxHeartbeats 80000000

{literals}
{formula_sources(files)}{defs}def Required : Prop :=
{claim}  Certified boot body creationPlan DSL.ThreePool.init storage Bounds
    plan DSL.ThreePool.Events.all DSL.ThreePool.methods groups Ready ∧
  Lifetime boot body creationPlan DSL.ThreePool.init storage Bounds plan DSL.ThreePool.methods groups Ready ∧
  FixedNetwork.Deployments boot body creationPlan DSL.ThreePool.init storage Bounds
    plan DSL.ThreePool.methods groups Ready ∧
  TotalWithRegistry boot body creationPlan DSL.ThreePool.init storage Bounds
    plan DSL.ThreePool.methods groups Ready ThreePool.peerAddresses ∧
  TotalWithChecks (IR.Auto.FrameProof.Remote.InterfacesOn ThreePool.peerMethods)
    boot body creationPlan DSL.ThreePool.init storage Bounds
    plan DSL.ThreePool.methods groups Ready ThreePool.peerAddresses ∧
  DSL.ThreePool.abi.valid = true ∧
  ∃ (pc start out reject : Nat) (inv res : IR.Checked.Loop.Update),
    inv.source = invSource ∧ res.source = reserveSource ∧
    ThreePool.Math.Auto.Certified body pc start out reject inv res

def exportABI : IO Unit := do
  match DSL.ThreePool.interfaceFor rateSource with
  | .ok declared => IO.println ("ABI " ++ declared.json.compress)
  | .error reason => throw (IO.userError reason)
#eval exportABI
end Hence.Request
"""
    # Keep the decoder abstract during theorem application. Unification
    # otherwise unfolds the installed image and every bounded ABI slice.
    reader_guard = "attribute [local irreducible] IR.Auto.Dynamic.Installed\n" if history is not None else ""
    binding = f"""import Expected
namespace Hence.Request
set_option maxRecDepth 64000
set_option maxHeartbeats 80000000
{journal_budget.DIAGNOSIS if cover else ""}{reader_guard}{launch_proof() if history is not None else ""}{coverage.REPORT if cover else ""}theorem delivered : Required := by
  have bootBytes : boot = ThreePool.init := by {compare}
  have bodyBytes : body = ThreePool.code := by {compare}
  unfold Required
{cover_proof}  rw [bootBytes,bodyBytes]
{proof}  have invEq := ThreePool.Math.Auto.reuse ThreePool.invUpdate (raw := invSource) (by decide +kernel)
  have outEq := ThreePool.Math.Auto.reuse ThreePool.outUpdate (raw := reserveSource) (by decide +kernel)
  have d := ThreePool.checkInv
  have y := ThreePool.checkOut
  rw [← invEq] at d
  rw [← outEq] at y
  exact ⟨ThreePool.certified, ThreePool.lifetime, IR.Auto.Batch.Timed.FixedNetwork.deployments ThreePool.certified, ThreePool.totalWithPeers,
    ThreePool.totalWithInterfaces, DSL.ThreePool.valid, _, _, _, _,
    _, _, rfl, rfl, ThreePool.Math.Auto.certify d y⟩
#print axioms delivered
end Hence.Request
"""
    if history is not None:
        binding += """namespace Hence.Request
#eval show IO Unit from do
"""
        if getattr(history, "priced", False):
            binding += """  if let .error i := trace0Paid then
    IO.println ("HENCE_DEPLOY_FUNDS " ++ toString i)
    return ()
"""
        if requests is not None:
            binding += """  if let some i := journalEnvelopes.findIdx? Option.isNone then
    IO.println ("HENCE_INVALID_ENVELOPE " ++ toString i)
    return ()
"""
        binding += """  let some a := deployment | return ()
  if !IR.Auto.Batch.JournalReplay.direct a journalInputs then
    IO.println "HENCE_PROBE envelope"
    return ()
  let some (samples,last) := IR.Auto.Batch.JournalReplay.play a.entry journalInputs | do
    let (qs,k) := IR.Auto.Batch.JournalReplay.inspect a.entry journalInputs
    if let some i := journalInputs[qs.length]? then
      if ¬ i.payable k then
        IO.println ("HENCE_FUNDS " ++ toString qs.length)
        return ()
    if let some (idx,owner,selector,issuer) := IR.Auto.Batch.JournalReplay.obstruction a journalInputs
        lpAddress CurveLP.textSource.key then
      IO.println ("HENCE_PROBE " ++ toString [idx,owner.val,selector,issuer])
    return ()
""" + READ_REPORT + """  let accounts := (trace0.head?.map (·.initialFunds) |>.getD [])
  let afterDeployment := accounts.map fun b => a.entry.ledger.balance b.1
  IO.println ("HENCE_ACTIVATED " ++ (Lean.toJson afterDeployment).compress)
  let finalBalances := accounts.map fun b => last.ledger.balance b.1
  IO.println ("HENCE_BALANCES " ++ (Lean.toJson finalBalances).compress)
  let writer := EVM.methodID "set_name(string,string)"
  let visits := samples.map IR.Auto.Batch.JournalReplay.Sample.record
  let who := IR.Auto.Batch.JournalReplay.Participants.infer lpAddress books visits
  let pairs := IR.Auto.Batch.Leaf.Ledger.collect lpAddress (IR.Auto.Batch.JournalReplay.visits visits)
  IO.println ("HENCE_ACCOUNTS " ++ toString (pairs.length :: who))
  let domain := IR.Auto.Batch.JournalReplay.Participants.derive lpAddress books journalInputs
  let accepts := IR.Auto.Batch.JournalReplay.Participants.admit a domain lpAddress books
    CurveLP.textSource.key (CurveLP.Accepts .set_name) journalInputs
  let fields := IR.Auto.Dynamic.fields DSL.CurveLP.rename.params
  let price := CurveLP.price .set_name + 214
  let eligible := IR.Auto.Batch.JournalReplay.Participants.admitDecoded fields price
    a domain lpAddress books (CurveLP.Accepts .set_name) journalInputs
  IO.println ("HENCE_READER " ++ (Lean.toJson (price :: fields.map (·.capacity))).compress)
  let ready := IR.Auto.Batch.JournalReplay.Participants.ready domain books
  IO.println ("HENCE_ROOTS " ++ (Lean.toJson ([ready && accepts, ready && eligible], domain)).compress)
""" + (journal_budget.REPORT if cover else "") + """  let inScope := IR.Auto.Batch.JournalReplay.setupScope (some a) lpAddress CurveLP.textSource.key journalInputs
  IO.println ("HENCE_SETUP_SCOPE " ++ toString inScope)
  let counts := IR.Auto.Batch.JournalReplay.labels a samples lpAddress
    CurveLP.External.withKeys DSL.CurveLP.program writer
  IO.println ("HENCE_PARTITION " ++ toString (counts.getD []))
  if let .error reason := IR.Auto.Batch.JournalReplay.collect journalClient journalModels a samples
      lpAddress writer (EVM.methodID "owner()") then
    IO.println ("HENCE_JOURNAL_ERROR " ++ reason)
"""
        if requests is not None:
            binding += """  IO.println ("HENCE_JOURNAL " ++ (IR.Auto.Batch.JournalReplay.reportSamples a samples).compress)
"""
        binding += "end Hence.Request\n"
    return expected, binding


def selected_sources(source):
    """Freeze DSL input. Only the installation supplies executable Lean modules."""
    files = read(APPROVED, SOURCES)
    for name in SOURCES:
        path = source / name
        if name == PUBLIC:
            files[name] = bounded(path, 100000)
        elif (path.exists() or path.is_symlink()) and bounded(path, 100000) != files[name]:
            raise ValueError(f"Selected DSL differs from the local certified modules in {name}")
    rate = source / RATE
    files[RATE] = bounded(rate if rate.exists() or rate.is_symlink() else APPROVED / RATE, 4096)
    local = any((source / k).exists() or (source / k).is_symlink() for k in RECURRENCES)
    folder = source if local else FORMULAS
    return files | {k: bounded(folder / k, 4096) for k in RECURRENCES}


def approved(source):
    """The inner verifier must be compiled for exactly this public module."""
    files = selected_sources(source)
    if files[PUBLIC] != bounded(APPROVED / PUBLIC, 100000):
        raise ValueError("Selected DSL differs from the local certified modules")
    return files


def public_edit(files):
    public = files.get(PUBLIC)
    if public is not None and public != bounded(APPROVED / PUBLIC, 100000):
        return public


def load(source, folder, *, extra=()):
    selected = approved(source)
    expected = FILES.union(extra)
    if folder.is_symlink() or {p.name for p in folder.iterdir()} != expected:
        raise ValueError("Unexpected package contents")
    files = read(folder, expected)
    if any(files[k] != data for k, data in selected.items()):
        raise ValueError("Packaged DSL differs from the selected source")
    return files


def peer_image(path):
    from verify_market import bounded
    return decode_peer(bounded(path, 2 * 24576 + 3), path)


def decode_peer(data, path):
    data = data.removeprefix(b"0x").removesuffix(b"\n")
    if not data or len(data) > 2 * 24576 or len(data) % 2 or any(x not in b"0123456789abcdef" for x in data):
        raise ValueError(f"Malformed peer image {path}")
    return bytes.fromhex(data.decode("ascii"))


def certify(files, *, peers=None, out=None, native_images=False, history=None, requests=None):
    abi, _ = replay(files, peers=peers, out=out, native_images=native_images, publish=True,
                    history=history, requests=requests)
    return abi


def replay(files, *, peers=None, out=None, native_images=False, publish=False, history=None, requests=None, cover=False):
    if {k: files[k] for k in SOURCES} != read(APPROVED, SOURCES):
        raise ValueError("Packaged DSL differs from the local certified modules")
    package = {"Certificate.lean": "import Expected\n"}
    expected, binding = request(files, peers=peers, native_images=native_images, history=history,
                                requests=requests, cover=cover)
    if cover:
        lake_build.build(coverage.MODULE, "Hence.IR.Auto.Batch.JournalInputAudit")
    audit = None
    if peers is not None:
        import auto_trust
        auto_trust.check_output(out, "native")
        checked, audit = auto_trust.instrument(binding, "native", ("Request",))
    else:
        checked = binding
    def computed(report):
        if cover:
            history.coverage = coverage.report(report)
        scoped, = (x for x in report.splitlines() if x.startswith("HENCE_SETUP_SCOPE "))
        if scoped not in {"HENCE_SETUP_SCOPE true", "HENCE_SETUP_SCOPE false"}:
            raise ValueError("invalid setup scope result")
        history.setup_scope = scoped == "HENCE_SETUP_SCOPE true"
        line, = (x for x in report.splitlines() if x.startswith("HENCE_ACCOUNTS "))
        entries = json.loads(line.removeprefix("HENCE_ACCOUNTS "))
        if (not isinstance(entries, list) or len(entries) < 2
                or any(type(x) is not int or x < 0 or x >= 2**160 for x in entries)
                or entries[0] > (len(entries) - 1)**2 or len(set(entries[1:])) != len(entries)-1):
            raise ValueError("invalid journal address book")
        history.lp_pairs, history.participants = entries[0], entries[1:]
        roots, = (json.loads(x.removeprefix("HENCE_ROOTS ")) for x in report.splitlines()
                  if x.startswith("HENCE_ROOTS "))
        if (not isinstance(roots, list) or len(roots) != 2 or not isinstance(roots[0], list)
                or len(roots[0]) != 2 or any(type(ok) is not bool for ok in roots[0])
                or not isinstance(roots[1], list) or any(type(x) is not int or not 0 <= x < 2**160 for x in roots[1])
                or len(set(roots[1])) != len(roots[1])):
            raise ValueError("invalid input participant book")
        (history.input_admitted, history.ordinary_admitted), history.input_participants = roots
        if cover:
            if not (history.input_admitted or history.ordinary_admitted):
                journal_budget.diagnose(report)
                raise ValueError("journal has no certified input admission policy")
            history.coverage["inputAudit"] = dict(
                theorem="JournalReplay.Participants.InputAudit", source="journalInputs",
                participants="JournalReplay.Participants.derive", check="JournalReplay.Participants.inputCheck",
                policy="decoded" if history.ordinary_admitted else "handoff")
        reader, = (json.loads(x.removeprefix("HENCE_READER ")) for x in report.splitlines()
                   if x.startswith("HENCE_READER "))
        if reader != [290, 64, 32]:
            raise ValueError("unexpected LP reader price or text bounds")
        history.read_prices = frame_prices(report, "HENCE_READ_PRICES ")
        history.lp_prices = frame_prices(report, "HENCE_LP_PRICES ")
        history.local_prices = frame_prices(report, "HENCE_LOCAL_PRICES ", mode="write")
        history.move_prices = frame_prices(report, "HENCE_MOVE_PRICES ", mode=None)
        part, = (x for x in report.splitlines() if x.startswith("HENCE_PARTITION "))
        counts = json.loads(part.removeprefix("HENCE_PARTITION "))
        if (not isinstance(counts, list) or len(counts) != 9 or
                any(type(n) is not int or n < 0 for n in counts) or counts[0] != journal_queries(history, requests)
                or sum(counts[2:5]) + counts[7] > counts[0] or sum(counts[2:6]) > counts[0]
                or counts[6] > counts[5] or counts[8] > counts[7]):
            raise ValueError("invalid LP request partition")
        (history.malformed, history.no_code, history.before_query,
         history.exhausted_before_query, history.exhausted_after_query, history.exhausted_in_query,
         history.denied_peer, history.denied_self) = counts[1:]
        if requests is None:
            return
        line, = (x for x in report.splitlines() if x.startswith("HENCE_JOURNAL "))
        data = json.loads(line.removeprefix("HENCE_JOURNAL "), object_pairs_hook=verify.unique)
        if (not isinstance(data, dict) or not isinstance(data.get("calls"), list)
                or not isinstance(data.get("receipts"), list)
                or len(data["calls"]) != len(requests[0]) or len(data["receipts"]) != len(requests[0])):
            raise ValueError("missing request execution report")
        for index, (call, receipt) in enumerate(zip(data["calls"], data["receipts"], strict=True)):
            if (not isinstance(call, dict) or not isinstance(receipt, dict) or
                    any(not isinstance(receipt.get(k), list) or len(receipt[k]) != call.get(k)
                        for k in ("logs", "children"))):
                raise ValueError(f"inconsistent request receipt {index}")
        balances = getattr(history, "balances", {})
        if balances:
            def ledger(prefix):
                line, = (x for x in report.splitlines() if x.startswith(prefix))
                values = json.loads(line.removeprefix(prefix))
                if (not isinstance(values, list) or len(values) != len(balances) or
                        any(type(v) is not int or not 0 <= v < 2**256 for v in values)):
                    raise ValueError("missing ETH balances")
                return dict(zip(balances, values, strict=True))
            data["funding"] = dict(initial=balances, afterDeployment=ledger("HENCE_ACTIVATED "),
                                   final=ledger("HENCE_BALANCES "), unit="wei",
                                   fees="priced deployments and requests" if getattr(history, "priced", False)
                                   else "priced requests after activation only")
        history.execution = data

    with TemporaryDirectory(dir=verify.WORK) as tmp, coverage.diagnostics(cover):
        try:
            abi = verify.replay(package, Path(tmp), expected, checked, trust_audit=audit,
                                independent_request=True, inventory=profile(peers, history, requests) + ("-cover" if cover else ""),
                                diagnostics=computed if history is not None else None).encode()
        except SystemExit as failure:
            # Only improve rejection diagnostics. The certificate must still elaborate in full.
            for prefix, reason in (("HENCE_DEPLOY_FUNDS ", "Unpayable deployment"),
                                   ("HENCE_INVALID_ENVELOPE ", "Invalid request envelope")):
                indices = [line.removeprefix(prefix) for line in str(failure).splitlines() if line.startswith(prefix)]
                if history is not None and len(indices) == 1 and indices[0].isdigit():
                    raise ValueError(f"{reason} index {indices[0]} (zero-based)") from None
            unpaid = [line.removeprefix("HENCE_FUNDS ") for line in str(failure).splitlines()
                      if line.startswith("HENCE_FUNDS ")]
            if history is not None and len(unpaid) == 1 and unpaid[0].isdigit():
                raise ValueError(f"Unpayable request index {unpaid[0]} (zero-based). "
                                 "Check sender eligibility and balance for gas limit plus value.") from None
            reasons = [line.removeprefix("HENCE_JOURNAL_ERROR ") for line in str(failure).splitlines()
                       if line.startswith("HENCE_JOURNAL_ERROR ")]
            if history is not None and len(reasons) == 1:
                raise ValueError(f"Journal rejected by DSL replay ({reasons[0]})") from None
            if cover:
                journal_budget.diagnose(str(failure))
            markers = [line.removeprefix("HENCE_PROBE ") for line in str(failure).splitlines()
                       if line.startswith("HENCE_PROBE ")]
            if history is None or len(markers) != 1:
                raise
            if markers[0] == "envelope":
                raise ValueError("Expected direct requests to the pool, LP or coins") from None
            index, target, selector, issuer = json.loads(markers[0])
            raise ValueError(f"Unsupported request index {index} (zero-based), target 0x{target:040x}, "
                             f"selector 0x{selector:08x}, LP issuer 0x{issuer:040x}. "
                             "On a verified deployment this indicates a precompile in the call tree.") from None
    if "abi.json" in files and files["abi.json"] != abi:
        raise ValueError("ABI differs from the canonical DSL interface")
    if history is not None:
        check_frame_coverage(history, abi)
    if audit and (publish or history is not None):
        proof = expected + binding.removeprefix("import Expected\n")
        if not publish:
            auto_trust.bind_proof(proof, audit.report)
            return abi, audit.report
        auto_trust.publish(out, proof, audit.report)
        print("LP and coin ABI, route and exact runtime coverage verified. LP supply, mint, burn and "
              "coin effects require valid represented token states and key premises.")
        if history is not None:
            from fixed_project_replay import CreationReplay
            print("Computed constructor receipts and verified requests" if isinstance(history, CreationReplay) else
                  "Verified arbitrary direct invocations and allowed interleavings from activation, exact gas for the trace",
                  json.dumps(replay_report(history, audit.report, requests), sort_keys=True))
    return abi, audit.report if audit else None


def build(*, linked=False):
    verify.WORK.mkdir(exist_ok=True)
    modules = [MODULE, "Hence.DSL.Fixed.Json", "Hence.ThreePool.Solvers", "Hence.IR.Auto.Batch.FixedNetwork"]
    if linked:
        modules.extend(("Hence.ThreePool.Linked", "Hence.ThreePool.StaticTail",
                        "Hence.IR.Auto.Batch.MoveBudgets", "Hence.IR.Auto.Batch.ReadBudgets"))
    else:
        modules.append("Hence.ThreePool.KernelTail")
    lake_build.build(*modules)


def emit(source, *, rebuild=False):
    # The candidate generator is never imported when checking a shipment.
    sys.path.insert(0, str(ROOT))
    try:
        from backend import three_pool
    finally:
        sys.path.pop(0)
    files = approved(source)
    if rebuild:
        if any(files[k] != (FORMULAS / k).read_bytes() for k in RECURRENCES):
            raise ValueError("Local module regeneration requires the checkout's solver formulas")
        init, body, _ = three_pool.candidate(write=True)
    else:
        init, body, _ = three_pool.from_sources(*(files[k] for k in RECURRENCES))
    for key, raw in zip(IMAGES, (init, body)):
        files[key] = b"0x" + raw.hex().encode() + b"\n"
    return files


def prepare(source, folder, *, export, linked, rebuild=False, extra=()):
    files = emit(source, rebuild=rebuild) if export else load(source, folder, extra=extra)
    build(linked=linked)
    if any(files[k] != data for k, data in approved(source).items()):
        raise ValueError("Selected DSL changed while building the certificate")
    return files


def run(source, folder, *, export=False, rebuild=False, link=None, lp=None, coin=None, native_images=False,
        trace=None, requests=None):
    if requests is not None and link is None:
        raise ValueError("--requests requires --link-peers")
    if trace is not None and link is None:
        raise ValueError("--replay requires --link-peers")
    if native_images and link is None:
        raise ValueError("--native-images requires --link-peers")
    if rebuild and source.resolve() != APPROVED.resolve():
        raise ValueError("--rebuild only accepts the local ThreePool DSL directory")
    export = export or rebuild
    if export and (folder.exists() or folder.is_symlink()):
        raise FileExistsError(folder)
    if link is None and (lp is not None or coin is not None):
        raise ValueError("--lp and --coin require --link-peers")
    peers = None
    if link is not None:
        import auto_trust
        auto_trust.check_output(link, "native")
        if link.resolve().is_relative_to(folder.resolve()):
            raise ValueError("Save the joint theorem outside the standalone package")
        peers = (peer_image(lp or ROOT / "backend/curve_lp.runtime.hex"),
                 peer_image(coin or ROOT / "backend/token.runtime.hex"))
    # Only explicit local rebuilds may overwrite generated modules. When
    # checking a delivery we only read bytes, before starting the Lean build.
    files = prepare(source, folder, export=export, rebuild=rebuild, linked=peers is not None)
    history, requests = scenario(trace, requests)
    check_manifest(trace, history, files, peers)
    if history is not None:
        build_replay()
    files["abi.json"] = certify(files, peers=peers, out=link, native_images=native_images,
                                history=history, requests=requests)
    if export:
        folder.mkdir(parents=True)
        for name, data in files.items():
            (folder / name).write_bytes(data)
    for name, image in zip(IMAGES, images(files)):
        print(name, len(image), hashlib.sha256(image).hexdigest())
    checks = {k: hashlib.sha256(v).hexdigest() for k, v in files.items()}
    print(f"Replayed {LABEL}. SHA256 " + json.dumps(checks, sort_keys=True))
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="independent directory of approved Lean DSL files")
    parser.add_argument("package", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--export", action="store_true", help="create a fresh checked package")
    mode.add_argument("--rebuild", action="store_true",
                      help="regenerate local ThreePool Lean modules, verify and export a fresh package")
    parser.add_argument("--link-peers", type=Path, metavar="PROOF",
                        help="link all four roles to actual runtime images (uses native_decide)")
    parser.add_argument("--native-images", action="store_true",
                        help="with --link-peers, trust native_decide for the four bytecode equalities "
                             "and record them in PROOF.trust.json")
    parser.add_argument("--lp", type=Path, help="LP runtime in hex, default backend/curve_lp.runtime.hex")
    parser.add_argument("--coin", type=Path, help="coin runtime in hex, default backend/token.runtime.hex")
    parser.add_argument("--replay", type=Path, metavar="DIR",
                        help="with --link-peers, certify history.jsonl, gas.tsv and mixed calls from activation")
    parser.add_argument("--requests", type=Path, metavar="JSON",
                        help="run deployments and requests, or a request array from the --replay CREATE prefix")
    args = parser.parse_args()
    try:
        run(args.source, args.package, export=args.export, rebuild=args.rebuild,
            link=args.link_peers, lp=args.lp, coin=args.coin, native_images=args.native_images,
            trace=args.replay, requests=args.requests)
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"Verification failed: {exc}\n")


if __name__ == "__main__":
    main()
