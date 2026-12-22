"""Translate a receipt-free deployment, registration and trading journal."""
from hashlib import sha256
import json

from service_requests import frame_inputs
from value_replay import account, balances, transaction_access, uint
from verify import unique
from verify_market import bounded

MODULES = ("Hence.Market.FactoryJournal", "Hence.IR.Auto.Batch.TransactionReport")
MARKER = "HENCE_FACTORY_INPUT_REJECTED"


def parse(path):
    raw = bounded(path, 4 * 1024 * 1024)
    data = json.loads(raw, object_pairs_hook=unique)
    if not isinstance(data, dict) or data.keys() != {"balances", "deployments", "registrations", "requests"}:
        raise ValueError("expected balances, deployments, registrations and requests")
    opening = balances(data["balances"])
    launches, calls, pools = [], [], []
    ds, rs = data["deployments"], data["registrations"]
    if not isinstance(ds, list) or len(ds) < 2 or not isinstance(rs, list) or not rs:
        raise ValueError("expected asset deployments, a factory deployment and at least one registration")
    for i, row in enumerate(ds):
        if not isinstance(row, dict) or row.keys() - {"accessList"} != {
                "from", "to", "gasLimit", "timestamp", "gasPrice"}:
            raise ValueError("expected from, to, gasLimit, timestamp, gasPrice and optional accessList")
        sender, target = account(row["from"]), account(row["to"])
        price, limit = uint(row["gasPrice"]), uint(row["gasLimit"], 64)
        now, access = uint(row["timestamp"]), transaction_access(row)
        index = int(i == len(ds) - 1)
        launches.append(f"(⟨{index},{sender},{target},[],{limit},{now},{access}⟩,{price})")
    for row in rs:
        if not isinstance(row, dict) or "pool" not in row or row.get("keep") is not True:
            raise ValueError("expected a kept registration with its pool address")
        pools.append(account(row["pool"]))
        calls.append({k: v for k, v in row.items() if k != "pool"})
    entries = frame_inputs(calls, raw)[0]
    regs = [f"({p},{t})" for p, t in zip(pools, entries, strict=True)]
    trades = frame_inputs(data["requests"], raw)[0]
    chosen = f"""
open IR.Auto IR.Auto.Batch
def chosen : Market.FactoryHistory.Scenario :=
  ⟨{opening},[{','.join(launches)}],[{','.join(regs)}],[{','.join(trades)}]⟩
"""
    summary = dict(theorem="Market.FactoryHistory.Selected", sha256=sha256(raw).hexdigest(),
                   deployments=len(ds), registrations=len(rs), requests=len(trades), inputAudit=True)
    return raw, target, chosen, summary

CALLS = "HENCE_FACTORY_CALLS "


def diagnostics(make):
    """Expose computed outcomes for comparison. The proof never consumes this output."""
    return f"""
open IR.Auto IR.Auto.Batch
#eval show IO Unit from do
  let network : FactorySeries.Profile := ⟨net.cfg,codeFactory,boot,body,{make},net.factory⟩
  let some i := Market.FactoryHistory.materialize initFactory network chosen
    | IO.println "{MARKER}"
  unless Market.FactoryHistory.admitsInputs initFactory network i do
    IO.println "{MARKER}"
    return ()
  let some j := FactoryStart.run (Market.FactoryHistory.images initFactory network)
      i.opening i.launches i.creator i.tokens network.owner network.code | return ()
  let some k := FactorySeries.run network j i.issues | return ()
  let some xs := i.requests | return ()
  let some (samples,_) := JournalReplay.play k xs | return ()
  let rows := samples.map fun q =>
    Lean.Json.mkObj [("summary", ProjectReplay.summaryTx q.tx q.keep),
      ("receipt", ProjectReplay.receiptTx q.tx)]
  IO.println ("{CALLS}" ++ (Lean.toJson rows).compress)
"""


def execution(output, count):
    raw, = (line[len(CALLS):] for line in output.splitlines() if line.startswith(CALLS))
    rows = json.loads(raw, object_pairs_hook=unique)
    if not isinstance(rows, list) or len(rows) != count:
        raise ValueError("missing factory trading responses")
    return rows
