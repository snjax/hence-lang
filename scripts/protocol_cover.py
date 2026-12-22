"""Attach a common successful-entry check to an existing network delivery."""
from contextlib import contextmanager
import json

MODULE = "Hence.IR.Auto.Batch.JournalCoverage"
IMPORT = f"import {MODULE}\n"
CLAIM = "  entryCoverage.any IR.Auto.Batch.JournalCoverage.Report.complete = true ∧\n"
PROVE = "  refine And.intro (by native_decide) ?_\n"
MARKET = """
def entryCoverage : Option IR.Auto.Batch.JournalCoverage.Report := do
  let xs ← {inputs}
  IR.Auto.Batch.JournalCoverage.inspect (serviceRoots.map (·.target)) body
    DSL.Exchange.Full.program.canonical DSL.Exchange.Full.program.receive.isSome launched xs
"""
THREE = """
def entryCoverage : Option IR.Auto.Batch.JournalCoverage.Report := do
  let a ← deployment
  IR.Auto.Batch.JournalCoverage.inspect [a.client.target] body
    (DSL.ThreePool.abi.methods.map (·.canonical)) false a.entry journalInputs
"""
MARKER = "HENCE_ENTRY_COVERAGE "
REPORT = """
#eval show IO Unit from do
  let some r := entryCoverage | return ()
  let atSite := fun site => fun xs : List IR.Auto.Batch.JournalCoverage.Hit =>
    (xs.filter (·.1 == site)).map Prod.snd
  let targets := r.sites.map fun s => (s.val, atSite s r.direct, atSite s r.nested)
  IO.println ("HENCE_ENTRY_COVERAGE " ++ (Lean.toJson (r.required,targets)).compress)
"""


def _label(n):
    if type(n) is not int or not 0 <= n <= 2**32:
        raise ValueError("invalid coverage selector")
    return "receive" if n == 2**32 else f"0x{n:08x}"


def report(output):
    row, = (line[len(MARKER):] for line in output.splitlines() if line.startswith(MARKER))
    goals, hits = json.loads(row)
    required = list(map(_label, goals))
    if not hits or not required or len(set(required)) != len(required):
        raise ValueError("empty or ambiguous coverage goals")
    seen, targets = set(), []
    for site, (roots, children) in hits:
        if type(site) is not int or not 0 <= site < 2**160:
            raise ValueError("invalid coverage target")
        direct, nested = list(map(_label, roots)), list(map(_label, children))
        seen.update(direct + nested)
        targets.append(dict(address=f"0x{site:040x}", direct=direct, nested=nested))
    missing = [key for key in required if key not in seen]
    if missing:
        raise ValueError("missing coverage: " + ", ".join(missing))
    return dict(required=len(required), covered=len(required), missing=[], targets=targets,
                settlement=dict(theorem="ServiceRoots.Checks.Projected.atomic",
                                scope="admitted call journal after deployment and registration",
                                failedFrames="Rollback.OnFailure",
                                failedRequests="Request.Uncommitted",
                                senderDebit="(gasLimit - gasLeft) * effectiveGasPrice",
                                frameOnlyDebit=0))


@contextmanager
def diagnostics(enabled):
    """A failed proof stays failed. Report uncovered selectors when available."""
    try:
        yield
    except SystemExit as exc:
        if enabled and any(line.startswith(MARKER) for line in str(exc).splitlines()):
            report(str(exc))
        raise
