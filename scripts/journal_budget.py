"""Explain failed input funding checks using the verifier's own reserve policy."""
import json


# This diagnostic runs only after input admission fails. The certificate always
# uses the original predicate, independently of this search and its output.
DIAGNOSIS = """
open IR.Auto.ServiceReplay in
private def reserveGap (j : World.Execution.State) (xs : List IR.Auto.ServiceReplay.Request) : Option (List Nat) := do
  guard (!Budget.check j xs)
  -- Budget.initial makes the valid prefixes an initial interval.
  let mut lo := 0
  let mut hi := xs.length
  while lo + 1 < hi do
    let mid := (lo + hi) / 2
    if Budget.check j (xs.take mid) then lo := mid else hi := mid
  let i ← xs[lo]?
  let x := i.frame.sender
  let bound := fun rs : List IR.Auto.ServiceReplay.Request =>
    ((rs.filter (·.frame.sender == x)).map Budget.maximum).sum
  let available := j.ledger.balance x
  let total := bound xs
  guard ((j.ledger.code x).isEmpty && available < bound (xs.take hi))
  return [lo,x.val,available,total]
"""

REPORT = """  if !(ready && (accepts || eligible)) then
    if let some gap := reserveGap a.entry journalInputs then
      IO.println ("HENCE_RESERVE " ++ (Lean.toJson gap).compress)
"""


def diagnose(report):
    prefix = "HENCE_RESERVE "
    rows = [line[len(prefix):] for line in report.splitlines() if line.startswith(prefix)]
    if not rows:
        return
    if len(rows) != 1:
        raise ValueError("ambiguous coverage reserve report")
    gap = json.loads(rows[0])
    if (type(gap) is not list or len(gap) != 4 or any(type(n) is not int or n < 0 for n in gap)
            or gap[1] >= 2**160 or gap[2] >= gap[3]):
        raise ValueError("invalid coverage reserve report")
    index, payer, available, total = gap
    raise ValueError(f"Coverage reserve short by {total - available} wei for 0x{payer:040x} "
                     f"at request index {index} (zero-based). Available after deployment {available} wei, "
                     f"required for this sender across all requests {total} wei.") from None
