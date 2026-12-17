import FormalEVM.IR.Auto.Batch.JournalReplay
import Lean.Data.Json

/-! Diagnostics only. Describe the actual calls from the same deployment and
    request terms as the delivery theorem. No result is an input to the replay. -/
namespace FormalEVM.IR.Auto.Batch.JournalReplay
open Lean World

private def output (data : Bytes) : String := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let mut s := "0x"
  for b in data do
    s := (s.push digits[b.toNat / 16]!).push digits[b.toNat % 16]!
  return s

private def result : Exit → String × String
  | .returned bs => ("returned", output bs)
  | .reverted bs => ("reverted", output bs)
  | .exception => ("exception", "0x")
  | .refused => ("refused", "0x")

private def summary (q : Sample) : Json :=
  let tx := q.tx
  let (status, data) := result tx.result
  Json.mkObj [("status", toJson status), ("output", toJson data),
    ("keep", toJson q.keep), ("gasUsed", toJson tx.used), ("logs", toJson tx.logs.length),
    ("children", toJson tx.children.length)]

def report (d : Option Deployment) (xs : List ServiceReplay.Request) : Json := Id.run do
  let some a := d | return .null
  let some (samples, _) := play a.entry xs | return .null
  return Json.mkObj [("deployGas", toJson (a.creates.map (·.used))),
    ("calls", toJson (samples.map summary))]

end FormalEVM.IR.Auto.Batch.JournalReplay
