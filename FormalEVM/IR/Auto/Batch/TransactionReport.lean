import FormalEVM.IR.Auto.Batch.ProjectReplay
import Lean.Data.Json

namespace FormalEVM.IR.Auto.Batch.ProjectReplay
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

def summaryTx (tx : Transaction) (keep : Bool) : Json :=
  let (status, data) := if tx.deploy.isSome then ("created", "runtime") else result tx.result
  Json.mkObj [("status", toJson status), ("output", toJson data),
    ("keep", toJson keep), ("gasUsed", toJson tx.used), ("logs", toJson tx.logs.length),
    ("children", toJson tx.children.length)]

end FormalEVM.IR.Auto.Batch.ProjectReplay
