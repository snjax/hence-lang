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

private def logJson (l : EVM.Storage.Log) : Json :=
  Json.mkObj [("address", toJson (output (EVM.write 20 l.address))),
    ("topics", toJson (l.topics.map fun t => output (EVM.write 32 t))),
    ("data", toJson (output l.data))]

private def childJson (c : Child) : Json :=
  let (kind, value) := match c.kind with
    | .call n => ("CALL", toJson n)
    | .staticCall => ("STATICCALL", toJson 0)
    | .delegateCall => ("DELEGATECALL", Json.null)
  let (status, data) := result c.result
  Json.mkObj [("kind", toJson kind), ("value", value),
    ("sender", toJson (output (EVM.write 20 c.sender.val))),
    ("target", toJson (output (EVM.write 20 c.target.val))),
    ("input", toJson (output c.input)), ("status", toJson status), ("output", toJson data)]

/-- Keep logs surviving the call and all observed children, including reverted paths. -/
def receiptTx (tx : Transaction) : Json :=
  Json.mkObj [("logs", toJson (tx.logs.map logJson)),
    ("children", toJson (tx.children.map childJson))]

def summaryTx (tx : Transaction) (keep : Bool) : Json :=
  let (status, data) := if tx.deploy.isSome then ("created", "runtime") else result tx.result
  Json.mkObj [("status", toJson status), ("output", toJson data),
    ("keep", toJson keep), ("gasUsed", toJson tx.used), ("logs", toJson tx.logs.length),
    ("children", toJson tx.children.length)]

end FormalEVM.IR.Auto.Batch.ProjectReplay
