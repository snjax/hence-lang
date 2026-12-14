import FormalEVM.DSL.FlashSource
import FormalEVM.Flash.ClientSpec

open FormalEVM.DSL

/-- Preflight checks only. Delivery proves the corresponding equality on
    the very same bytes against contracts in the specialized package. -/
private def check (sender pool token client : Nat) (raw : ByteArray) : Except String String := do
  let p ← FlashSource.parse (raw.data.toList.map UInt8.toNat) [pool,token,client]
  let cfg : Examples.Flash.Links := ⟨pool,token⟩
  let dest : Examples.FlashClient.Links := ⟨pool⟩
  unless p.plan.creator == sender && p.plan.nonce == 0 do
    throw "this Flash release supports the configured CREATE sender and nonce 0"
  unless p.windows == [⟨"repay","flash",true⟩] do
    throw "expected one repay callback during flash with reads blocked"
  if hp : cfg.valid = true then
    unless p.lender == Examples.Flash.bind cfg hp do throw "lender differs from verified Flash"
  else throw "invalid lender links"
  if hc : dest.valid = true then
    unless p.client == Examples.FlashClient.bind dest hc do throw "borrower differs from verified FlashClient"
  else throw "invalid borrower link"
  let plan := p.plan
  return String.intercalate " " (([plan.allowance,plan.pool,plan.borrower] ++ plan.amounts).map toString)

def main (args : List String) : IO Unit := do
  let (sites,paths) := args.splitAt 4
  let [sender,pool,token,client] := sites.filterMap String.toNat? | throw (IO.userError "missing sites")
  for path in paths do
    match check sender pool token client (← IO.FS.readBinFile path) with
    | .ok msg => IO.println ("ok " ++ msg)
    | .error msg => IO.println ("error " ++ msg)
