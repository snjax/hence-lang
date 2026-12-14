import Quotations
import TokenProofs
open Lean

def main : IO Unit := do
  IO.FS.createDirAll "generated"
  let emit := fun (name : String) (j : Json) =>
    IO.FS.writeFile ("generated/" ++ name ++ ".json") (j.compress ++ "\n")
  if let some error := ERC20.transferError then
    unless error.signature == ABI.Token.ERC20InsufficientBalance.signature do
      throw (IO.userError "unsupported debit diagnostic")
  let ctx : Protocol.Context FixedToken.Key := ⟨fun _ => 0,0,false⟩
  let .text name := (FixedToken.name ctx).value | throw (IO.userError "expected token name")
  let .text symbol := (FixedToken.symbol ctx).value | throw (IO.userError "expected token symbol")
  let .integer decimals := (FixedToken.decimals ctx).value | throw (IO.userError "expected decimals")
  emit "erc20" <| Json.mkObj [
    ("name", toJson name), ("symbol", toJson symbol), ("decimals", toJson decimals),
    ("supply", toJson (toString FixedToken.supply)), ("typedBalance", toJson ERC20.transferError.isSome)]
  emit "uniswap" <| Json.mkObj [("net", toJson Uni.net), ("base", toJson Uni.base)]
  emit "curve" <| Json.mkObj [
    ("scale", toJson (toString Curve.scale)), ("feeBase", toJson (toString Curve.feeBase)),
    ("iterations", toJson Curve.iterations)]
  IO.FS.writeFile "generated/uniswap-prices.yul" Uni.prices
