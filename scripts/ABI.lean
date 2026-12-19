import Hence.Flash.ClientSpec
import Hence.DSL.Examples.Liquidity
import Hence.DSL.Examples.QuotaReport
import Hence.Examples.Binary
import Hence.DSL.Examples.Flash
import Hence.DSL.Examples.Token
import Hence.DSL.Examples.V1
import Hence.DSL.Examples.Stable
import Hence.DSL.Examples.Quota
import Hence.DSL.Json

open Hence.DSL Lean

def main : IO Unit := do
  let contracts := [Examples.Liquidity,Examples.Token,Examples.V1,Examples.Stable,Examples.Quota,Examples.QuotaReport,Examples.QuotaRebase,Examples.Flash,Examples.FlashClient,
    Hence.Examples.Add,Hence.Examples.Sub,Hence.Examples.Mul,Hence.Examples.Div]
  IO.println (Json.mkObj (contracts.map fun c => (c.name, abiJson c.abi))).compress
