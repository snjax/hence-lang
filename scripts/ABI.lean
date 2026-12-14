import FormalEVM.Flash.ClientSpec
import FormalEVM.DSL.Examples.Liquidity
import FormalEVM.DSL.Examples.QuotaReport
import FormalEVM.Examples.Binary
import FormalEVM.DSL.Examples.Flash
import FormalEVM.DSL.Examples.Token
import FormalEVM.DSL.Examples.V1
import FormalEVM.DSL.Examples.Stable
import FormalEVM.DSL.Examples.Quota
import FormalEVM.DSL.Json

open FormalEVM.DSL Lean

def main : IO Unit := do
  let contracts := [Examples.Liquidity,Examples.Token,Examples.V1,Examples.Stable,Examples.Quota,Examples.QuotaReport,Examples.QuotaRebase,Examples.Flash,Examples.FlashClient,
    FormalEVM.Examples.Add,FormalEVM.Examples.Sub,FormalEVM.Examples.Mul,FormalEVM.Examples.Div]
  IO.println (Json.mkObj (contracts.map fun c => (c.name, abiJson c.abi))).compress
