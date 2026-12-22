import Hence.IR.Auto.ServiceForecast
import Hence.Market.NextQuote
import Hence.Market.NextRoute
import Hence.Market.NextLiquidity
import Hence.Market.NextLocal

/-! Select a verified parent model for a direct call. Each candidate may
    decline. A recognized call with an unsupported child is final. -/
namespace Hence.Market.Replay.Next
open IR.Auto IR.Auto.ServiceReplay World World.Execution
set_option maxRecDepth 32000
set_option maxHeartbeats 900000

/-- The five method groups cover the named DSL endpoints with their multiplicities.
    The empty-calldata receiver is handled separately by the direct swap model. -/
def methods := (Exchange.rows.take 12).map Operation.base ++ swapRows ++ routeRows ++
  liquidityRows ++ quoteRows.map quoteOp

theorem grouped : methods.Perm Operation.all := by decide +kernel
theorem surface : (methods.map Operation.endpoint).Perm DSL.Exchange.Full.program.endpoints :=
  (grouped.map _).trans Operation.surface

def interaction (who : List Nat) (owner : Address) (k : State) (i : Request) :=
  swap who owner k i <|> route who owner k i <|> liquidity who owner k i <|> quote who owner k i

theorem combined {who : List Nat} {owner : Address} {k : State}
    (a : Swaps who owner k) (b : Routes who owner k) (c : LiquidityCalls who owner k)
    (d : Quotes who owner k) : Series.Sound k (interaction who owner k) :=
  Series.Sound.orElse a (Series.Sound.orElse b (Series.Sound.orElse c d))

end Hence.Market.Replay.Next
