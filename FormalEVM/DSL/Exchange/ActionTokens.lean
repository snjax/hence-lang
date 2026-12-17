import FormalEVM.DSL.Service.Stages

namespace FormalEVM.DSL.Exchange.Full

set_option maxRecDepth 120000 in
def raw : List Nat := by_elab
  return Lean.toExpr ((include_str "../../../examples/historical/ExchangeActions.fem").toUTF8.data.toList.map UInt8.toNat)

set_option maxRecDepth 120000
set_option maxHeartbeats 256000000

def tokens : Source.Tokens := by_elab Source.quoteTokens raw

theorem lexed : (Source.tokenize raw).toOption = some tokens := by decide +kernel

theorem size : raw.length ≤ 16384 := by decide +kernel

end FormalEVM.DSL.Exchange.Full
