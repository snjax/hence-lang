import FormalEVM.DSL.LP.Source
import FormalEVM.DSL.Standard
import FormalEVM.DSL.Service.Stages
import FormalEVM.DSL.Exchange

namespace FormalEVM.DSL.Exchange

def imports : Source.Imports :=
  {interfaces := [("TokenABI", Standard.TokenABI)],base := some LP.raw,ambient := true}

def program : Source.Program := ⟨contract,["name","symbol"]⟩

set_option maxRecDepth 96000 in
def raw : List Nat := by_elab
  return Lean.toExpr ((include_str "../../../examples/historical/Exchange.fem").toUTF8.data.toList.map UInt8.toNat)

set_option maxRecDepth 96000
set_option maxHeartbeats 80000000

def expansion : Source.Expansion := by_elab Source.quoteExpansion raw imports

theorem expanded : (Source.elaborate raw imports).toOption = some expansion := by decide +kernel

theorem translated : Source.Translation raw program imports := Source.translated expanded

end FormalEVM.DSL.Exchange
