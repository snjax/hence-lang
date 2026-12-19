import Hence.DSL.Exchange.Actions
import Hence.IR.Auto.MarketSurface

open Hence DSL IR.Auto.MarketSurface

def main (args : List String) : IO Unit := do
  let raw := (← (← IO.getStdin).readToEnd).toUTF8.data.toList.map UInt8.toNat
  let result := match args with
    | ["market"] => Service.parse raw Exchange.Full.imports >>= service
    | ["exchange"] => Source.parse raw Exchange.imports >>= exchange
    | _ => throw "expected market or exchange"
  match result with
  | .ok data => IO.println data.compress
  | .error reason => throw (IO.userError reason)
