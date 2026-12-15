import FormalEVM.Market.Decode
import FormalEVM.Market.SetupReplay

namespace FormalEVM.Market
open Exchange
open EVM IR
open Token (arg)
set_option maxRecDepth 64000
set_option maxHeartbeats 1400000

variable {live : LP.Scope} {i : Input} {e : Storage.Env} {st : Storage.State} {s : DSL.State}

private def layout : UpdateReplay.Setup code where
  first := 952
  tokenRead := 953
  vacant := 960
  factoryRead := 965
  freshPC := 969
  assetWrite := 970
  creatorWrite := 977
  reject := reject
  deny := deny
  tokenOp := by decide +kernel
  factoryOp := by decide +kernel
  assetOp := by decide +kernel
  creatorOp := by decide +kernel
  halt := by intros; rfl
  getAsset := Paths.getAsset
  unused := Paths.unused
  getCreator := Paths.getCreator
  fresh := Paths.fresh
  assetUpdate := Paths.assetUpdate
  creatorUpdate := Paths.creatorUpdate

theorem setup (ok : Decodes .setup i) (who : e.caller < 2^160)
    (v : DSL.Exchange.Valid s) (rep : Represents live st s) :
    VerifiedFrom origin code live e i .setup st s :=
  layout.verify ok who v rep (decode ok e st)

end FormalEVM.Market
