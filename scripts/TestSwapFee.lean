import FormalEVM.DSL.Exchange.Fee

namespace TestSwapFee
open FormalEVM.DSL

private def source := include_str "../examples/historical/Exchange.fem"
private def raw (s : String) := s.toUTF8.data.toList.map UInt8.toNat
private def fee (s : String) := (SwapFee.read LP.raw (raw s)).toOption
private def variant (net scale : Nat) :=
  (source.replace "997" (toString net)).replace "1000" (toString scale)

#guard fee source == some (997,1000)
#guard fee source == some (swapNet,swapScale)
#guard fee (variant 998 1000) == some (998,1000)
#guard fee (variant 9970 10000) == some (9970,10000)
#guard fee (variant 256 65535) == some (256,65535)
#guard fee (variant 255 1000) == none
#guard fee (variant 1000 1000) == none
#guard fee (variant 997 65536) == none
#guard (SwapFee.read [] (raw source)).toOption.isNone
#guard fee ((source.replace "inputPrice" "quoteIn").replace "numerator" "dividend") ==
  some (997,1000)

-- A second, internally consistent pair of views can still disagree with the
-- other direction. Parsing expanded methods must catch this split.
private def splitDirections :=
  let block := ((source.splitOn "  transition inputPrice").getD 1 "").splitOn "  external view getEth"
  let changed := "  transition inputPrice" ++ block.headD ""
  let changed := ((changed.replace "inputPrice" "altIn").replace "outputPrice" "altOut").replace "997" "998"
  let dual := source.replace "  transition inputPrice" (changed ++ "  transition inputPrice")
  (dual.replace "inputPrice(reserve," "altIn(reserve,").replace "outputPrice(reserve," "altOut(reserve,"

private def parsed (s : String) :=
  (Source.parse (raw s)
    {interfaces := [("TokenABI", Standard.TokenABI)], base := some LP.raw, ambient := true}).toOption.isSome

#guard parsed splitDirections && (fee splitDirections).isNone
private def rejects (before after : String) :=
  let other := source.replace before after
  other != source && parsed other && (fee other).isNone

#guard rejects "997 * y" "998 * y"
#guard rejects "(y - n) * 997" "(y - n) * 998"
#guard rejects "x * n * 1000" "x * n * 1001"
#guard rejects "denominator + 1" "denominator"
#guard rejects "denominator + 1" "denominator + 2"
#guard rejects "inputPrice(reserve, self.balance," "inputPrice(self.balance, reserve,"
#guard rejects "getTokenToEthOutputPrice" "otherView"

end TestSwapFee
