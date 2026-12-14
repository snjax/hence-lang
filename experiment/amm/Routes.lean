import amm.Trades
namespace AMM
open Dispatch (flag M)
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
variable (e : Frame) (s m : Store)

namespace V1
open ABI.V1

def readonly (a sig n : Nat) (k : Nat → Result) :=
  contractAt e a <|
  let (ok,y) := e.query a sig n s
  need ok.toNat (k y)

def route (to pool : Nat) (exact : Bool) :=
  let n := e.d.load 4
  let limit := e.d.load 36
  let ethLimit := e.d.load 68
  let deadline := e.d.load 100
  reject e.d.value <| reject (flag (deadline < e.time)) <|
  need n <| need ethLimit <| need pool <| reject (flag (pool = e.self)) <|
  if exact then
    readonly e s pool 0x59e94862 n fun eth =>
    reserves e s fun y => priceOut eth y e.eth fun tokens =>
    reject (flag (tokens > limit) ||| flag (eth > ethLimit)) <|
    deposit e s (s 6) tokens fun t =>
    externalCall e t pool eth 0x0b573638 [n,deadline,to] fun u _ =>
      purchase e u code.sellTopic tokens eth [tokens]
  else
    need limit <| reserves e s fun y => priceIn n y e.eth fun eth =>
    reject (flag (eth < ethLimit)) <| deposit e s (s 6) n fun t =>
    externalCall e t pool eth 0xad65d76d [limit,deadline,to] fun u bought =>
      purchase e u code.sellTopic n eth [bought]

def routed (viaFactory transferTo exact : Bool) :=
  let to := if transferTo then e.d.load 132 else e.caller
  let addr := e.d.load (if transferTo then 164 else 132)
  let k := fun pool => route e s to pool exact
  let next := reject (addr >>> 160) <|
    if viaFactory then reject e.d.value (readonly e s (s 7) 0x06f2bf62 addr k) else k addr
  if transferTo then reject (to >>> 160)
    (if viaFactory then next else reject (flag (to = e.self)) next)
  else next
theorem viaTokenSwapInput : invoke tokenToTokenSwapInput e s m =
    routed e s true false false := by rfl
theorem viaTokenSwapOutput : invoke tokenToTokenSwapOutput e s m =
    routed e s true false true := by rfl
theorem viaTokenTransferInput : invoke tokenToTokenTransferInput e s m =
    routed e s true true false := by rfl
theorem viaTokenTransferOutput : invoke tokenToTokenTransferOutput e s m =
    routed e s true true true := by rfl
theorem viaExchangeSwapInput : invoke tokenToExchangeSwapInput e s m =
    routed e s false false false := by rfl
theorem viaExchangeSwapOutput : invoke tokenToExchangeSwapOutput e s m =
    routed e s false false true := by rfl
theorem viaExchangeTransferInput : invoke tokenToExchangeTransferInput e s m =
    routed e s false true false := by rfl
theorem viaExchangeTransferOutput : invoke tokenToExchangeTransferOutput e s m =
    routed e s false true true := by rfl
#print axioms viaTokenTransferOutput
#print axioms viaExchangeSwapInput
end V1
end AMM
