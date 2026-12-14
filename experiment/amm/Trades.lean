import amm.Prices
namespace AMM
open Dispatch (flag M)
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
variable (e : Frame) (s m : Store)

namespace V1
open ABI.V1

theorem buyTopic : code.buyTopic = 0xcd60aa75dea3072fbc07ae6d7d856b5dc5f4eee88854f5b4abf7b680ef8bc50f := by decide +kernel
theorem sellTopic : code.sellTopic = 0x7f4091b46c33e918a0f3aa42307641d17bb67029427a5369e54b353984238705 := by decide +kernel

def need (v : Nat) := reject (flag (v = 0))
def destination (off : Nat) (k : Nat → Result) :=
  let a := e.d.load off
  reject (a >>> 160) <| need a <| reject (flag (e.self = a)) (k a)
def contractAt (a : Nat) (k : Result) :=
  need (e.codeSize a) <| reject (flag (e.self = a)) k

def sendETH (a v : Nat) (k : Store → Result) :=
  call e s a v none [] fun r => need r.success.toNat (k r.storage)
def externalCall (a v sig : Nat) (args : List Nat) (k : Store → Nat → Result) :=
  contractAt e a <| call e s a v (some sig) args fun r =>
    need r.success.toNat (k r.storage r.output)
def deposit (token n : Nat) (k : Store → Result) :=
  externalCall e s token 0 0x23b872dd [e.caller,e.self,n] fun t ok => need ok (k t)
def pay (token a n : Nat) (k : Store → Result) :=
  externalCall e s token 0 0xa9059cbb [a,n] fun t ok => need ok (k t)
def purchase (topic x y : Nat) (output : List Nat) :=
  write e (.ok s output [⟨[topic,e.caller,x,y],[]⟩])

def buy (to minTokens : Nat) (receiveOnly : Bool) :=
  let v := e.d.value
  let next := reserves e s fun y => priceIn v (sub e.eth v) y fun tokens =>
    reject (flag (tokens < minTokens)) <| pay e s (s 6) to tokens fun t =>
      purchase e t code.buyTopic v tokens (if receiveOnly then [] else [tokens])
  if receiveOnly then reject (flag (e.time > e.time)) (need v next)
  else reject (flag (e.time > e.d.load 36)) (need v (need minTokens next))

def buyExact (to : Nat) :=
  let v := e.d.value
  let tokens := e.d.load 4
  reject (flag (e.d.load 36 < e.time)) <| need tokens <| need v <|
  reserves e s fun y => priceOut tokens (sub e.eth v) y fun eth =>
    let refund := sub v eth
    let finish := fun a => pay e a (s 6) to tokens fun t =>
      purchase e t code.buyTopic eth tokens [eth]
    reject (flag (v < eth)) <| branch refund (sendETH e s e.caller refund finish) (finish s)

def sell (to : Nat) (exact : Bool) :=
  let n := e.d.load 4
  let limit := e.d.load 36
  reject e.d.value <| reject (flag (e.d.load 68 < e.time)) <| need n <| need limit <|
  reserves e s fun y =>
    let finish := fun tokens eth out =>
      sendETH e s to eth fun a => deposit e a (s 6) tokens fun t =>
        purchase e t code.sellTopic tokens eth [out]
    if exact then priceOut n y e.eth fun q => reject (flag (q > limit)) (finish q n q)
    else priceIn n y e.eth fun q => reject (flag (q < limit)) (finish n q q)

theorem buyIn : invoke ethToTokenSwapInput e s m = buy e s e.caller (e.d.load 4) false := by rfl
theorem buyTo : invoke ethToTokenTransferInput e s m =
    destination e 68 (fun a => buy e s a (e.d.load 4) false) := by rfl
theorem receiveETH :
    run code e 512 ((Dispatch.fetch code.blocks 835).drop 1) [] m s [] = buy e s e.caller 1 true := by rfl
theorem buyOut : invoke ethToTokenSwapOutput e s m = buyExact e s e.caller := by rfl
theorem buyOutTo : invoke ethToTokenTransferOutput e s m = destination e 68 (buyExact e s) := by rfl
theorem sellIn : invoke tokenToEthSwapInput e s m = sell e s e.caller false := by rfl
theorem sellTo : invoke tokenToEthTransferInput e s m =
    destination e 100 (fun a => sell e s a false) := by rfl
theorem sellOut : invoke tokenToEthSwapOutput e s m = sell e s e.caller true := by rfl
theorem sellOutTo : invoke tokenToEthTransferOutput e s m =
    destination e 100 (fun a => sell e s a true) := by rfl
#print axioms buyIn
#print axioms receiveETH
#print axioms buyOutTo
#print axioms sellIn
#print axioms sellOutTo
end V1
end AMM
