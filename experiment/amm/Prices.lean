import amm.Programs
namespace AMM
open Dispatch (flag M)
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
variable (e : Frame) (s m : Store)

namespace V1
open ABI.V1

def nonzero (x : Nat) := flag (flag (x = 0) = 0)
def badMul (x y : Nat) := flag (flag (mul x y / x = y) = 0)

def priceIn (a x y : Nat) (ret : Nat → Result) :=
  let n := mul a 997
  let u := mul x 1000
  reject (flag (x = 0)) <| reject (flag (y = 0)) <|
  reject (nonzero a &&& badMul a 997) <| reject (1 &&& badMul x 1000) <|
  reject (flag (add u n < u)) <| reject (badMul n y &&& nonzero n) <|
  ret (mul n y / add u n)

def priceOut (a x y : Nat) (ret : Nat → Result) :=
  let z := sub y a
  let p := mul x a
  let q := mul p 1000 / mul z 997
  reject (flag (x = 0)) <| reject (flag (flag (y > a) = 0)) <|
  reject (flag (flag (y = a) = 0) &&& badMul z 997) <|
  reject (badMul x a &&& nonzero x) <| reject (nonzero p &&& badMul p 1000) <|
  reject (flag (add q 1 < q)) <| ret (add q 1)

def reserves (k : Nat → Result) :=
  reject (flag (e.codeSize (s 6) = 0)) <| reject (flag (e.self = s 6)) <|
  let (ok,y) := e.balanceOf (s 6) e.self s
  reject (flag (ok.toNat = 0)) <| k y

def quote (price : Nat → Nat → Nat → (Nat → Result) → Result) (reverse : Bool) :=
  let a := e.d.load 4
  reject e.d.value <| reject (flag (a = 0)) <| reserves e s fun t =>
    price a (if reverse then t else e.eth) (if reverse then e.eth else t) fun q => .ok s [q] []

theorem ethIn : invoke getEthToTokenInputPrice e s m = quote e s priceIn false := by rfl
theorem ethOut : invoke getEthToTokenOutputPrice e s m = quote e s priceOut false := by rfl
theorem tokenIn : invoke getTokenToEthInputPrice e s m = quote e s priceIn true := by rfl
theorem tokenOut : invoke getTokenToEthOutputPrice e s m = quote e s priceOut true := by rfl
#print axioms ethIn
#print axioms ethOut
#print axioms tokenIn
#print axioms tokenOut
end V1
end AMM
