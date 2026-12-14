import amm.Routes
import amm.LiquidityToken
namespace AMM
open Dispatch (flag M)
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
variable (e : Frame) (s m : Store)

namespace V1
open ABI.V1

def addTopic := 0x06239653922ac7bea6aa2b19dc486b9361821d37712eb796adfd38d81de278ca
def removeTopic := 0x0fbf06c058b90cb038a618f8c2acbf6145f8b3570fd1fa56abb8f0f3f05b36e8
def checkedMul (x y : Nat) (k : Nat → Result) :=
  reject (badMul x y &&& nonzero x) (k (mul x y))
def checkedAdd (x y : Nat) (k : Nat → Result) :=
  reject (flag (add x y < x)) (k (add x y))

def mint :=
  let v := e.d.value
  let maxTokens := e.d.load 36
  let minLP := e.d.load 4
  let i := balanceSlot e e.caller
  let finish := fun a tokens shares =>
    deposit e a (s 6) tokens fun t => write e (write e (.ok t [shares]
      [⟨[addTopic,e.caller,v,tokens],[]⟩,⟨[code.transferTopic,0,e.caller],[shares]⟩]))
  let first := need (s 7) <| need (s 6) <| reject (flag (v < 1000000000)) <|
    readonly e s (s 7) 0x06f2bf62 (s 6) fun pool => need (flag (pool = e.self)) <|
    write e <| write e <| finish (put (put s 3 e.eth) i e.eth) maxTokens e.eth
  let x := sub e.eth v
  let more := need minLP <| need x <| reserves e s fun y =>
    checkedMul v y fun prod => checkedAdd (prod / x) 1 fun tokens =>
    checkedMul v (s 3) fun vol =>
    let shares := vol / x
    reject (flag (tokens > maxTokens) ||| flag (shares < minLP)) <|
    checkedAdd (s i) shares fun bal => write e <|
    checkedAdd (s 3) shares fun supply => write e <|
    finish (put (put s i bal) 3 supply) tokens shares
  need (flag (e.d.load 68 > e.time)) <| need maxTokens <| need v <|
    branch (flag (s 3 = 0)) first more

def burn :=
  let shares := e.d.load 4
  let i := balanceSlot e e.caller
  reject e.d.value <| need shares <| need (flag (e.d.load 100 > e.time)) <|
  need (e.d.load 36) <| need (e.d.load 68) <| need (s 3) <| reserves e s fun y =>
  checkedMul shares e.eth fun a => checkedMul shares y fun b =>
    let eth := a / s 3
    let tokens := b / s 3
    reject (flag (eth < e.d.load 36) ||| flag (tokens < e.d.load 68)) <|
    reject (flag (s i < shares)) <| write e <| reject (flag (s 3 < shares)) <| write e <|
    let t := put (put s i (sub (s i) shares)) 3 (sub (s 3) shares)
    sendETH e t e.caller eth fun u => pay e u (s 6) e.caller tokens fun w =>
      write e (write e (.ok w [eth,tokens]
        [⟨[removeTopic,e.caller,eth,tokens],[]⟩,⟨[code.transferTopic,e.caller,0],[shares]⟩]))

theorem addLP : invoke addLiquidity e s m = mint e s := by rfl
theorem removeLP : invoke removeLiquidity e s m = burn e s := by rfl
#print axioms addLP
#print axioms removeLP
end V1
end AMM
