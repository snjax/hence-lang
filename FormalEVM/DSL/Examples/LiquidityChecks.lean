import FormalEVM.DSL.Examples.LiquidityHistory

namespace FormalEVM.DSL.Examples.Liquidity
open V1 (replies)
set_option maxRecDepth 8000

private def request (s : State) (lp : Nat) (name : String) (args : List Nat)
    (rs : List Reply := []) (static : Bool := false) :=
  Liquidity.attempt name {args,sender := lp,read := s,static} rs

private def initial := seed empty 301 100 201
private def joined := provide initial 302 3
private def exited := remove joined 302 3

-- A second LP must pay the ceiling on entry and receives the floor on
-- exit. The rounding remainder stays in reserve B for the first LP.
example : request empty 301 "seed" [100,201] replies =
    some (seedPlan 301 100 201) := by decide +kernel
example : request initial 302 "provide" [3,3,7] replies =
    some (providePlan 302 3 3 7) := by decide +kernel
example : request initial 302 "provide" [3,3,6] =
    some {result := .failure .empty} := by decide +kernel
example : request joined 302 "remove" [3,3,6] replies =
    some (removePlan 302 3 3 6) := by decide +kernel
example : request joined 302 "remove" [3,3,7] =
    some {result := .failure .empty} := by decide +kernel
example : request exited 301 "remove" [100,100,202] replies =
    some (removePlan 301 100 100 202) := by decide +kernel
example : request (remove exited 301 100) 303 "seed" [101,203] replies =
    some (seedPlan 303 101 203) := by decide +kernel

-- A zero payment in one token still invokes its transfer method.
example : request (seed empty 301 100 1) 301 "remove" [1,1,0] replies =
    some (removePlan 301 1 1 0) := by decide +kernel

-- The lock precedes child calls. Invalid limits stop before the lock.
example : request initial 302 "provide" [3,3,7] [] true =
    some {result := .failure .staticViolation} := by decide +kernel
example : request initial 302 "provide" [3,3,6] [] true =
    some {result := .failure .empty} := by decide +kernel
example : request joined 302 "remove" [3,3,6] [.returned 1] = none := by decide +kernel
example : (request joined 302 "remove" [3,3,6] [.returned 1,.malformed]).map (·.result) =
    some (.failure .empty) := by decide +kernel

-- Aliased source and destination still need sufficient units.
example : request joined 302 "transfer" [302,3] = some (transferPlan 302 302 3) := by decide +kernel
example : request joined 302 "transfer" [302,4] =
    some {result := .failure .empty} := by decide +kernel
example : request joined 302 "transfer" [256,1] =
    some {result := .failure .empty} := by decide +kernel
example : request (transfer joined 302 302 3) 0 "balanceOf" [302] [] true =
    some {result := .success 3} := by decide +kernel
example : request (transfer joined 302 303 3) 0 "balanceOf" [302] [] true =
    some {result := .success 0} := by decide +kernel
example : request (transfer joined 302 303 3) 303 "remove" [3,3,6] replies =
    some (removePlan 303 3 3 6) := by decide +kernel

end FormalEVM.DSL.Examples.Liquidity
