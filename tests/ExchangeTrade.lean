import FormalEVM.Exchange.Trade
import FormalEVM.DSL.Exchange.Setup

open FormalEVM.DSL Exchange.Full Exchange.Full.Trade
open Service (Answer)

#print axioms admits_iff
#print axioms FormalEVM.Exchange.Trade.direct

private def ret (n : Nat) : Answer := .abi (.returned n)

private def sample (s : State) (a : Ambient) (d : Order)
    (static : Bool) (rs : List Answer) : IO UInt8 := do
  let actual := program.execute d.target a {sender := 15,read := s,args := d.args,static} rs
  let expected := Trade.quote a s 15 d static rs
  unless actual.map (·.toOutcome) == expected.map Prod.fst do
    throw (IO.userError s!"{repr d} {repr a} {static} {repr rs} {repr actual}")
  return match expected with
    | none => 0
    | some (⟨.failure _,_⟩,_) => 1
    | some (⟨.success _,_⟩,_) => 2

def main : IO Unit := do
  let pool := LP.mint (Exchange.installed empty 50 34) 15 100
  let top := 2^256 - 1
  let sent := Answer.send true [222,173,190,239]
  let mut n := 0
  let mut accepted := 0
  let mut rejected := 0
  let mut methods := []
  let mut orders := [Order.receive]
  for to in [none,some 15,some 42,some 0,some 90] do
    for e in [Exchange.Exact.input,.output] do
      for (qty,limit,deadline) in [(0,0,10),(1,0,9),(100,1,8),(100,1,9),(100,1000,10),
            (3000,1000,10),(top,top,10)] do
        orders := .ether e qty deadline to :: .token e qty limit deadline to :: orders
  for (balance,value) in [(1100,100),(1000,0),(100,100),(top,0),(top,top-1),(1035,35)] do
    let a : Ambient := {self := 90,timestamp := 9,balance,value}
    for static in [false,true] do
      for rs in [[],[ret 3000],[ret 0],[ret 1],[ret top],[ret (2^256)],
          [.abi .reverted],[.abi .malformed],[ret 3000,ret 1],[ret 3000,ret 0],
          [ret 3000,ret 2],[ret 3000,.abi .reverted],[ret 3000,.send false [8]],
          [ret 3000,sent,ret 0],[ret 3000,sent,ret 1],[ret 3000,sent,.abi .malformed],
          [ret 3000,sent,ret 2],[ret 3000,sent],[ret 3000,sent,ret 1,sent],[sent,ret 1]] do
        for order in orders do
          let outcome ← sample pool a order static rs
          n := n+1
          if outcome = 1 then rejected := rejected+1
          if outcome = 2 then
            accepted := accepted+1
            unless methods.contains order.target do methods := order.target::methods
  unless methods.length = 9 ∧ rejected > 0 do
    throw (IO.userError s!"incomplete coverage {repr methods}")
  IO.println s!"direct trades: {n} cases, {methods.length} targets, {accepted} success, {rejected} failed, {n-accepted-rejected} incompatible replies"
