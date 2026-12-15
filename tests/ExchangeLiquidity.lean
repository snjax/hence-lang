import FormalEVM.Exchange.Liquidity
import FormalEVM.DSL.Exchange.Setup

open FormalEVM.DSL Exchange.Full Exchange.Full.Liquidity
open Service (Answer)

#print axioms Exchange.Valid.mint
#print axioms Exchange.Valid.burn
#print axioms add_iff
#print axioms remove_iff
#print axioms FormalEVM.Exchange.Liquidity.add
#print axioms FormalEVM.Exchange.Liquidity.remove

private def ret (n : Nat) : Answer := .abi (.returned n)

private def sample (s : State) (a : Ambient) (name : String) (args : List Nat)
    (static : Bool) (rs : List Answer) (expected : Verdict) : IO Unit := do
  let actual := program.execute (.named name) a {sender := 15,read := s,args,static} rs
  unless actual.map (·.toOutcome) == expected.map Prod.fst do
    throw (IO.userError s!"{name} {repr a} {args} {static} {repr rs} {repr actual}")

private def floors (deployed pool : State) (top : Nat) : IO Unit := do
  for strict in [false,true] do
    for amount in [0,1,17,10^9,top] do
      let floor := Term.Floor.mk strict amount
      let entry := issueWith "issue" Term.funded floor
      for value in [0,1,amount-1,amount,min top (amount+1),top] do
        let allowed := value > 0 && (if strict then value > amount else value ≥ amount)
        let a : Ambient := {self := 90,timestamp := 9,balance := value,value}
        let args := frame a deployed 15 [0,301,10] false
        let rs := if allowed then [ret 90,ret 1] else []
        let result := (entry.execute value args rs).map (·.result)
        let expected : Service.Return := if allowed then .success [value] else .failure .empty
        unless result == some expected && (floor.minimum ≤ value) == allowed do
          throw (IO.userError s!"first deposit {repr floor} {value} {repr result}")
      let a : Ambient := {self := 90,timestamp := 9,balance := 1100,value := 100}
      let args := frame a pool 15 [10,301,10] false
      let result := entry.execute a.value args [ret 3000,ret 1]
      unless result.map (·.result) == some (.success [10]) do
        throw (IO.userError s!"subsequent deposit {repr floor} {repr result}")

def main : IO Unit := do
  let deployed := Exchange.installed empty 50 34
  let pool := LP.mint deployed 15 100
  let top := 2^256 - 1
  floors deployed pool top
  let sent := Answer.send true [222,173,190,239]
  let mut n := 0
  for (s,balance,value) in [(deployed,10^9,10^9),(deployed,10^9+1,10^9),
       (deployed,999999999,999999999),(pool,1100,100),(pool,1000,0),(pool,100,100),
       (pool,top,top-1),(pool,top,0)] do
    let a : Ambient := {self := 90,timestamp := 9,balance,value}
    for static in [false,true] do
      for rs in [[],[ret 3000],[ret 90],[ret 90,ret 1],[ret 90,ret 0],
          [.abi .reverted],[.abi .malformed],[ret (2^256)],[ret (2^160)],
          [ret 3000,ret 1],[ret 3000,ret 0],[ret 3000,ret 2],[ret 3000,.abi .reverted],
          [ret 3000,.send false [8]],[ret 3000,sent,ret 0],[ret 3000,sent,ret 1],
          [ret 3000,sent,.abi .malformed],[ret 3000,sent,ret 2],[ret 3000,sent],
          [ret 3000,sent,ret 1,sent],[ret top],[sent,ret 1]] do
        for (minimum,maximum,deadline) in [(10,301,10),(10,300,10),(11,301,10),
            (0,301,10),(10,0,10),(10,301,9),(1,top,10)] do
          sample s a "addLiquidity" [minimum,maximum,deadline] static rs
            (add a s 15 minimum maximum deadline static rs)
          n := n+1
        for (amount,minETH,minTokens,deadline) in [(10,100,300,10),(100,1,1,10),
            (101,1,1,10),(10,101,300,10),(10,100,301,10),(10,1,1,9),(0,1,1,10),(top,1,1,10)] do
          sample s a "removeLiquidity" [amount,minETH,minTokens,deadline] static rs
            (remove a s 15 amount minETH minTokens deadline static rs)
          n := n+1
  IO.println s!"{n} liquidity receipt comparisons OK"
