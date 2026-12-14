import FormalEVM.Exchange.Route
import FormalEVM.DSL.Exchange.Setup

open FormalEVM.DSL Exchange.Full Exchange.Full.Route
open Service (Answer)

#print axioms admits_iff
#print axioms afterReads
#print axioms quotedFill
#print axioms FormalEVM.Exchange.Route.routed
#print axioms FormalEVM.Exchange.Route.quoteDispatch
#print axioms FormalEVM.Exchange.Route.paidDispatch

private def ret (n : Nat) : Answer := .abi (.returned n)

private def sample (s : State) (a : Ambient) (d : Order)
    (static : Bool) (rs : List Answer) : IO UInt8 := do
  let actual := program.execute (.named d.name) a {sender := 15,read := s,args := d.args,static} rs
  let expected := Route.quote a s 15 d static rs
  unless actual.map (·.toOutcome) == expected.map Prod.fst do
    throw (IO.userError s!"{repr d} {repr a} {static} {repr rs} {repr actual}")
  return match expected with
    | none => 0
    | some (⟨.failure _,_⟩,_) => 1
    | some (⟨.success _,_⟩,_) => 2

private def casesFor (d : Order) : List (List Answer) :=
  let qty := if d.exact == .input then d.amount else 20
  let prefixRs := reads d 70 qty 3000
  let endRs := [ret 1,ret 23]
  let rs := [[],[ret 0],[ret 90],[ret 1],[ret (2^160)],[ret (2^256)],
    [.abi .malformed],[.abi .reverted],[.send true [1]],[ret 70,.abi .reverted],
    [ret 70,.abi .malformed],[ret 70,ret 0],[ret 70,ret (2^256)],
    reads d 70 qty 0,reads d 70 qty (2^256 - 1),reads d 70 0 3000 ++ endRs,
    reads d 70 1001 3000,reads d 70 (2^256 - 1) 3000]
  rs ++ [[],[ret 1],[ret 0],[ret 2],[.abi .reverted],[.abi .malformed],
    [ret 1,.abi .reverted],[ret 1,.abi .malformed],[ret 1,ret (2^256)],
    [ret 1,.send false []],endRs,ret 0 :: endRs].map (prefixRs ++ ·)

def main : IO Unit := do
  let pool := LP.mint (Exchange.installed empty 50 34) 15 100
  let top := 2^256 - 1
  let env : Ambient := {self := 90,timestamp := 9,balance := 1000,value := 0}
  let mut n := 0
  let mut accepted := 0
  let mut rejected := 0
  let mut methods := []
  for market in [Market.token,.exchange] do
    let zeroQuote : Order := ⟨market,.output,100,100,30,9,none,70⟩
    let answers := reads zeroQuote 70 0 3000 ++ [ret 1,ret 23]
    -- An ABI-only peer can supply a zero quote. This is outside the
    -- positive-price bridge and still covered by the complete DSL relation.
    unless (← sample pool env zeroQuote false answers) == 2 do
      throw (IO.userError "ABI-only zero quote was silently discarded")
    for to in [none,some 15,some 42,some 0,some 90] do
      for e in [Exchange.Exact.input,.output] do
        for (qty,limit,eth,deadline,peer) in [(100,100,30,9,70),(0,100,30,9,70),
            (100,0,30,9,70),(100,1,0,9,70),(100,1,1,9,70),(100,100,30,8,70),
            (100,100,30,9,0),(100,100,30,9,90),(top,top,top,10,70)] do
          let d : Order := ⟨market,e,qty,limit,eth,deadline,to,peer⟩
          for (balance,value) in [(1000,0),(1000,1),(0,0),(top,0)] do
            let a := {env with balance,value}
            for static in [false,true] do
              for rs in casesFor d do
                let result ← sample pool a d static rs
                n := n+1
                if result = 1 then rejected := rejected+1
                if result = 2 then
                  accepted := accepted+1
                  unless methods.contains d.name do methods := d.name::methods
  unless methods.length = 8 ∧ rejected > 0 do
    throw (IO.userError s!"incomplete coverage {repr methods}")
  IO.println s!"routed trades: {n} cases, {methods.length} targets, {accepted} success, {rejected} failed, {n-accepted-rejected} incompatible replies"
