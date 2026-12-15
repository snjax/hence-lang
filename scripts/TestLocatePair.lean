import FormalEVM.DSL.Fixed.Send
import FormalEVM.IR.Auto.InferIndexedPayout

namespace TestLocatePair
open FormalEVM DSL.Fixed
open scoped DSL.Fixed

structure State where
  volume : Nat
  coin : Nat

def slots (s : State) := [s.coin, s.volume]

def splitAmount (n : Nat) : Flow (Nat × Nat) := do
  let paid ← DSL.Checked.div n 2
  return (paid, ← DSL.Checked.sub n paid)

def entries : List (Endpoint State) := api (s,msg) {
  view readVolume() : uint256 => s.volume
  external receivePart(i: int128, n: uint256, least: uint256) => do
    let _k ← index i 2
    let (paid, remaining) ← splitAmount n
    require (paid ≥ least)
    transfer s.coin msg.sender paid
    update s { volume = remaining }
  view wrongBound(i: int128, n: uint256) : uint256 => do
    let _k ← index i 3
    return (← splitAmount n).1
  view preview(i: int128, n: uint256) : uint256 => do
    let _k ← index i 2
    return (← splitAmount n).1
  external other(i: int128, n: uint256) => do
    let _k ← index i 2
    let p ← splitAmount s.volume
    update s { volume = p.1 }
}

def result := infer_indexed_payout entries using slots kernels []
def backwards := infer_indexed_payout entries.reverse using slots kernels []
#guard (result.queryIndex, result.actionIndex) == (3,1)
#guard (backwards.queryIndex, backwards.actionIndex) == (1,3)
#guard result.plan.shared.actionName == "receivePart"
#guard result.plan.shared.queryName == "preview"
#guard result.plan.tails.length == 2
#guard result.plan.shared.project == 0

def also : List (Endpoint State) := api (_s,_msg) {
  view fee(i: int128, n: uint256) : uint256 => do
    let _k ← index i 2
    return (← splitAmount n).2
}
/-- error: expected one indexed query/action pair, matches at [(3, 1), (5, 1)] -/
#guard_msgs in
def ambiguous := infer_indexed_payout (entries ++ also) using slots kernels []
/-- error: expected one indexed query/action pair, matches at [] -/
#guard_msgs in
def missing := infer_indexed_payout (entries.take 3) using slots kernels []
def explicitPlan := infer_indexed_payout (entries ++ also) selecting [5,1] using slots kernels []
#guard explicitPlan.shared.project == 1

end TestLocatePair
