import FormalEVM.DSL.Fixed.Send
import FormalEVM.IR.Auto.InferPayout

namespace TestLocatePayout
open FormalEVM DSL.Fixed IR.Auto
open scoped DSL.Fixed
structure State where
  counter : Nat
  token : Nat

def slots (s : State) := [s.counter, s.token]

def methods : List (Endpoint State) := api (s, msg) {
  external reset(n : uint256) => update s { counter = n }
  external sendToCaller(n : uint256) => do
    transfer s.token msg.sender n
    update s { counter = n }
  view current() : uint256 => s.counter
  external withdraw(n : uint256) => do
    let credit ← readWord s.token "totalSupply" []
    require (n ≤ credit)
    transfer s.token msg.sender n
    update s { counter = credit }
  external save() => do
    let credit ← readWord s.token "totalSupply" []
    update s { counter = credit }
}

def detected := infer_payout methods using slots
def backwards := infer_payout methods.reverse using slots
#guard detected.rows == [3]
#guard backwards.rows == [1]
#guard backwards.plan.post.header.name == "withdraw"
#guard backwards.plan.post.writes == [(0,.temp 0)]

-- The consumer must make an explicit selection when two candidates match.
def second : List (Endpoint State) := api (s,msg) {
  external cashout(n : uint256) => do
    let limit ← readWord s.token "cap" []
    transfer s.token msg.sender n
    update s { counter = limit }
}
/-- error: expected one payout action, matches at [3, 5] -/
#guard_msgs in
def ambiguous := infer_payout (methods ++ second) using slots
/-- error: expected one payout action, matches at [] -/
#guard_msgs in
def missing := infer_payout (methods.take 3) using slots
def explicitPlan := infer_payout (methods ++ second) selecting [5] using slots
#guard explicitPlan.post.header.name == "cashout"

end TestLocatePayout
