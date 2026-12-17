import FormalEVM.DSL.Exchange

namespace FormalEVM.DSL.Exchange

/-- The original checked products and sum are part of the economic
    contract. Even a mathematically small quotient can revert. -/
def price : Exact → Nat → Nat → Nat → Result
  | .input,x,y,n =>
    let a := n * swapNet * y
    let b := x * swapScale + n * swapNet
    if 0 < x ∧ 0 < y ∧ a < 2^256 ∧ b < 2^256 then .success (a / b)
    else .failure .empty
  | .output,x,y,n =>
    let a := x * n * swapScale
    let b := (y - n) * swapNet
    if 0 < x ∧ n < y ∧ a < 2^256 ∧ b < 2^256 then .success (a / b + 1)
    else .failure .empty

def ordered (d : Direction) (e : Exact) (eth tokens amount : Nat) : Result :=
  match d with
  | .ethToToken => price e eth tokens amount
  | .tokenToEth => price e tokens eth amount

end FormalEVM.DSL.Exchange
