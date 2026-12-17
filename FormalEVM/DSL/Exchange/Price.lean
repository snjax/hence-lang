import FormalEVM.DSL.Exchange
import FormalEVM.DSL.TestSuffix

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

def tests (d : Direction) (e : Exact) := (quote d e).body.drop 2

theorem body (d : Direction) (e : Exact) :
    (quote d e).body = demand (.lt (.lit 0) (.arg 0)) :: ⟨[],.call query⟩ :: tests d e := by
  cases d <;> cases e <;> rfl

theorem checks (d : Direction) (e : Exact) : (tests d e).all Rule.isTest = true := by
  cases d <;> cases e <;> rfl

private theorem plus_one {a b : Nat} (small : a < 2^256) (positive : 1 < b) :
    a / b + 1 < 2^256 := by
  by_cases z : a = 0
  · simp [z]
  have := Nat.div_lt_self (Nat.pos_of_ne_zero z) positive
  omega

set_option maxHeartbeats 2000000 in
private theorem check_input (name : String) (c : Context) (x y : Expr) (a b n : Nat)
    (hx : x.eval c = some a) (hy : y.eval c = some b) (hn : c.args[0]? = some n) :
    let m := priceMethod name .input x y
    m.testResult (m.body.drop 2) c = price .input a b n := by
  simp [Method.testResult,priceMethod,check,demand,Rule.allows,Expr.eval,Method.outputValue,
    Expr.output,Ty.fits,hx,hy,hn,price]
  by_cases z : a = 0
  · simp [z]
  have nz : a * swapScale ≠ 0 := by omega
  simp [nz,z,Nat.pos_of_ne_zero z, Nat.pos_iff_ne_zero]
  split
  · rename_i ok
    have fits := Nat.lt_of_le_of_lt (Nat.div_le_self (n*swapNet*b) (a*swapScale+n*swapNet)) ok.2.1
    simp [fits]
  · rfl

set_option maxHeartbeats 2000000 in
private theorem check_output (name : String) (c : Context) (x y : Expr) (a b n : Nat)
    (hx : x.eval c = some a) (hy : y.eval c = some b) (hn : c.args[0]? = some n) :
    let m := priceMethod name .output x y
    m.testResult (m.body.drop 2) c = price .output a b n := by
  simp [Method.testResult,priceMethod,check,demand,Rule.allows,Expr.eval,Method.outputValue,
    Expr.output,Ty.fits,hx,hy,hn,price]
  by_cases lt : n < b
  · have gt : 1 < (b-n)*swapNet := by omega
    have nz := Nat.ne_of_gt (Nat.zero_lt_of_lt gt)
    simp [lt,Nat.le_of_lt lt,Nat.ne_of_gt (Nat.zero_lt_of_lt lt),nz,Nat.pos_iff_ne_zero]
    split
    · rename_i ok
      have fits := plus_one ok.2.1 gt
      simp [fits]
    · rfl
  · simp [lt]

theorem arithmetic (d : Direction) (e : Exact) (c : Context) (n r : Nat)
    (args : c.args = [n]) (seen : c.responses = [r]) :
    (quote d e).testResult (tests d e) c = ordered d e (c.read (.scalar "$balance")) r n := by
  cases d <;> cases e <;> unfold tests quote ordered <;>
    first | apply check_input <;> simp [Expr.eval,args,seen]
          | apply check_output <;> simp [Expr.eval,args,seen]

end FormalEVM.DSL.Exchange
