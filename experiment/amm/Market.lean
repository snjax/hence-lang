import UniswapV1
import amm.Certificates
import amm.Prices
namespace AMM.V1
open Dispatch (flag M)
open UniswapV1 (Field Pool)
open UniswapV1.Field
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

theorem lowerInput (a x y : Nat) (ret : Nat → Result) (ha : 0 < a) (hx : 0 < x) (hy : 0 < y)
    (sum : x*1000+a*997 < M) (prod : a*997*y < M) :
    priceIn a x y ret = ret (Uni.exactIn a x y) := by
  have f : a*997 < M := by omega
  have g : x*1000 < M := by omega
  have p := Nat.mul_div_cancel_left 997 ha
  have q := Nat.mul_div_cancel_left 1000 hx
  have pos : 0 < a*997 := by omega
  have r := Nat.mul_div_cancel_left y pos
  simp [priceIn, reject, branch, nonzero, badMul, mul, add, flag, hx.ne', hy.ne', ha.ne',
    Nat.mod_eq_of_lt f, Nat.mod_eq_of_lt g, Nat.mod_eq_of_lt sum, Nat.mod_eq_of_lt prod,
    pos.ne', p, q, r, Uni.exactIn, Uni.inBody, Uni.amountWithFee, Uni.math]
  rfl

theorem lowerOutput (a x y : Nat) (ret : Nat → Result) (ha : 0 < a) (hx : 0 < x)
    (hy : a < y) (word : y < M) (fit : (y-a)*997 < M) (prod : x*a*1000 < M)
    (last : x*a*1000/((y-a)*997)+1 < M) :
    priceOut a x y ret = ret (Uni.exactOut a x y) := by
  have f : x*a < M := by omega
  have pos := Nat.mul_pos hx ha
  have p := Nat.mul_div_cancel_left a hx
  have q := Nat.mul_div_cancel_left 997 (show 0 < y-a by omega)
  have r := Nat.mul_div_cancel_left 1000 pos
  have diff : sub y a = y-a := by
    unfold sub
    rw [show M+y-a = M+(y-a) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  simp [priceOut, reject, branch, nonzero, badMul, mul, add, flag, hx.ne', hy, hy.ne',
    Nat.mod_eq_of_lt f, Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt last, Nat.mod_eq_of_lt prod,
    pos.ne', p, q, r, diff, Uni.exactOut, Uni.outBody, Uni.math]
  rfl

-- Existence, uniqueness and frame conditions of the simultaneous equations.
def settled (p : Pool) (dx dy : Nat) : Pool
  | .input => p input + dx
  | .output => p output - dy
  | .shares => p shares

theorem state (p t : Pool) (dx dy : Nat) :
    Protocol.Equations (UniswapV1.swap dx dy) p t ↔
      dy ≤ p output ∧ t = settled p dx dy := by
  constructor
  · intro h
    have a := h input
    have b := h output
    have c := h shares
    simp [UniswapV1.swap, Protocol.equation, Protocol.Equation.holds] at a b c
    refine ⟨b.1, ?_⟩
    funext k
    cases k <;> simp [settled] <;> omega
  · rintro ⟨le,rfl⟩ k
    cases k <;> simp [UniswapV1.swap, Protocol.equation, Protocol.Equation.holds,
      settled, le, Nat.sub_add_cancel]

theorem feeProduct (x y dx dy : Nat) (le : dy ≤ y)
    (h : 1000*(x*dy) ≤ 997*(dx*(y-dy))) :
    x*y ≤ (x+dx)*(y-dy) := by
  have cert := Certificate.product _ _ h
  calc
    x*y = x*(y-dy)+x*dy := by rw [← Nat.mul_add, Nat.sub_add_cancel le]
    _ ≤ x*(y-dy)+dx*(y-dy) := Nat.add_le_add_left cert _
    _ = _ := by ring

theorem inputSpec (p : Pool) (a : Nat) (hx : 0 < p input) :
    UniswapV1.exactInput p a (Uni.exactIn a (p input) (p output)) := by
  let q := Uni.exactIn a (p input) (p output)
  have h := Uni.in_correct (p input) (p output) a (p shares) hx
  have le : q ≤ p output := (Uni.in_product hx h).1
  have lo := h.2.2.1
  unfold Uni.base Uni.net at lo
  refine ⟨h.2, le, feeProduct _ _ _ _ le ?_⟩
  have eq := congrArg (a * ·) (Nat.sub_add_cancel le)
  change q * (1000 * p input + 997 * a) ≤ _ at lo
  nlinarith

theorem outputSpec (p : Pool) (a : Nat) (hy : a < p output) :
    UniswapV1.exactOutput p (Uni.exactOut a (p input) (p output)) a := by
  have h := Uni.out_correct (p input) (p output) a (p shares) hy
  exact ⟨hy,h.2.2,Uni.out_product h⟩

theorem provide (p : Pool) (v : Nat) (hx : 0 < p input) :
    UniswapV1.provide p v (v*p output/p input+1) (v*p shares/p input) :=
  Uni.add_correct _ _ _ _ hx

theorem redeem (p : Pool) (n : Nat) (hs : 0 < p shares) (hn : n ≤ p shares) :
    UniswapV1.redeem p n (n*p input/p shares) (n*p output/p shares) :=
  Uni.burn_correct _ _ _ _ hs hn

#print axioms lowerInput
#print axioms lowerOutput
#print axioms state
#print axioms inputSpec
#print axioms outputSpec
end AMM.V1
